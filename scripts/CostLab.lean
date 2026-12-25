import LeanFFTW.Asm.Planner
import LeanFFTW.Asm.Sim

/-!
Measurements behind docs/COST_MEASURES.md.

* `costlab phases N`: where the planner's time goes.
* `costlab cands N [SPACE]`: the candidate plans, one per line, with the kernels they run and
  how often (what the code-only measures are computed from).
* `costlab align N ROUNDS`: what arrays that do not start on a cache line cost.
* `costlab kernels [PREFIX]`: the counts and estimates of every checked block of the emitted
  code: arithmetic, shuffles, loads, stores, port bound, simulated cycles, longest chain.
* `costlab time N ROUNDS TMIN_US SEED [SPACE [KEEP]]`: reference times of the candidates: random
  order, all on the same arrays; after the first round only the fastest `KEEP` per cent are
  timed again. One line per candidate: `label | time per round …` in ns.

`SPACE` is `plain` (what the planner enumerates) or `full` (also cache blocking and prefetch of
the in-place plans).
-/

open LeanFFTW LeanFFTW.Asm LeanFFTW.Asm.Planner

def zeros (n : Nat) : FloatArray := Id.run do
  let mut a := FloatArray.emptyWithCapacity n
  for _ in [0:n] do a := a.push 0.0
  return a

def label (c : Cand) : String :=
  s!"{modeTag c.mode}:{"x".intercalate (c.rs.toList.map toString)}:{c.T}:{c.Q}:{c.pf}"

/-- Kernels a plan runs: name, its integer parameters, and how often it is called. -/
partial def calls (mult : Nat) : PNode → List (String × List Int × Nat)
  | .kern fn args => [(fn, args.toList.map (fun | .imm v => v | .blob _ => -1), mult)]
  | .loop n _ _ _ _ ch _ => ch.toList.flatMap (calls (mult * n))
  | .copyIn _ _ ch => calls mult ch

/-- The candidate space. Blocking is tried on plans with at most one pass more than the
fewest. -/
def space (N : Nat) (full : Bool) : Array Cand := Id.run do
  let cs := raceOrder N true (enumerate N)
  if !full || N < 2 ^ 15 then return cs
  let smin := cs.foldl (fun m c => min m c.rs.size) 99
  let mut out := cs
  for c in cs do
    if c.mode != .inplace || c.rs.size > smin + 1 then continue
    out := out.push { c with pf := 2 }
    for T in [1:c.rs.size] do
      for Q in [0, 128, 512] do
        out := out.push { c with T, Q }
        out := out.push { c with T, Q, pf := 2 }
  return out

structure Rng where
  s : UInt64

def Rng.next (r : Rng) : Nat × Rng :=
  let x := r.s ^^^ (r.s <<< 13); let x := x ^^^ (x >>> 7); let x := x ^^^ (x <<< 17)
  (x.toNat, ⟨x⟩)

def shuffle (a : Array Nat) (r : Rng) : Array Nat × Rng := Id.run do
  let mut a := a; let mut r := r
  for i in [0:a.size] do
    let (x, r') := r.next; r := r'
    let j := i + x % (a.size - i)
    let u := a[i]!; let v := a[j]!
    a := (a.set! i v).set! j u
  return (a, r)

def phases (N : Nat) : IO UInt32 := do
  let inp := zeros (2 * N + 8)
  let out := zeros (2 * N + 16)
  let ia := (addr inp + 63) / 64 * 64
  let oa := (addr out + 63) / 64 * 64
  let t0 ← IO.monoNanosNow
  let base := baseTable N true
  if base.size == 0 then return 1
  let t1 ← IO.monoNanosNow
  let cs := raceOrder N true (enumerate N)
  if cs.size == 0 then return 1
  let t2 ← IO.monoNanosNow
  let mut tb := 0; let mut tt := 0; let mut n := 0
  let mut best : Float := 1e30
  for c in cs do
    let a ← IO.monoNanosNow
    let some p ← build N true false base c | continue
    let b ← IO.monoNanosNow
    let t ← timePlan p ia oa 5 2e-4 (raceCut * best)
    let d ← IO.monoNanosNow
    if t < best then best := t
    tb := tb + (b - a); tt := tt + (d - b); n := n + 1
  let ms (x : Nat) : Float := (x.toFloat / 1e6)
  IO.println s!"N={N} base table {ms (t1 - t0)} ms, enumerate+order {ms (t2 - t1)} ms, {n} plans: build {ms tb} ms, time {ms tt} ms, best {best * 1e9} ns"
  if inp.size + out.size == 0 then return 1
  return 0

/-- `where N`: the same for the search by parts, first step (plans without blocking). -/
def whereMain (N : Nat) : IO UInt32 := do
  let inp := zeros (2 * N + 8)
  let out := zeros (2 * N + 16)
  let ia := (addr inp + 63) / 64 * 64
  let oa := (addr out + 63) / 64 * 64
  let mut last ← IO.monoNanosNow
  let base := baseTable N true
  if base.size == 0 then return 1
  let mut log := ""
  let ms (a b : Nat) : String := toString ((b - a).toFloat / 1e6)
  let t ← IO.monoNanosNow; log := log ++ s!"base {ms last t}"; last := t
  let cs := pruneParts N (enumerate N)
  if cs.size == 0 then return 1
  let t ← IO.monoNanosNow; log := log ++ s!" enumerate({cs.size}) {ms last t}"; last := t
  let nk := cs.foldl (fun n c => n + (c.parts N).length) 0
  if nk == 0 then return 1
  let t ← IO.monoNanosNow; log := log ++ s!" keys({nk}) {ms last t}"; last := t
  let mut seen : Std.HashSet PartKey := {}
  let mut tabs : Tables := {}
  let mut a := 0; let mut b := 0; let mut d := 0; let mut e := 0
  for c in cs do
    let ks := c.parts N
    if ks.all seen.contains then continue
    let t0 ← IO.monoNanosNow
    tabs := addTables N base tabs c.tables
    if tabs.size == 1000000 then return 1
    let t1 ← IO.monoNanosNow
    let some src := srcOf N true false base tabs c | continue
    if src.blobs.size == 1000000 then return 1
    let t2 ← IO.monoNanosNow
    let ps := splitSrc src ks.length
    let mut plans := #[]
    for (k, p) in ks.zip ps.toList do
      if !seen.contains k then
        seen := seen.insert k; plans := plans.push (← p.build false)
    let t3 ← IO.monoNanosNow
    discard <| timeRounds plans ia oa 4 5e-5
    let t4 ← IO.monoNanosNow
    a := a + (t1 - t0); b := b + (t2 - t1); d := d + (t3 - t2); e := e + (t4 - t3)
  IO.println s!"N={N} ms: {log} parts({seen.size}): tables({tabs.size}) {ms 0 a} src {ms 0 b} build {ms 0 d} time {ms 0 e}"
  if inp.size + out.size == 0 then return 1
  return 0

/-- `plan N K`: plan `K` times (as `LF_PLANNER` says); the plans and the planning times. -/
def planOnly (N k : Nat) : IO UInt32 := do
  let inp := zeros (2 * N + 1024)
  let out := zeros (2 * N + 2048)
  let ia := (addr inp + 4095) / 4096 * 4096
  let oa := (addr out + 4095) / 4096 * 4096 + 64
  for _ in [0:k] do
    let t0 ← IO.monoNanosNow
    let some (p, c) ← planMeasure N true ia oa (← effortFromEnv) | return 1
    let t1 ← IO.monoNanosNow
    let t ← timePlan p ia oa 9 1e-3
    IO.println s!"{N} {label c} {(t1 - t0).toFloat / 1e6} ms {t * 1e9} ns"
  if inp.size + out.size == 0 then return 1
  return 0

/-- `ab N ROUNDS LABEL LABEL …`: whole plans built as the planner's final ones, timed in turn: minimum,
lower quartile and median over the rounds, in ns. -/
def abMain (N rounds : Nat) (labels : List String) : IO UInt32 := do
  let base := baseTable N true
  let inp := zeros (2 * N + 1024)
  let out := zeros (2 * N + 2048)
  let ia := (addr inp + 4095) / 4096 * 4096
  let oa := (addr out + 4095) / 4096 * 4096 + 64
  let mut ps := #[]
  let mut names := #[]
  for l in labels do
    let f := l.splitOn ":"
    let mode : Mode := match f[0]! with | "inplace" => .inplace | "blocked" => .blocked | "stockham" => .stockham | "ctwo" => .ctwo | "cfused" => .cfused | _ => .csmall
    let c : Cand := { rs := ((f[1]!.splitOn "x").map String.toNat!).toArray, mode, T := f[2]!.toNat!, Q := f[3]!.toNat!, pf := f[4]!.toNat! }
    let some src := mkPlan N true c.rs c.mode c.T c.Q false base false c.pf | IO.eprintln s!"no plan {l}"; return 1
    let p ← src.build false
    ps := ps.push p; names := names.push l
  let mut ts : Array (Array Float) := ps.map fun _ => #[]
  for _ in [0:rounds] do
    for i in [0:ps.size] do
      let t ← timePlan ps[i]! ia oa 2 1e-4
      ts := ts.modify i (·.push (t * 1e9))
  for i in [0:ps.size] do
    let v := ts[i]!.qsort (· < ·)
    IO.println s!"{N} {names[i]!} {v[0]!} {v[v.size / 4]!} {v[v.size / 2]!}"
  if inp.size + out.size == 0 then return 1
  return 0

partial def findKern (fn : String) : PNode → Option PNode
  | .kern f a => if f == fn then some (.kern f a) else none
  | .loop _ _ _ _ _ ch _ => ch.toList.findSome? (findKern fn)
  | .copyIn _ _ ch => findKern fn ch

/-- `images DIR [PREFIX]`: for every forward function of the engine, a record that calls it as a
plan of some size does, with its tables: words in hexadecimal after a line `name N phase` (`phase`: the
address of the record modulo 64). `tools/costlab/kbench.c` runs variants of the function on it. -/
def imagesMain (dir pre : String) : IO UInt32 := do
  let mut todo : Std.HashSet String := {}
  for d in registry do
    if d.name.startsWith pre && !d.name.endsWith "_b" && (d.name.splitOn "_b_").length == 1 && d.name.startsWith "lfa_" then
      if !["lfa_loop", "lfa_copyin", "lfa_ploop"].contains d.name then todo := todo.insert d.name
  let sizes := (csmallSizes ++ (cfusedSet ++ ctwoSet).map (fun (x : Nat × Nat × Nat) => x.1 * x.2.1)).eraseDups ++
    [256, 512, 360, 504, 480, 600, 720, 840, 1024, 440, 880, 528, 616, 1320, 520, 1040, 624, 728, 1200, 2520, 1000, 1512,
     1800, 3960, 4680, 2016, 3024, 5040, 2048, 4096, 2640, 3520, 3360, 6160, 7920, 5544, 4320, 8640, 9360, 7560, 10080]
  for N in sizes do
    if todo.isEmpty then break
    let base := baseTable N true
    for c in enumerate N do
      for pf in [0, 2] do
        if pf == 2 && c.mode != .inplace then continue
        let some src := mkPlan N true c.rs c.mode 0 0 false base false pf | continue
        for (fn, _, _) in calls 1 src.root do
          if todo.contains fn then
            let some nd := findKern fn src.root | continue
            let (nd, bs) := isolate nd #[]
            let p ← ({ root := nd, blobs := bs.map fun b => src.blobs[b]! } : PlanSrc).build false
            todo := todo.erase fn
            let h ← IO.FS.Handle.mk s!"{dir}/{fn}.img" .write
            h.putStrLn s!"{fn} {N} {(addr p.mem).toNat % 64} {p.mem.size} {({ root := nd, blobs := bs.map fun b => src.blobs[b]! } : PlanSrc).capacity}"
            for i in [0:p.mem.size] do h.putStrLn (String.ofList (Nat.toDigits 16 (p.mem.get! i).toBits.toNat))
  IO.println s!"no plan found for: {todo.toList}"
  return 0

/-- `drift N SECONDS`: the clock and a fixed plan, over and over. -/
def drift (N secs : Nat) : IO UInt32 := do
  let base := baseTable N true
  let inp := zeros (2 * N + 1024)
  let out := zeros (2 * N + 2048)
  let ia := (addr inp + 4095) / 4096 * 4096
  let oa := (addr out + 4095) / 4096 * 4096 + 64
  let some c := (enumerate N).back? | return 1
  let some p ← build N true false base c | return 1
  let start ← IO.monoMsNow
  repeat
    let a ← IO.monoNanosNow
    calibRaw 2000
    let b ← IO.monoNanosNow
    let t ← timePlan p ia oa 3 2e-4
    let now ← IO.monoMsNow
    IO.println s!"{now - start} {(b - a).toFloat / 64000} {t * 1e9}"
    if now - start > secs * 1000 then break
    IO.sleep 20
  if inp.size + out.size == 0 then return 1
  return 0

def candsMain (N : Nat) (full : Bool) : IO UInt32 := do
  let base := baseTable N true
  for c in space N full do
    let some src := mkPlan N true c.rs c.mode c.T c.Q false base false c.pf | continue
    let ks := (calls 1 src.root).map fun (f, as, m) => s!"{f}({",".intercalate (as.map toString)})*{m}"
    IO.println s!"{N} {label c} {" ".intercalate ks}"
  return 0

def timeMain (N rounds : Nat) (tmin : Float) (seed : Nat) (full : Bool) (keep : Nat) : IO UInt32 := do
  let base := baseTable N true
  let cs := space N full
  let inp := zeros (2 * N + 1024)
  let out := zeros (2 * N + 2048)
  let ia := (addr inp + 4095) / 4096 * 4096
  let oa := (addr out + 4095) / 4096 * 4096 + 64
  let mut ts : Array (Array Float) := cs.map fun _ => #[]
  let mut rng : Rng := ⟨UInt64.ofNat (seed * 7919 + 88172645463325252)⟩
  let mut alive := Array.range cs.size
  for r in [0:rounds] do
    let (ord, rng') := shuffle alive rng
    rng := rng'
    for i in ord do
      let c := cs[i]!
      let some p ← build N true false base c | continue
      let t ← timePlan p ia oa 3 tmin
      ts := ts.modify i (·.push (t * 1e9))
    if r == 0 then
      alive := (alive.filter fun i => ts[i]!.size > 0).qsort fun a b => ts[a]![0]! < ts[b]![0]!
      alive := alive.extract 0 (max 8 (alive.size * keep / 100))
  for i in [0:cs.size] do
    if ts[i]!.size > 0 then
      IO.println s!"{N} {label cs[i]!} {" ".intercalate (ts[i]!.toList.map toString)}"
  if inp.size + out.size == 0 then return 1
  return 0

partial def key : PNode → String
  | .kern fn args => s!"{fn}({",".intercalate (args.toList.map fun | .imm v => toString v | .blob _ => "t")})"
  | .loop c a b d _ ch _ => s!"[{c},{a},{b},{d}:{"+".intercalate (ch.toList.map key)}]"
  | .copyIn _ _ ch => key ch

def topNodes (src : PlanSrc) : Array PNode :=
  match src.root with | .loop 1 _ _ _ _ ch _ => ch | n => #[n]

/-- `passes N ROUNDS TMIN_US [SPACE]`: time every distinct part (pass, or phase of a blocked plan) of the
candidates by itself: `key | ns per round`; then, on lines starting with `P`, the parts of each
candidate. -/
def passesMain (N rounds : Nat) (tmin : Float) (full : Bool) : IO UInt32 := do
  let base := baseTable N true
  let inp := zeros (2 * N + 1024)
  let out := zeros (2 * N + 2048)
  let ia := (addr inp + 4095) / 4096 * 4096
  let oa := (addr out + 4095) / 4096 * 4096 + 64
  let mut ids : Std.HashMap String Nat := {}
  let mut parts : Array PlanSrc := #[]
  for c in space N full do
    let some src := mkPlan N true c.rs c.mode c.T c.Q false base false c.pf | continue
    let mut ks : List Nat := []
    for n in topNodes src do
      let k := key n
      if !ids.contains k then
        let (n', bs) := isolate n #[]
        ids := ids.insert k parts.size
        parts := parts.push { root := .seq #[n'], blobs := bs.map (src.blobs[·]!) }
      ks := ks ++ [ids.getD k 0]
    IO.println s!"P {N} {label c} {" ".intercalate (ks.map toString)}"
  let mut ts : Array (Array Float) := parts.map fun _ => #[]
  for _ in [0:rounds] do
    for i in [0:parts.size] do
      let p ← parts[i]!.build false
      let t ← timePlan p ia oa 3 tmin
      ts := ts.modify i (·.push (t * 1e9))
  for (k, i) in ids.toList do
    IO.println s!"{N} {i} {k} {" ".intercalate (ts[i]!.toList.map toString)}"
  if inp.size + out.size == 0 then return 1
  return 0

def kernels (pre : String) : IO UInt32 := do
  match engineFile (only := (·.startsWith pre)) with
  | .error e => IO.eprintln e; return 1
  | .ok f =>
      for fn in f.fns do
        for (_, w, is) in fn.blocks do
          let p := portsOf is.toList
          IO.println s!"{fn.name} {w.lanes} {is.size} {p.fp} {p.shuf} {p.load} {p.store} {p.bound} {(Sim.cycles8 is).toFloat / 8} {Sim.chain is}"
      return 0

/-- `emit OUT PREFIX [RULE]`: only the functions whose names start with `PREFIX`, without the
function table, with generator options `RULE` (`GenOpts.rules`); prints their measures. -/
def emitMain (out pre : String) (rules : List String) : IO UInt32 := do
  match engineFile (GenOpts.rules rules) (·.startsWith pre) with
  | .error e => IO.eprintln e; return 1
  | .ok f =>
      let f := { f with extra := #[], fns := f.fns.filter (·.name.startsWith pre) }
      IO.FS.writeFile out f.print
      for fn in f.fns do
        for (_, w, is) in fn.blocks do
          let p := portsOf is.toList
          IO.println s!"{fn.name} {w.lanes} {is.size} {p.fp} {p.shuf} {p.load} {p.store} {p.bound} {(Sim.cycles8 is).toFloat / 8} {Sim.chain is}"
      return 0

/-- `variants DIR FN DRAWN`: the function under every choice of the allocator's options (32, and the
generator's own choice, `s1`; then `DRAWN` with drawn orders), one file each, and their measures on standard output:
`tag instrs arith shuffles loads stores bound cycles chain` (sums over the blocks). -/
def variantsMain (dir fn : String) (extra : Nat) : IO UInt32 := do
  let mut seen : Std.HashMap String String := {}
  let mut opts : List (String × GenOpts) := [("s1", {})]
  for s in [2:10] do
    for f in [1, 2] do
      for c in [0, 4] do
        opts := opts ++ [(s!"s{s}f{f}c{c}", { foldLimit := f, sched := s, foldAlso := [], constAlso := [c] })]
  for i in [0:extra] do
    let s := 10 + i; let f := 1 + i / 2 % 2; let c := 4 * (i / 4 % 2)
    opts := opts ++ [(s!"s{s}f{f}c{c}", { foldLimit := f, sched := s, foldAlso := [], constAlso := [c] })]
  for (tag, o) in opts do
    match engineFile (fun _ => o) (· == fn) with
    | .error e => IO.eprintln s!"{fn} {tag}: {e}"
    | .ok f =>
        let f := { f with extra := #[], fns := f.fns.filter (·.name == fn) }
        let txt := f.print
        if let some t := seen[txt]? then
          IO.println s!"{tag} = {t}"
          continue
        seen := seen.insert txt tag
        IO.FS.writeFile s!"{dir}/{tag}.s" txt
        let mut n := 0; let mut p : Ports := {}; let mut b := 0; let mut cy := 0; let mut ch := 0
        for fn in f.fns do
          for (_, _, is) in fn.blocks do
            let q := portsOf is.toList
            n := n + is.size; p := p + q; b := b + q.bound; cy := cy + Sim.cycles8 is; ch := ch + Sim.chain is
        IO.println s!"{tag} {n} {p.fp} {p.shuf} {p.load} {p.store} {b} {cy.toFloat / 8} {ch}"
  return 0

/-- `align N ROUNDS`: the planner's plan (made on arrays that start on a cache line) on arrays that
start `d` bytes after one, for `d = 0, 8, …, 56`, the input, the output, or both moved; and the plan
the planner makes on arrays moved by 8. Minimum over the rounds, ns, as multiples of `d = 0`. -/
def alignMain (N rounds : Nat) : IO UInt32 := do
  let inp := zeros (2 * N + 2048)
  let out := zeros (2 * N + 2048)
  let ia := (addr inp + 4095) / 4096 * 4096
  let oa := (addr out + 4095) / 4096 * 4096 + 64
  let some (p, c) ← planMeasure N true ia oa (← effortFromEnv) | return 1
  let some (p8, c8) ← planMeasure N true (ia + 8) (oa + 8) (← effortFromEnv) | return 1
  let mut runs : Array (String × Plan × USize × USize) := #[("own plan at 8", p8, ia + 8, oa + 8)]
  for d in [0, 8, 16, 32, 48] do
    runs := (runs.push (s!"in {d}", p, ia + d, oa)).push (s!"out {d}", p, ia, oa + d)
    runs := runs.push (s!"both {d}", p, ia + d, oa + d)
  let mut ts : Array Float := runs.map fun _ => 1e30
  for _ in [0:rounds] do
    for i in [0:runs.size] do
      let (_, q, a, b) := runs[i]!
      let t ← timePlan q a b 3 3e-5
      if t < ts[i]! then ts := ts.set! i t
  let t0 := ts[1]!
  IO.println s!"{N} {label c} {t0 * 1e9} ns; planned at 8: {label c8}"
  for i in [0:runs.size] do IO.println s!"  {runs[i]!.1}: {ts[i]! / t0}"
  if inp.size + out.size == 0 then return 1
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["phases", n] => phases n.toNat!
  | ["align", n, r] => alignMain n.toNat! r.toNat!
  | ["plan", n, k] => planOnly n.toNat! k.toNat!
  | ["drift", n, k] => drift n.toNat! k.toNat!
  | "ab" :: n :: r :: ls => abMain n.toNat! r.toNat! ls
  | "images" :: d :: pre => imagesMain d (pre.headD "")
  | ["variants", d, fn, n] => variantsMain d fn n.toNat!
  | ["where", n] => whereMain n.toNat!
  | "cands" :: n :: sp => candsMain n.toNat! (sp.head? == some "full")
  | "kernels" :: pre => kernels (pre.headD "")
  | "emit" :: out :: pre :: rules => emitMain out pre rules
  | "passes" :: n :: r :: us :: sp => passesMain n.toNat! r.toNat! (us.toNat!.toFloat * 1e-6) (sp.head? == some "full")
  | "time" :: n :: r :: us :: seed :: rest =>
      timeMain n.toNat! r.toNat! (us.toNat!.toFloat * 1e-6) seed.toNat! (rest.head? == some "full")
        ((rest.getD 1 "100").toNat!)
  | _ => IO.eprintln "usage: see scripts/CostLab.lean"; return 1
