import LeanFFTW.Native.Exec
import LeanFFTW.Gen.OpCount

/-!
The timing half of docs/COST_MEASURES.md on any machine that runs Lean: which cheap measure finds
the fastest plan of the Lean-compiled backend (`LeanFFTW/Native`, no assembly)?

`passlab K …`: for each size `2^K`, all plans with radices 2, 4, 8, 16, in every order, with at
most one pass more than the fewest possible. Each plan is timed in interleaved rounds (minimum),
and each measure is scored by the plan it would pick:

* `ops`: arithmetic operations; `ops+mem`: arithmetic and memory operations;
* `passes`: the sum of separately timed passes, each distinct pass timed once;
* `one look`: a single quick timing of every plan (a round that the reference does not use).

`regret 1` is the time of the measure's pick over the time of the fastest plan, `regret 4` that of
the fastest among its four best; `rank` is the Spearman correlation with the reference time;
`cost` the time spent measuring. Tools: `tools/costlab/m4.sh`.
-/

open LeanFFTW LeanFFTW.Gen LeanFFTW.Native

/-- Radix sequences with product `2^k` and exactly `s` passes. -/
def seqsOf : Nat → Nat → List (List Nat)
  | 0, k => if k == 0 then [[]] else []
  | s + 1, k => [1, 2, 3, 4].flatMap fun e =>
      if e ≤ k then (seqsOf s (k - e)).map (2 ^ e :: ·) else []

def plansOf (k : Nat) : List (List Nat) :=
  let s := (k + 3) / 4
  seqsOf s k ++ seqsOf (s + 1) k

/-- Counts of the kernels: `(R, twiddled) ↦ (arithmetic, memory)` operations per butterfly. -/
def counts : Array (Nat × Bool × Nat × Nat) :=
  #[2, 4, 8, 16].flatMap fun R => #[false, true].map fun tw =>
    let k := butterflyK true R tw
    (R, tw, bflyCost .arith k R tw, bflyCost .mem k R tw)

def opCount (cs : Array (Nat × Bool × Nat × Nat)) (N : Nat) (mem : Bool) (rs : List Nat) : Float :=
  let one (R : Nat) (tw : Bool) : Nat :=
    match cs.find? fun c => c.1 == R && c.2.1 == tw with
    | some (_, _, a, m) => (if mem then a + m else a) * (N / R)
    | none => 0
  match rs with
  | [] => 0
  | R :: l => (l.foldl (fun n R => n + one R true) (one R false)).toFloat

/-- Nanoseconds per run of `f`: one measurement of `n` runs. -/
def look (n : Nat) (f : FloatArray → FloatArray) (y : FloatArray) : IO (Float × FloatArray) := do
  let mut y := f y
  let t0 ← IO.monoNanosNow
  for _ in [0:n] do y := f y
  let t1 ← IO.monoNanosNow
  return ((t1 - t0).toFloat / n.toFloat, y)

/-- Runs that take about `ns` nanoseconds. -/
def runsFor (ns : Float) (f : FloatArray → FloatArray) (y : FloatArray) : IO (Nat × FloatArray) := do
  let mut n := 1
  let mut y := y
  repeat
    let (t, y') ← look n f y
    y := y'
    if t * n.toFloat ≥ ns / 4 then return (max 1 (ns / t).ceil.toUInt64.toNat, y)
    n := 4 * n
  return (n, y)

/-- Minimum over `rounds` interleaved rounds for each function; also the times of round 0. -/
def timeRounds (fs : Array (FloatArray → FloatArray)) (y : FloatArray) (rounds : Nat) (ns : Float) :
    IO (Array Float × Array Float) := do
  let mut y := y
  let mut reps : Array Nat := #[]
  for f in fs do
    let (n, y') ← runsFor ns f y
    y := y'; reps := reps.push n
  let mut first : Array Float := #[]
  let mut best : Array Float := fs.map fun _ => 1e30
  for r in [0:rounds + 1] do
    for i in [0:fs.size] do
      let (t, y') ← look reps[i]! fs[i]! y
      y := y'
      if r == 0 then first := first.push t else if t < best[i]! then best := best.set! i t
  if y.size == 7 then IO.println ""
  return (best, first)

/-- The passes of plan `p`, as `execInto` runs them; the key of a pass says what its time depends
on: the place of the first leaves (they fix all the others), or radix and distance. -/
unsafe def partsU (p : Plan) (x : FloatArray) :
    Array (String × (FloatArray → FloatArray)) := Id.run do
  let R0 := p.rs[0]!
  let n := (p.N / R0).toUSize
  let ofs := p.ofs
  let mut out := #[(s!"leaf {R0} {p.ofs[1]!} {p.ofs[2]!} {p.ofs[3]!}", fun y => leafPassf R0 x ofs n n y)]
  for t in [1:p.rs.size] do
    let R := p.rs[t]!
    let ns := passNs p.rs t
    let tw := p.tws[t]!
    let nB := (p.N / (ns * R)).toUSize
    out := out.push (s!"dit {R} {ns}", fun y => ditPassf R tw ns.toUSize nB y)
  return out

@[implemented_by partsU]
opaque parts (p : Plan) (x : FloatArray) : Array (String × (FloatArray → FloatArray))

def ranks (v : Array Float) : Array Float := Id.run do
  let idx := (Array.range v.size).qsort fun i j => v[i]! < v[j]!
  let mut r := v
  for i in [0:idx.size] do r := r.set! idx[i]! i.toFloat
  return r

def spearman (a b : Array Float) : Float :=
  let ra := ranks a
  let rb := ranks b
  let d := (ra.zip rb).foldl (fun s (x, y) => s + (x - y) * (x - y)) 0
  let n := a.size.toFloat
  1 - 6 * d / (n * (n * n - 1))

def regret (k : Nat) (m t : Array Float) : Float :=
  let best := t.foldl min 1e30
  let idx := (Array.range m.size).qsort fun i j => m[i]! < m[j]!
  (idx.extract 0 k).foldl (fun b i => min b t[i]!) 1e30 / best

def fmt (x : Float) : String :=
  let n := (x * 1000).round.toInt64.toInt
  let s := toString (n.natAbs % 1000)
  s!"{if n < 0 then "-" else ""}{n.natAbs / 1000}.{"".pushn '0' (3 - s.length)}{s}"

def pad (w : Nat) (s : String) : String := "".pushn ' ' (w - s.length) ++ s

/-- `Plan.make?` for many plans of one size, which computes every twiddle table once instead of
once per plan and pass; the tables are the same by definition (`refTw`). -/
unsafe def plansU (N : Nat) (rss : List (Array Nat)) : Array Plan := Id.run do
  let tab := Trig.cosSin2PiTable N
  let mut memo : Std.HashMap (Nat × Nat) FloatArray := {}
  let mut out := #[]
  for rs in rss do
    if h : validPlan N rs = true then
      let mut tws : Array FloatArray := #[]
      for t in [0:rs.size] do
        let key := (rs.getD t 1, passNs rs t)
        let tw := memo.getD key ⟨#[]⟩
        let tw := if tw.size > 0 then tw else ⟨(passTwiddles tab true N key.1 key.2).data⟩
        memo := memo.insert key tw
        tws := tws.push tw
      out := out.push { fwd := true, N, rs, tws, ofs := ⟨(leafOffsets N rs).map (·.toFloat)⟩, valid := h, hofs := lcProof, htws := lcProof }
  return out

@[implemented_by plansU]
opaque makePlans (N : Nat) (rss : List (Array Nat)) : Array Plan

def study (k rounds : Nat) (cs : Array (Nat × Bool × Nat × Nat)) :
    IO (Array (String × Float × Float × Float × Float)) := do
  let N := 2 ^ k
  let x := zeros (2 * N)
  let plans := makePlans N ((plansOf k).map List.toArray)
  -- the distinct passes, each timed once (4 rounds of 50 µs)
  let mut ids : Std.HashMap String Nat := {}
  let mut fs : Array (FloatArray → FloatArray) := #[]
  let mut use : Array (Array Nat) := #[]
  for p in plans do
    let mut u := #[]
    for (key, f) in parts p x do
      if !ids.contains key then
        ids := ids.insert key fs.size
        fs := fs.push f
      u := u.push ids[key]!
    use := use.push u
  let t0 ← IO.monoNanosNow
  let (pt, _) ← timeRounds fs (zeros (2 * N)) 4 5e4
  let t1 ← IO.monoNanosNow
  -- the plans: a first look at each, then the reference
  let run := plans.map fun p => fun y => execInto p x y
  let (ref, one) ← timeRounds run (zeros (2 * N)) rounds 2e5
  let t2 ← IO.monoNanosNow
  let sums := use.map fun u => u.foldl (fun s i => s + pt[i]!) 0
  let ms := (t1 - t0).toFloat / 1e6
  let ma := (t2 - t1).toFloat / 1e6
  let b := (Array.range plans.size).foldl (fun b i => if ref[i]! < ref[b]! then i else b) 0
  IO.println s!"2^{k}: {plans.size} plans, {fs.size} distinct passes; fastest {(plans[b]?.map (·.rs)).getD #[]} {fmt (ref[b]! / 1000)} us; slowest is {fmt (ref.foldl max 0 / ref[b]!)} times that"
  let ls := plans.map fun p => p.rs.toList
  let mut out := #[]
  for (nm, m, c) in [("ops", ls.map (opCount cs N false), 0.0), ("ops+mem", ls.map (opCount cs N true), 0.0),
      ("passes", sums, ms), ("one look", one, ma / (rounds + 1).toFloat)] do
    out := out.push (nm, regret 1 m ref, regret 4 m ref, spearman m ref, c)
    IO.println s!"  {pad 9 nm}  regret 1 {fmt (regret 1 m ref)}  regret 4 {fmt (regret 4 m ref)}  rank {pad 6 (fmt (spearman m ref))}  cost {fmt c} ms"
  (← IO.getStdout).flush
  return out

def main (args : List String) : IO UInt32 := do
  let ks := if args.isEmpty then (List.range 11).map (· + 10) else args.map String.toNat!
  let mut all : Array (Array (String × Float × Float × Float × Float)) := #[]
  for k in ks do all := all.push (← study k 8 counts)
  let some r0 := all[0]? | return 0
  IO.println s!"all {all.size} sizes: geometric mean of regret 1 and regret 4, worst regret 4, mean rank"
  for i in [0:r0.size] do
    let col := all.map (·[i]!)
    let gm (f : (String × Float × Float × Float × Float) → Float) : Float :=
      ((col.foldl (fun s c => s + (f c).log) 0) / col.size.toFloat).exp
    IO.println s!"  {pad 9 r0[i]!.1}  {fmt (gm (·.2.1))}  {fmt (gm (·.2.2.1))}  {fmt (col.foldl (fun m c => max m c.2.2.1) 0)}  {fmt ((col.foldl (fun s c => s + c.2.2.2.1) 0) / col.size.toFloat)}"
  return 0
