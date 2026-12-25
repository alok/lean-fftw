/-
Copyright (c) 2026 Lean FFTW contributors. Released under MIT license.
-/
import LeanFFTW.Asm.Plan
import LeanFFTW.Gen.OpCount

/-!
# The planner of the assembly engine

For a size `N` the planner chooses the radix sequence and the schedule that run fastest on
this machine, by measuring candidates, as FFTW's planner does. Everything here is Lean: the
candidates are plans built by `LeanFFTW/Asm/Plan.lean` (records in a `FloatArray`), run by
the generated assembly. A plan is an ordinary Lean value; plans that lose are freed by
reference counting.

The only raw addresses are those of the caller's arrays, which the planner times on (as
FFTW does) and which it overwrites.
-/

namespace LeanFFTW.Asm.Planner

open LeanFFTW LeanFFTW.Gen

/-- A candidate plan: radix sequence, schedule and (in-place schedule) cache blocking. -/
structure Cand where
  rs : Array Nat
  mode : Mode
  T : Nat := 0
  Q : Nat := 0
  /-- the loops over groups of blocks and over chunks of columns run on the thread pool -/
  par : Bool := false
  /-- prefetch variant of the first pass (`leafPrefetch`) -/
  pf : Nat := 0
  /-- measured seconds per transform -/
  t : Float := 1e30
  deriving Inhabited

/-! ## Enumeration: a first radix, then a monotone tail -/

def firsts : Array Nat := #[2, 4, 8, 16, 32]
def mids : Array Nat := #[32, 16, 8, 4, 2]
/-- radices of the plans of sizes that are not powers of two -/
def firstsM : Array Nat :=
  #[2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16] ++
    (bstk0Radices.filter fun R => !stkRadices.contains R).toArray
def midsM : Array Nat := #[32, 25, 20, 16, 15, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2]

def isPow2 (N : Nat) : Bool := N &&& (N - 1) == 0
def maxPass : Nat := 24

/-- Schedules that cover a radix sequence. -/
def modesOf (N : Nat) (rs : Array Nat) : List Mode :=
  let two (set : List (Nat × Nat × Nat)) : Bool :=
    rs.size == 2 && [4, 2].any fun vlc => set.contains (rs[0]!, rs[1]!, vlc)
  (if rs == #[N] && csmallSizes.contains N then [.csmall] else []) ++
  (if two cfusedSet then [.cfused] else []) ++
  (if two ctwoSet then [.ctwo] else []) ++
  (if rs.size ≥ 2 && (leafRadices.contains rs[0]! || leafGRadices.contains rs[0]!) &&
      ((rs.extract 1 rs.size).all fun R => ditRadices.contains R || ditRadicesM.contains R) &&
      N / rs[0]! ≥ 8 then [.inplace] else []) ++
  (if !isPow2 N && rs.all stkRadices.contains then [.stockham] else []) ++
  (if !isPow2 N && rs.size ≥ 2 && bstk0Radices.contains rs[0]! && N / rs[0]! ≥ 8 &&
      (rs.extract 1 rs.size).all stkRadices.contains then [.blocked] else [])

def emitAll (N : Nat) (rs : Array Nat) (acc : Array Cand) : Array Cand :=
  (modesOf N rs).foldl (fun acc mode => acc.push { rs, mode }) acc

/-- Tails of radix sequences for the remaining size `M`. `dir = 0`: non-increasing radices
(`mids[i]`, `i ≥ lo`); `dir = 1`: non-decreasing and not constant (constant tails are
enumerated by `dir = 0`). -/
partial def tails (mids : Array Nat) (N : Nat) (rs : Array Nat) (M lo dir : Nat)
    (first strict : Bool) (acc : Array Cand) : Array Cand :=
  if M == 1 then (if dir == 0 || strict then emitAll N rs acc else acc)
  else if rs.size ≥ maxPass then acc
  else (List.range mids.size).foldl (fun acc i =>
    if (if dir == 0 then i < lo else i > lo) then acc
    else
      let m := mids[i]!
      if M % m == 0 then
        tails mids N (rs.push m) (M / m) i dir false (strict || (!first && i != lo)) acc
      else acc) acc

/-- All candidate plans of `N` (radix sequences × schedules). -/
def enumerate (N : Nat) : Array Cand := Id.run do
  let (fs, ms) := if isPow2 N then (firsts, mids) else (firstsM, midsM)
  let mut acc : Array Cand := emitAll N #[N] #[]
  for f in fs do
    if N % f == 0 && N > f then
      acc := tails ms N #[f] (N / f) 0 0 true false acc
      acc := tails ms N #[f] (N / f) (ms.size - 1) 1 true false acc
  -- two-pass kernels whose radices are not all among the above
  for (a, b, _) in cfusedSet ++ ctwoSet do
    if a * b == N && !(acc.any fun c => c.rs == #[a, b]) then acc := emitAll N #[a, b] acc
  return acc

/-! ## Measurement -/

def seconds (t0 t1 : Nat) : Float := (t1 - t0).toFloat * 1e-9

/-- Minimum over `k` measurements of at least `tmin` seconds each (the repetition count is
doubled until one measurement lasts `tmin`). If the first measurement exceeds `cutoff`, it
is returned at once: the candidate has lost the race. -/
def timePlan (p : Plan) (inp out : USize) (k : Nat) (tmin : Float) (cutoff : Float := 1e30) :
    IO Float := do
  p.run inp out 1
  let mut reps : Nat := 1
  repeat
    let t0 ← IO.monoNanosNow
    p.run inp out reps.toUSize
    let t1 ← IO.monoNanosNow
    if seconds t0 t1 ≥ tmin || reps ≥ 2 ^ 24 then break
    reps := reps * 2
  let mut best : Float := 1e30
  for _ in [0:k] do
    let t0 ← IO.monoNanosNow
    p.run inp out reps.toUSize
    let t1 ← IO.monoNanosNow
    let d := seconds t0 t1 / reps.toFloat
    if d < best then best := d
    if best > cutoff then break
  return best

/-- Build the plan of a candidate. -/
def build (N : Nat) (fwd inplace : Bool) (base : FloatArray) (c : Cand) : IO (Option Plan) := do
  let some src := mkPlan N fwd c.rs c.mode c.T c.Q inplace base c.par c.pf | return none
  return some (← src.build inplace)

/-- Build and time. -/
def measure (N : Nat) (fwd inplace : Bool) (base : FloatArray) (inp out : USize) (cutoff : Float)
    (c : Cand) : IO Cand := do
  let some p ← build N fwd inplace base c | return { c with t := 1e30 }
  let t ← timePlan p inp out 5 2e-4 cutoff
  return { c with t }

def byTime (a b : Cand) : Bool := a.t < b.t

/-! ## Operation counts of candidates -/

/-- Per-butterfly `(arithmetic operations, memory operations)` of every radix used by the
candidates (`bflyCost` with `Weights.arith` and `Weights.mem`). -/
def bflyTable (fwd : Bool) (cs : Array Cand) : Std.HashMap (Nat × Bool) (Nat × Nat) := Id.run do
  let mut tab : Std.HashMap (Nat × Bool) (Nat × Nat) := {}
  for c in cs do
    for t in [0:c.rs.size] do
      let key := (c.rs[t]!, decide (t ≥ 1))
      if !tab.contains key then
        let k := butterflyK fwd key.1 key.2
        tab := tab.insert key (bflyCost .arith k key.1 key.2, bflyCost .mem k key.1 key.2)
  return tab

/-- `(stockhamCost .arith, stockhamCost .mem)` of a candidate (`stockhamCost_eq_by`). -/
def counts (tab : Std.HashMap (Nat × Bool) (Nat × Nat)) (N : Nat) (c : Cand) : Nat × Nat :=
  (stockhamCostBy (fun R tw => (tab.getD (R, tw) (0, 0)).1) N c.rs,
   stockhamCostBy (fun R tw => (tab.getD (R, tw) (0, 0)).2) N c.rs)

def modeTag : Mode → String
  | .csmall => "csmall" | .cfused => "cfused" | .ctwo => "ctwo" | .inplace => "inplace"
  | .stockham => "stockham"
  | .blocked => "blocked"

/-- Optional log of every measured candidate (`LF_PLAN_LOG=<file>`). -/
def logCands (N : Nat) (fwd : Bool) (stage : String) (cs : Array Cand) : IO Unit := do
  let some path ← IO.getEnv "LF_PLAN_LOG" | return
  let h ← IO.FS.Handle.mk path .append
  let tab := bflyTable fwd cs
  for c in cs do
    let (a, m) := counts tab N c
    h.putStrLn s!"{N} {if fwd then 1 else 0} {stage}{if c.par then "-par" else ""} {modeTag c.mode} {c.T} {c.Q} {c.t * 1e9} {a} {m} {c.rs.toList}"

/-! ## Plans as sums of their parts

A plan is a sequence of passes, and candidates share most of them: a pass depends on its
radix and on the product of the radices before it, not on the rest of the plan. So the
planner times each distinct pass once, by itself, and predicts the time of a candidate by the
sum (`docs/COST_MEASURES.md`: on sizes held out from the study this ranked plans better than
operation counts, port counts, or simulated cycles with a memory model). A plan with cache
blocking has two parts, its two phases. Only the few candidates with the smallest sums are
built and timed whole. The twiddle tables are shared by all the parts and candidates. -/

/-- Twiddle tables shared by plans, on 64-byte boundaries, with their addresses. -/
abbrev Tables := Std.HashMap TwKey (FloatArray × USize)

/-- Twiddle tables a candidate reads. -/
def Cand.tables (c : Cand) : List TwKey :=
  (List.range c.rs.size).tail.filterMap fun t =>
    let R := c.rs[t]!
    let ns := passNs c.rs t
    match c.mode with
    | .inplace => some (.dit R ns)
    | .stockham => some (.stk R ns)
    | .blocked => some (.bstk R ns c.rs[0]!)
    | _ => none

/-- Add tables. -/
def addTables (N : Nat) (base : FloatArray) (tabs : Tables) (ks : List TwKey) : Tables :=
  ks.foldl (fun tabs k =>
    if tabs.contains k then tabs else
      let mem := FloatArray.emptyWithCapacity (k.size + 8)
      let pad := (8 - (addr mem).toNat / 8 % 8) % 8
      let mem := (List.range pad).foldl (fun m _ => m.push 0.0) mem
      let tab := k.table base N mem
      tabs.insert k (tab, addr tab + (8 * pad).toUSize)) tabs

/-- The plan of a candidate, with its twiddles in `tabs`. A table that is not there is left
out: the passes that read it must not be run. -/
def srcOf (N : Nat) (fwd inplace : Bool) (base : FloatArray) (tabs : Tables) (c : Cand) :
    Option PlanSrc :=
  mkPlan N fwd c.rs c.mode c.T c.Q inplace base c.par c.pf
    (some fun k => match tabs[k]? with
      | some (_, a) => .ext a
      | none => .ext 0)

/-- What the time of a part depends on: the kind of part and some numbers. -/
abbrev PartKey := Nat × List Nat

/-- The parts of a candidate, in order. -/
def Cand.parts (N : Nat) (c : Cand) : List PartKey :=
  let s := c.rs.size
  let last (t : Nat) : Nat := if t == s - 1 then 1 else 0
  let ns (t : Nat) : Nat := passNs c.rs t
  -- where the first pass writes its first leaves (the places of the others follow from these)
  let leaves : List Nat := [1, 2, 3, 4].map fun d => digitRev (c.rs.toList.drop 1) d
  let passes (k : Nat) : List PartKey :=
    (List.range s).tail.map fun t => (k, [c.rs[t]!, ns t, last t])
  match c.mode with
  | .csmall | .cfused | .ctwo => [(0, (modeTag c.mode).length :: c.rs.toList)]
  | .stockham => (1, [c.rs[0]!]) :: passes 2
  | .blocked => (3, [c.rs[0]!]) :: (passes 4).map fun (k, l) => (k, c.rs[0]! :: l)
  | .inplace =>
      if c.T == 0 then
        (5, c.rs[0]! :: c.pf :: (if isPow2 N then leaves else [])) :: passes 6
      else [(7, c.pf :: (c.rs.toList.take c.T ++ 0 :: leaves)), (8, c.Q :: c.rs.toList.drop c.T)]

/-- A node with the tables it uses numbered `0, 1, …` in order of use, and which they were. -/
partial def isolate (n : PNode) (m : Array Nat) : PNode × Array Nat :=
  let idx (m : Array Nat) (b : Nat) : Nat × Array Nat :=
    match m.findIdx? (· == b) with
    | some i => (i, m)
    | none => (m.size, m.push b)
  match n with
  | .kern fn args =>
      let (out, m) := args.foldl (fun (out, m) a => match a with
        | .blob b => let (i, m) := idx m b; (out.push (PArg.blob i), m)
        | a => (out.push a, m)) (#[], m)
      (.kern fn out, m)
  | .loop c a b d tab ch par =>
      let (tab, m) := match tab with
        | some b => let (i, m) := idx m b; (some i, m)
        | none => (none, m)
      let (out, m) := ch.foldl (fun (out, m) x => let (y, m) := isolate x m; (out.push y, m)) (#[], m)
      (.loop c a b d tab out par, m)
  | .copyIn bytes b ch =>
      let (i, m) := idx m b
      let (y, m) := isolate ch m
      (.copyIn bytes i y, m)

/-- The parts of a plan, as plans: `n` of them, the first taking what is left over (the copy
of the input of an in-place transform, a first pass in two pieces). -/
def splitSrc (p : PlanSrc) (n : Nat) : Array PlanSrc :=
  let part (nd : PNode) : PlanSrc :=
    let (nd, bs) := isolate nd #[]
    { root := nd, blobs := bs.map (p.blobs[·]!) }
  let (wrap, inner) : (PNode → PNode) × PNode := match p.root with
    | .copyIn b i ch => (.copyIn b i, ch)
    | nd => (id, nd)
  match inner with
  | .loop 1 _ _ _ none ch _ =>
      if n ≤ 1 || ch.size < n then #[part p.root] else
        let k := ch.size - (n - 1)
        #[part (wrap (.seq (ch.extract 0 k)))] ++ (ch.extract k ch.size).map fun c => part (.seq #[c])
  | _ => #[part p.root]

/-- Time several plans in turn, `rounds` times, and take the minimum of each: a disturbance
of the machine lasts tens of milliseconds, so it seldom hits the same plan in every round. One
measurement lasts about `tmin` seconds, or one run if that is longer. -/
def timeRounds (ps : Array Plan) (inp out : USize) (rounds : Nat) (tmin : Float) :
    IO (Array Float) := do
  let mut ts : Array Float := ps.map fun _ => 1e30
  let mut reps : Array Nat := ps.map fun _ => 1
  for r in [0:rounds] do
    for i in [0:ps.size] do
      let p := ps[i]!
      if r == 0 then
        -- find the number of runs that lasts `tmin`
        p.run inp out 1
        for _ in [0:12] do
          let n := reps[i]!
          let t0 ← IO.monoNanosNow
          p.run inp out n.toUSize
          let t1 ← IO.monoNanosNow
          let d := seconds t0 t1
          if d ≥ 0.5 * tmin then
            ts := ts.set! i (d / n.toFloat)
            break
          reps := reps.set! i
            (if d < 0.05 * tmin then n * 8 else (n.toFloat * tmin / d).ceil.toUInt64.toNat)
      else
        let n := reps[i]!
        if n > 1 then p.run inp out 1
        let t0 ← IO.monoNanosNow
        p.run inp out n.toUSize
        let t1 ← IO.monoNanosNow
        let t := seconds t0 t1 / n.toFloat
        if t < ts[i]! then ts := ts.set! i t
  return ts

/-- State of the search: tables, parts and their times. -/
structure PartTimes where
  tabs : Tables := {}
  t : Std.HashMap PartKey Float := {}

/-- Time the parts of `cs` that are not timed yet and that `want` accepts. -/
def timeParts (N : Nat) (fwd inplace : Bool) (base : FloatArray) (inp out : USize)
    (st : PartTimes) (cs : Array Cand) (want : PartKey → Bool := fun _ => true) :
    IO PartTimes := do
  let mut st := st
  let mut todo : Array PartKey := #[]
  let mut plans : Array Plan := #[]
  let mut seen : Std.HashSet PartKey := {}
  for c in cs do
    let ks := c.parts N
    let new := ks.map fun k => want k && !st.t.contains k && !seen.contains k
    if !new.contains true then continue
    -- part `j ≥ 1` reads table `j - 1`, except that the two phases of a blocked plan read them all
    let tks := if c.T > 0 then c.tables else (c.tables.zip new.tail).filterMap fun (k, b) => if b then some k else none
    st := { st with tabs := addTables N base st.tabs tks }
    let some src := srcOf N fwd inplace base st.tabs c | continue
    let ps := splitSrc src ks.length
    if ps.size != ks.length then continue
    for ((k, p), b) in (ks.zip ps.toList).zip new do
      if b && !seen.contains k then
        seen := seen.insert k
        todo := todo.push k
        plans := plans.push (← p.build inplace)
  let ts ← timeRounds plans inp out 4 5e-5
  for i in [0:todo.size] do
    st := { st with t := st.t.insert todo[i]! ts[i]! }
  return st

/-- Predicted time: the sum of the parts. -/
def PartTimes.sum (st : PartTimes) (N : Nat) (c : Cand) : Float :=
  (c.parts N).foldl (fun x k => x + st.t.getD k 1e30) 0

/-- Plans whose predicted time is among the `k` smallest. -/
def PartTimes.lead (st : PartTimes) (N k : Nat) (cs : Array Cand) : Array Cand :=
  (((cs.map fun c => { c with t := st.sum N c }).filter (·.t < 1e29)).qsort byTime).extract 0 k

/-- Operations of a candidate (`stockhamCost .arith + stockhamCost .mem`). The race times
candidates in this order. -/
def opScore (tab : Std.HashMap (Nat × Bool) (Nat × Nat)) (N : Nat) (c : Cand) : Float :=
  let (a, m) := counts tab N c
  (a + m).toFloat

/-- `(R, arithmetic operations, memory operations)` per butterfly of the first pass and of the
later (twiddled) passes: `bflyCost` of the forward kernels, written out because
making the kernels takes longer than the rest of the planning of a small size. -/
def bflyLit : List (Nat × Nat × Nat) × List (Nat × Nat × Nat) :=
  ([
    (2, 4, 8), (3, 12, 12), (4, 16, 16), (5, 36, 20), (6, 36, 24), (7, 66, 28), (8, 52, 32),
    (9, 86, 36), (10, 92, 40), (11, 150, 44), (12, 96, 48), (13, 204, 52), (14, 160, 56),
    (15, 168, 60), (16, 148, 64), (20, 224, 80), (21, 282, 84), (22, 344, 88),
    (24, 252, 96), (25, 419, 100), (27, 424, 108), (28, 376, 112), (30, 396, 120),
    (32, 388, 128), (35, 582, 140), (36, 488, 144), (39, 768, 156), (40, 548, 160),
    (44, 776, 176), (45, 754, 180), (48, 636, 192), (54, 956, 216), (55, 1146, 220),
    (56, 892, 224), (60, 912, 240), (63, 1196, 252), (64, 964, 256)],
   [
    (2, 8, 10), (3, 20, 16), (4, 28, 22), (5, 52, 28), (6, 56, 34), (7, 90, 40),
    (8, 80, 46), (9, 118, 52), (10, 128, 58), (11, 190, 64), (12, 140, 70), (13, 252, 76),
    (15, 224, 88), (16, 208, 94), (20, 300, 118), (25, 515, 148), (32, 512, 190)])

-- the numbers above are the counts of the generated kernels
#guard [(false, bflyLit.1), (true, bflyLit.2)].all fun (tw, l) => l.all fun (R, a, m) =>
  let k := butterflyK true R tw
  bflyCost .arith k R tw == a && bflyCost .mem k R tw == m

/-- `bflyTable` from `bflyLit`. -/
def bflyTab : Std.HashMap (Nat × Bool) (Nat × Nat) :=
  let m := bflyLit.1.foldl (fun m (R, x) => m.insert (R, false) x) {}
  bflyLit.2.foldl (fun m (R, x) => m.insert (R, true) x) m

/-- The search by parts drops candidates of sizes that are not powers of two with more than
`partsCut` times the fewest operations: their passes would be most of the passes to time. (On
the development sizes of `docs/COST_MEASURES.md` the fastest plans had at most 1.07 times the
fewest. Operation counts do not find the best plan, but they do find the bad ones.) -/
def partsCut : Float := 1.2

def pruneParts (N : Nat) (cs : Array Cand) : Array Cand :=
  if isPow2 N then cs else
    let scored := cs.map fun c => (c, opScore bflyTab N c)
    let best := scored.foldl (fun b (c, x) => if c.mode == .csmall then b else min b x) 1e300
    (scored.filter fun (c, x) => c.mode == .csmall || x ≤ partsCut * best).map (·.1)

/-! ### Many divisors

A size with many divisors has many distinct passes. The time of one iteration of a pass
changes slowly with the product `ns` of the radices before it, so for each kind of pass a few
values of `ns` are timed and the others are interpolated. That is enough to choose the
candidates whose passes are then all timed. -/

/-- A pass key as (kind of pass, `ns`, iterations); `none` for other parts. -/
def splitKey (N : Nat) : PartKey → Option (PartKey × Nat × Nat)
  | (2, [R, ns, l]) => some ((2, [R, l]), ns, N / (R * ns) * ((ns + 7) / 8))
  | (4, [R0, R, ns, l]) => some ((4, [padUp R0 / 8, R, l]), ns, N / (R * ns) * (ns / R0 * padUp R0 / 8))
  | (6, [R, ns, l]) => some ((6, [R, l]), ns, N / (R * 8))
  | _ => none

/-- Distinct parts above which passes are interpolated first; values of `ns` timed per kind of
pass; candidates kept for the exact sum. -/
def manyParts : Nat := 300
def samplesPerKind : Nat := 4
def keepCoarse : Nat := 48

/-- Can the plan be cache-blocked? `inplacePlan` needs leaf places of the form that `leafFn`
assumes: the last radix a multiple of 8, or 4 after an even one. (A wrong answer costs time only:
`inplacePlan` checks the places themselves.) -/
def Cand.blockable (c : Cand) : Bool :=
  let R := c.rs.back?.getD 1
  c.mode == .inplace && leafRadices.contains (c.rs[0]?.getD 1) &&
    (R % 8 == 0 || (R == 4 && c.rs.size ≥ 3 && c.rs[c.rs.size - 2]! % 2 == 0))

/-- Blockable plans of a size that is not a power of two whose cache-blocked variants are looked
at besides those of the leaders. -/
def blockLeads : Nat := 6

/-- The candidates with the smallest interpolated sums, and the times measured on the way. -/
def coarse (N : Nat) (fwd inplace : Bool) (base : FloatArray) (inp out : USize)
    (st : PartTimes) (cs : Array Cand) : IO (PartTimes × Array Cand) := do
  let mut keys : Std.HashSet PartKey := {}
  for c in cs do for k in c.parts N do keys := keys.insert k
  if keys.size ≤ manyParts then return (st, cs)
  let mut kinds : Std.HashMap PartKey (Array (Nat × PartKey × Nat)) := {}
  for k in keys.toList do
    if let some (g, ns, it) := splitKey N k then
      kinds := kinds.insert g ((kinds.getD g #[]).push (ns, k, it))
  kinds := kinds.fold (fun m g a => m.insert g (a.qsort fun x y => x.1 < y.1)) {}
  let mut pick : Std.HashSet PartKey := {}
  for (_, a) in kinds.toList do
    for i in [0:samplesPerKind] do
      pick := pick.insert (a[i * (a.size - 1) / (samplesPerKind - 1)]!).2.1
  let st ← timeParts N fwd inplace base inp out st cs fun k => (splitKey N k).isNone || pick.contains k
  let mut est := st
  for (_, a) in kinds.toList do
    let known := a.filterMap fun (ns, k, it) => st.t[k]?.map fun t => (ns.toFloat.log, t / it.toFloat)
    if known.isEmpty then continue
    for (ns, k, it) in a do
      if !st.t.contains k then
        let x := ns.toFloat.log
        let lo := (known.filter (·.1 ≤ x)).back?.getD known[0]!
        let hi := (known.filter (·.1 ≥ x))[0]?.getD known.back!
        let y := if hi.1 ≤ lo.1 then lo.2 else lo.2 + (hi.2 - lo.2) * (x - lo.1) / (hi.1 - lo.1)
        est := { est with t := est.t.insert k (y * it.toFloat) }
  let keep := est.lead N keepCoarse cs
  let more := (est.lead N (2 * blockLeads) (cs.filter (·.blockable))).filter fun c =>
    !(keep.any fun d => d.rs == c.rs && d.mode == c.mode)
  return (st, keep ++ more)

/-- How hard the planner searches. -/
inductive Effort where
  /-- time every candidate fully (5 measurements each) -/
  | exhaustive
  /-- race: candidates are timed in order of their operation counts, and one whose first
  measurement is `raceCut` times slower than the best so far is dropped at once -/
  | race
  /-- time the parts of the candidates, add up, and time whole only the few candidates with
  the smallest sums -/
  | parts
  deriving BEq, Inhabited

def raceCut : Float := 1.3

/-- `LF_PLANNER=exhaustive` selects the exhaustive search and `LF_PLANNER=race` the race; the
default adds up parts. -/
def effortFromEnv : IO Effort := do
  return match ← IO.getEnv "LF_PLANNER" with
    | some "exhaustive" => .exhaustive
    | some "race" => .race
    | _ => .parts

/-- The race only times candidates within `pruneCut` of the fewest operations among
candidates of the same schedule. -/
def pruneCut : Float := 1.5

/-- Candidates the race keeps, in the order it times them. -/
def raceOrder (N : Nat) (fwd : Bool) (cs : Array Cand) : Array Cand := Id.run do
  let tab := bflyTable fwd cs
  let scored := cs.map fun c => (c, opScore tab N c)
  let key (c : Cand) : Nat := match c.mode with
    | .csmall => 0 | .cfused => 1 | .ctwo => 2 | .inplace => 3 | .stockham => 4 | .blocked => 4
  let mut best : Std.HashMap Nat Float := {}
  for (c, x) in scored do
    if x < best.getD (key c) 1e300 then best := best.insert (key c) x
  let kept := scored.filter fun (c, x) => x ≤ pruneCut * best.getD (key c) 1e300
  return (kept.qsort fun a b => a.2 < b.2).map (·.1)

/-- Time candidates in order; under the race, a candidate slower than `raceCut` times the
best so far is dropped after one measurement. -/
def measureAll (N : Nat) (fwd inplace : Bool) (base : FloatArray) (inp out : USize)
    (effort : Effort) (cs : Array Cand) (best0 : Float := 1e30) : IO (Array Cand) := do
  let mut best := best0
  let mut res := #[]
  for c in cs do
    let cutoff := if effort == .race then raceCut * best else 1e30
    let c' ← measure N fwd inplace base inp out cutoff c
    if c'.t < best then best := c'.t
    res := res.push c'
  return res

/-- Candidates timed whole at the end of the search by parts, and radix sequences whose
cache-blocked variants are looked at. -/
def leads : Nat := 8

/-- From this size on, the variants with cache blocking are looked at. (The race looks at them
from `2^15` on; at `2^13` they already save a tenth, by keeping the first passes in the
first-level cache.) -/
def blockFrom : Nat := 2 ^ 12

/-- The search by parts: the leaders, timed whole, fastest first. -/
def searchParts (N : Nat) (fwd inplace : Bool) (base : FloatArray) (inp out : USize) :
    IO (Array Cand) := do
  zeroRaw out (2 * N).toUSize
  let cands := pruneParts N (enumerate N)
  let (st0, cands) ← coarse N fwd inplace base inp out {} cands
  let mut st ← timeParts N fwd inplace base inp out st0 cands
  let mut top := st.lead N leads cands
  logCands N fwd "sum" (st.lead N cands.size cands)
  if N ≥ blockFrom then
    let mut more : Array Cand := #[]
    let extra := if isPow2 N then #[] else
      (st.lead N blockLeads (cands.filter (·.blockable))).filter fun c =>
        !(top.any fun d => d.rs == c.rs && d.mode == c.mode)
    for c in top ++ extra do
      if c.mode != .inplace then continue
      let s := c.rs.size
      more := more.push { c with pf := 2 }
      for T in [(if s ≥ 4 then s - 3 else 1):s] do
        for Q in [0, 128, 512] do
          for pf in [0, 2] do more := more.push { c with T, Q, pf }
    st ← timeParts N fwd inplace base inp out st more
    top := st.lead N leads (top ++ more)
  -- the leaders, whole
  let mut plans : Array Plan := #[]
  let mut res : Array Cand := #[]
  for c in top do
    let some src := srcOf N fwd inplace base st.tabs c | continue
    plans := plans.push (← src.build inplace)
    res := res.push c
  let ts ← timeRounds plans inp out 6 2e-4
  res := (Array.range res.size).map fun i => { res[i]! with t := ts[i]! }
  logCands N fwd "whole" res
  -- the shared tables must stay alive until here
  if st.tabs.fold (fun n _ (a, _) => n + a.size) 0 == 1 then return #[]
  return res.qsort byTime

/-- The measuring planner: time the candidates, search cache blockings of the best
in-place plans for large sizes, then re-time the leaders interleaved and return the
fastest. `inp == out` plans the in-place transform. The arrays (`2N` doubles each) are
overwritten. -/
def planMeasure (N : Nat) (fwd : Bool) (inp out : USize) (effort : Effort) :
    IO (Option (Plan × Cand)) := do
  let inplace := inp == out
  let base := baseTable N fwd
  zeroRaw inp (2 * N).toUSize
  -- 1: every radix sequence and schedule (the race: in order of operation counts)
  let mut cs : Array Cand := #[]
  if effort == .parts then
    cs ← searchParts N fwd inplace base inp out
  else
    let cands := enumerate N
    let cands := if effort == .race then raceOrder N fwd cands else cands
    cs ← measureAll N fwd inplace base inp out effort cands
    logCands N fwd "all" cs
  cs := (cs.filter (·.t < 1e30)).qsort byTime
  -- 2: cache blocking of the best in-place plans of large sizes
  if N ≥ 2 ^ 15 && effort != .parts then
    let lead := cs.extract 0 8
    let mut blocked : Array Cand := #[]
    for c in lead do
      if c.mode != .inplace then continue
      let s := c.rs.size
      for T in [(if s ≥ 4 then s - 3 else 1):s] do
        -- chunks of whole pages (256 columns) stay within a fraction of the cache sets
        for Q in [0, 32, 128, 256, 512] do
          blocked := blocked.push { c with T, Q }
    let bs ← measureAll N fwd inplace base inp out effort blocked (cs[0]?.map (·.t) |>.getD 1e30)
    logCands N fwd "blocked" bs
    cs := (cs ++ bs.filter (·.t < 1e30)).qsort byTime
    -- 2a: the leaders again, prefetching the outputs of the first pass
    let pcs := (cs.filter (·.mode == .inplace)).extract 0 8 |>.map ({ · with pf := 2 })
    let ps ← measureAll N fwd inplace base inp out effort pcs (cs[0]?.map (·.t) |>.getD 1e30)
    logCands N fwd "prefetch" ps
    cs := (cs ++ ps.filter (·.t < 1e30)).qsort byTime
  -- 2b: with a thread pool, the same plans with their loops shared among the threads
  let threads ← Pool.threads
  if threads > 1 && N ≥ 2 ^ 9 then
    let lead := (cs.filter (·.mode == .inplace)).extract 0 6
    let mut pc : Array Cand := #[]
    for c in lead do
      let s := c.rs.size
      for T in [1:s] do
        let nsT := passNs c.rs T
        for Q in [32, 128, 512, nsT / threads, nsT / (4 * threads)] do
          if Q ≥ 8 && Q % 8 == 0 && nsT % Q == 0 && nsT / Q ≥ threads && N / nsT ≥ 8 * threads &&
              !(pc.any fun d => d.rs == c.rs && d.T == T && d.Q == Q) then
            pc := pc.push { c with T, Q, par := true }
    let bs ← measureAll N fwd inplace base inp out effort pc (cs[0]?.map (·.t) |>.getD 1e30)
    logCands N fwd "threads" bs
    cs := (cs ++ bs.filter (·.t < 1e30)).qsort byTime
  -- 3: re-time the leaders, interleaved, to reduce the effect of noise
  let top := cs.extract 0 4
  let mut ps : Array Plan := #[]
  let mut keep : Array Cand := #[]
  for c in top do
    if let some p ← build N fwd inplace base c then
      ps := ps.push p; keep := keep.push c
  if ps.size == 0 then return none
  let mut ts : Array Float := ps.map fun _ => 1e30
  if effort == .parts then
    ts ← timeRounds ps inp out 8 2e-4
  else for _ in [0:3] do
    for i in [0:ps.size] do
      let t ← timePlan ps[i]! inp out 3 5e-4
      if t < ts[i]! then ts := ts.set! i t
  let mut b := 0
  for i in [1:ps.size] do
    if ts[i]! < ts[b]! then b := i
  return some (ps[b]!, { keep[b]! with t := ts[b]! })

/-! ## Entry points for callers outside Lean (the benchmark adapter) -/

/-- Plan a transform of size `N` on the caller's arrays (`inp == out`: in place); their
contents are overwritten. Returns the plan's memory (run it with
`lfa_call(data address, in, out)`), or an empty array when the engine does not cover `N` (a prime factor above 13). -/
@[export lfa_plan_measure]
def planMeasureFFI (N : USize) (fwd : UInt8) (inp out : USize) : IO FloatArray := do
  let n := N.toNat
  if n < 2 then return FloatArray.empty
  match ← planMeasure n (fwd != 0) inp out (← effortFromEnv) with
  | some (p, c) =>
      if (← IO.getEnv "LF_PLAN_SHOW").isSome then
        IO.eprintln s!"lfa plan N={n} {modeTag c.mode} {c.rs.toList} T={c.T} Q={c.Q} pf={c.pf}{if c.par then " threads" else ""} {c.t * 1e9} ns"
      return p.mem
  | none => return FloatArray.empty

/-- Run plans on `n` threads (plans made afterwards use them). -/
@[export lfa_set_threads]
def setThreadsFFI (n : USize) : IO Unit := Pool.start n.toNat

end LeanFFTW.Asm.Planner
