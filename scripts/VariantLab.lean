import LeanFFTW.Asm.Planner

/-!
Time the variants of the kernels where plans use them (docs/COST_MEASURES.md, second kernel study).

* `variantlab gen DIR I M`: write the assembly of variants `I, I + M, …` of all forward kernels.
* `variantlab names`: the forward kernels in the order of the table, for `tools/costlab/variants.py`.
* `variantlab time N ROUNDS TMIN_US`: parts of the candidates for size `N` that run one kernel,
  with every variant: `N kernel part | ns per variant` (minimum over the rounds).

It is linked with an object made by `tools/costlab/variants.py`, which holds all variants and the
function `lfa_variant(v)`, which makes `lfa_table` point to variant `v`.
-/

open LeanFFTW LeanFFTW.Asm LeanFFTW.Asm.Planner

@[extern "lfa_variant"]
opaque setVariant (v : USize) : IO Unit

/-- The allocator's own choice, then the 32 fixed ones. -/
def variantList : List (String × GenOpts) :=
  ("s1", {}) :: (List.range 8).flatMap fun s => [1, 2].flatMap fun f => [0, 4].map fun c =>
    (s!"s{s + 2}f{f}c{c}", { foldLimit := f, sched := s + 2, foldAlso := [], constAlso := [c] })

def isFwd (n : String) : Bool := n.endsWith "_f" || n.endsWith "_f_p2"

partial def kernsOf : PNode → List String
  | .kern f _ => [f]
  | .loop _ _ _ _ _ ch _ => (ch.toList.flatMap kernsOf).eraseDups
  | .copyIn _ _ ch => kernsOf ch

partial def nodeKey : PNode → String
  | .kern fn args => s!"{fn}({",".intercalate (args.toList.map fun | .imm v => toString v | .blob _ => "t")})"
  | .loop c a b d _ ch _ => s!"[{c},{a},{b},{d}:{"+".intercalate (ch.toList.map nodeKey)}]"
  | .copyIn _ _ ch => nodeKey ch

def zeros (n : Nat) : FloatArray := Id.run do
  let mut a := FloatArray.emptyWithCapacity n
  for _ in [0:n] do a := a.push 0.0
  return a

/-- At most this many parts per kernel and size. -/
def perKernel : Nat := 4

def timeMain (N rounds : Nat) (tmin : Float) : IO UInt32 := do
  let base := baseTable N true
  let inp := zeros (2 * N + 1024)
  let out := zeros (2 * N + 2048)
  let ia := (addr inp + 4095) / 4096 * 4096
  let oa := (addr out + 4095) / 4096 * 4096 + 64
  let mut seen : Std.HashSet String := {}
  let mut plans : Array Plan := #[]
  let mut names : Array String := #[]
  let mut count : Std.HashMap String Nat := {}
  for c in pruneParts N (enumerate N) do
    let some src := mkPlan N true c.rs c.mode 0 0 false base false c.pf | continue
    for p in splitSrc src (c.parts N).length do
      let k := nodeKey p.root
      if seen.contains k then continue
      seen := seen.insert k
      let [fn] := kernsOf p.root | continue
      let m := count.getD fn 0
      if m ≥ perKernel then continue
      count := count.insert fn (m + 1)
      plans := plans.push (← p.build false)
      names := names.push s!"{fn} {k}"
  let vs := variantList.length
  let mut ts : Array FloatArray := plans.map fun _ => ⟨Array.replicate vs 1e30⟩
  let mut reps : Array Nat := plans.map fun _ => 1
  for r in [0:rounds] do
    for i in [0:plans.size] do
      let p := plans[i]!
      if r == 0 then
        for _ in [0:14] do
          let n := reps[i]!
          let t0 ← IO.monoNanosNow
          p.run ia oa n.toUSize
          let d := (← IO.monoNanosNow) - t0
          if d.toFloat ≥ 500 * tmin then break
          reps := reps.set! i (2 * n)
      let n := reps[i]!
      for v in [0:vs] do
        let v := (v + r * 7) % vs
        setVariant v.toUSize
        p.run ia oa 1
        let t0 ← IO.monoNanosNow
        p.run ia oa n.toUSize
        let t := ((← IO.monoNanosNow) - t0).toFloat / n.toFloat
        ts := ts.modify i fun a => if t < a[v]! then a.set! v t else a
  setVariant 0
  for i in [0:plans.size] do
    IO.println s!"{N} {names[i]!} {" ".intercalate (ts[i]!.toList.map toString)}"
  if inp.size + out.size == 0 then return 1
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["names"] =>
      for d in registry do IO.println d.name
      IO.println s!"tags {" ".intercalate (variantList.map (·.1))}"
      return 0
  | ["gen", dir, i, m] =>
      for (_, o) in variantList, j in [0:1000] do
        if j % m.toNat! != i.toNat! || j == 0 then continue
        match engineFile (fun _ => o) isFwd with
        | .error e => IO.eprintln e; return 1
        | .ok f => IO.FS.writeFile s!"{dir}/v{j}.s" { f with extra := #[], fns := f.fns.filter (isFwd ·.name) }.print
      return 0
  | ["time", n, r, t] => timeMain n.toNat! r.toNat! t.toNat!.toFloat
  | _ => IO.eprintln "usage: see scripts/VariantLab.lean"; return 2
