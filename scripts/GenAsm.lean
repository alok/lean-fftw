import LeanFFTW.Asm.Kernels

open LeanFFTW.Asm

/-- Write the assembly of the fast engine: `gen_asm OUT.s [PREFIX=foldLimit,sched[,metric[,foldAlso]] …]`.
Each further argument sets the generator options of the functions whose name starts with
`PREFIX` (later arguments win), and `untimed` ignores the choices found by timing; for
experiments. -/
def main (args : List String) : IO UInt32 := do
  let out := args.getD 0 "lf_kernels.s"
  let opts := GenOpts.rules (args.drop 1)
  match engineAsm opts with
  | .ok (s, checked, unchecked) =>
      if unchecked != 0 then
        IO.eprintln s!"refusing to write assembly with {unchecked} unchecked vector blocks"
        return 1
      IO.FS.writeFile out s
      IO.eprintln s!"vector blocks: {checked} checked against their specification, {unchecked} without one"
      return 0
  | .error e => IO.eprintln e; return 1
