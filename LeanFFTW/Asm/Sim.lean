/-
Copyright (c) 2026 Lean FFTW contributors. Released under MIT license.
-/
import LeanFFTW.Asm.Ports
import Std.Data.HashMap

/-!
# Cycles of a block on a processor with a finite window

`Ports.bound` ignores dependencies and the order of the instructions. This file estimates the
cycles a loop around a block takes when both matter: instructions enter a window in order, a
few per cycle, wait there for their operands and for a port, and leave in order. It is the
usual out-of-order model (as in uiCA or llvm-mca), with the published parameters of the cores
the engine targets. Nothing is fitted to measurements of this library, and nothing is proved:
it is an estimate used to compare instruction orders of blocks that are all checked.
-/

namespace LeanFFTW.Asm.Sim

structure Cpu where
  /-- instructions renamed per cycle -/
  width : Nat := 6
  /-- instructions in flight -/
  rob : Nat := 512
  /-- arithmetic and shuffle micro-operations waiting for a port -/
  sched : Nat := 97
  /-- loads waiting for a port -/
  schedLoad : Nat := 70
  latFp : Nat := 4
  latShuf : Nat := 1
  /-- shuffles across 128-bit lanes -/
  latCross : Nat := 3
  latLoad : Nat := 7
  /-- from a store to a load of the same address -/
  latForward : Nat := 5
  /-- 0: ports, latencies and window; 1: dependencies only (the longest chain) -/
  onlyDeps : Bool := false

/-- Sapphire and Emerald Rapids with 512-bit vectors. -/
def goldenCove : Cpu := {}

/-- Reads and writes of an instruction: registers read, register written, memory read,
memory written, latency of its execution, `true` when that is a shuffle (`none`: no
execution port). -/
structure Eff where
  rd : List Nat := []
  wr : Option Nat := none
  mem : Option Mem := none
  st : Option Mem := none
  /-- latency and shuffle flag -/
  ex : Option (Nat × Bool) := none
  /-- not a vector instruction -/
  skip : Bool := false

def ofSrc : VSrc → List Nat × Option Mem
  | .reg r => ([r.n], none)
  | .mem m | .bcst m => ([], some m)

def eff (c : Cpu) : Instr → Eff
  | .vmov _ d s => let (r, m) := ofSrc s; { rd := r, wr := some d.n, mem := m }
  | .vloadz _ d _ m => { wr := some d.n, mem := some m }
  | .vstore _ m r | .vstorek _ m _ r => { rd := [r.n], st := some m }
  | .vbin op _ d a s =>
      let (r, m) := ofSrc s
      { rd := a.n :: r, wr := some d.n, mem := m,
        ex := some (match op with
          | .unpcklo | .unpckhi => (c.latShuf, true)
          | .xor => (1, false)
          | _ => (c.latFp, false)) }
  | .vfma _ _ _ d a s => let (r, m) := ofSrc s; { rd := d.n :: a.n :: r, wr := some d.n, mem := m, ex := some (c.latFp, false) }
  | .vaddsubpd _ d a s => let (r, m) := ofSrc s; { rd := a.n :: r, wr := some d.n, mem := m, ex := some (c.latFp, false) }
  | .vshufpd _ d a s _ => let (r, m) := ofSrc s; { rd := a.n :: r, wr := some d.n, mem := m, ex := some (c.latShuf, true) }
  | .vshuff64x2 _ d a s _ => let (r, m) := ofSrc s; { rd := a.n :: r, wr := some d.n, mem := m, ex := some (c.latCross, true) }
  | .vpermt2pd _ d a s | .vpermi2pd _ d a s =>
      let (r, m) := ofSrc s; { rd := d.n :: a.n :: r, wr := some d.n, mem := m, ex := some (c.latCross, true) }
  | .vzero d => { wr := some d.n }
  | _ => { skip := true }

/-- A port: which cycles are taken. -/
abbrev Port := Array Bool

/-- The first free cycle of a port from `t` on. -/
partial def Port.free (p : Port) (t : Nat) : Nat := if p.getD t false then p.free (t + 1) else t

def Port.take (p : Port) (t : Nat) : Port :=
  if t < p.size then p.set! t true else (p ++ Array.replicate (t + 64 - p.size) false).set! t true

/-- The `n` latest of a set of times, ascending: a queue of `n` places is full until the
earliest of them. -/
def pushLatest (n : Nat) (q : Array Nat) (t : Nat) : Array Nat := Id.run do
  if q.size == n && t ≤ q[0]! then return q
  let mut q := q.push t
  let mut i := q.size - 1
  while i > 0 && q[i - 1]! > q[i]! do
    q := q.swapIfInBounds i (i - 1)
    i := i - 1
  return if q.size > n then q.extract 1 q.size else q

/-- Micro-operations of a port that still wait at time `t` (`q`: their latest start times). -/
def waiting (q : Array Nat) (t : Nat) : Nat := q.foldl (fun n x => if x > t then n + 1 else n) 0

/-- When each of `iters` repetitions of the block has retired. -/
def run (c : Cpu) (is : Array Instr) (iters : Nat) : Array Nat := Id.run do
  let es := (is.map (eff c)).filter (!·.skip)
  let mut regs : Array Nat := Array.replicate 32 0
  let mut slots : Std.HashMap Mem Nat := {}
  let mut p0 : Port := #[]
  let mut p5 : Port := #[]
  let mut l0 : Port := #[]
  let mut l1 : Port := #[]
  let mut s0 : Port := #[]
  let mut qx : Array Nat := #[]
  let mut q0 : Array Nat := #[]
  let mut q5 : Array Nat := #[]
  let mut ql : Array Nat := #[]
  let mut ret : Array Nat := #[]
  let mut lastRet := 0
  let mut out : Array Nat := #[]
  let mut cyc := 0
  let mut inCyc := 0
  for _ in [0:iters] do
    for e in es do
      -- entry into the window
      let mut t := cyc
      if !c.onlyDeps then
        if ret.size ≥ c.rob then t := max t ret[ret.size - c.rob]!
        if e.ex.isSome && qx.size == c.sched then t := max t qx[0]!
        if e.mem.isSome && ql.size == c.schedLoad then t := max t ql[0]!
        if t > cyc then
          cyc := t; inCyc := 0
        else if inCyc == c.width then
          cyc := cyc + 1; inCyc := 0
        t := cyc
        inCyc := inCyc + 1
      let mut done := t + 1
      let mut ready := t + 1
      for r in e.rd do ready := max ready regs[r]!
      if let some m := e.mem then
        let mut tl := t + 1
        let mut lat := c.latLoad
        if let some w := slots[m]? then
          tl := max tl w; lat := c.latForward
        if !c.onlyDeps then
          let a := l0.free tl
          let b := l1.free tl
          if a ≤ b then l0 := l0.take a else l1 := l1.take b
          tl := min a b
          ql := pushLatest c.schedLoad ql tl
        ready := max ready (tl + lat)
        done := max done (tl + lat)
      match e.ex with
      | some (lat, sh) =>
          let mut tx := ready
          if !c.onlyDeps then
            -- the port is chosen on entry: for arithmetic, the one with less work waiting
            if sh || waiting q5 t < waiting q0 t then
              tx := p5.free ready
              p5 := p5.take tx
              q5 := pushLatest c.sched q5 tx
            else
              tx := p0.free ready
              p0 := p0.take tx
              q0 := pushLatest c.sched q0 tx
            qx := pushLatest c.sched qx tx
          done := max done (tx + lat)
          if let some d := e.wr then regs := regs.set! d (tx + lat)
      | none => if let some d := e.wr then regs := regs.set! d ready
      if let some m := e.st then
        let mut ts := ready
        if !c.onlyDeps then
          ts := s0.free ready
          s0 := s0.take ts
        if m.base == some .rsp then slots := slots.insert m ts
        done := max done ts
      lastRet := max lastRet done
      ret := ret.push lastRet
    out := out.push lastRet
  return out

/-- Cycles of 8 repetitions of the block in a long loop. -/
def cycles8 (is : Array Instr) (c : Cpu := goldenCove) : Nat :=
  let r := run c is 12
  if is.isEmpty then 0 else r[11]! - r[3]!

/-- The longest chain of dependent instructions of the block, in cycles. -/
def chain (is : Array Instr) (c : Cpu := goldenCove) : Nat :=
  (run { c with onlyDeps := true } is 1).getD 0 0

end LeanFFTW.Asm.Sim
