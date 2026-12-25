/-!
# Instruction orders chosen by timing

The register allocator can take the operations of a block in eight orders, use a load as a memory
operand once or twice, and keep constants in registers or not (`ACfg`). These choices do not change
what a function computes: the checker proves each block of the result against its specification,
whatever the choice. Every forward function of the engine was timed with all 32 choices in the
places where plans of about 320 sizes run it (`scripts/VariantLab.lean`), twice, and `timedChoice`
holds the fastest choice for the functions where it beat the allocator's own criterion by 1 % or
more both times. Choices made by timing the functions alone, on small arrays, made whole transforms
slower (docs/COST_MEASURES.md).

Written by `tools/costlab/choose.py`; do not edit.
-/

namespace LeanFFTW.Asm

/-- `(sched, foldLimit, constReg, functions)`. -/
def timedChoices : List (Nat × Nat × Nat × List String) := [
  (5, 1, 4, [
      "lfa_cfused_12x4_c4_f", "lfa_cfused_12x7_c4_f", "lfa_cfused_12x8_c4_f",
      "lfa_cfused_14x3_c2_f", "lfa_cfused_14x5_c2_f", "lfa_cfused_2x15_c2_f",
      "lfa_cfused_4x12_c4_f", "lfa_cfused_4x15_c4_f", "lfa_cfused_6x5_c2_f", "lfa_csmall_n10_f",
      "lfa_csmall_n11_f", "lfa_csmall_n12_f", "lfa_csmall_n15_f", "lfa_ctwo_10x11_c2_f",
      "lfa_ctwo_10x9_c2_f", "lfa_ctwo_12x10_c4_f", "lfa_ctwo_12x12_c4_f", "lfa_ctwo_12x15_c4_f",
      "lfa_ctwo_12x6_c4_f", "lfa_ctwo_12x7_c4_f", "lfa_ctwo_12x8_c4_f", "lfa_ctwo_14x15_c2_f",
      "lfa_ctwo_28x4_c4_f", "lfa_ctwo_4x32_c4_f", "lfa_ctwo_8x15_c4_f"]),
  (2, 1, 4, [
      "lfa_cfused_2x11_c2_f", "lfa_cfused_2x13_c2_f", "lfa_cfused_2x9_c2_f",
      "lfa_cfused_8x11_c4_f", "lfa_csmall_n20_f", "lfa_csmall_n24_f", "lfa_csmall_n25_f",
      "lfa_csmall_n36_f", "lfa_csmall_n7_f", "lfa_ctwo_14x7_c2_f", "lfa_ctwo_16x15_c4_f",
      "lfa_ctwo_16x32_c4_f", "lfa_ctwo_16x7_c4_f", "lfa_leafg_r8_f", "lfa_stk0_r10_f",
      "lfa_stk0_r5_f", "lfa_stk0_r7_f"]),
  (5, 2, 0, [
      "lfa_bstk0_r22_f", "lfa_cfused_16x8_c4_f", "lfa_cfused_24x4_c4_f", "lfa_cfused_4x6_c4_f",
      "lfa_cfused_8x5_c4_f", "lfa_csmall_n27_f", "lfa_ctwo_24x4_c4_f", "lfa_ctwo_32x4_c4_f",
      "lfa_ctwo_32x8_c4_f", "lfa_ctwo_40x4_c4_f", "lfa_ctwo_8x10_c4_f", "lfa_ctwo_8x32_c4_f",
      "lfa_ctwo_8x9_c4_f", "lfa_ditlast_r8_f", "lfa_stk_r13_f", "lfa_stk_r7_f", "lfa_stk_r9_f"]),
  (5, 2, 4, [
      "lfa_bstk0_r12_f", "lfa_cfused_16x4_c4_f", "lfa_cfused_6x13_c2_f", "lfa_csmall_n14_f",
      "lfa_ctwo_10x15_c2_f", "lfa_ctwo_10x7_c2_f", "lfa_ctwo_12x9_c4_f", "lfa_ctwo_18x7_c2_f",
      "lfa_ctwo_6x13_c2_f", "lfa_ctwo_8x11_c4_f", "lfa_ctwo_8x13_c4_f", "lfa_ctwo_8x16_c4_f",
      "lfa_ditlast_r12_f"]),
  (2, 2, 0, [
      "lfa_cfused_4x9_c4_f", "lfa_ctwo_16x12_c4_f", "lfa_ctwo_16x8_c4_f", "lfa_ctwo_24x7_c4_f",
      "lfa_ctwo_32x16_c4_f", "lfa_ctwo_36x6_c4_f", "lfa_ctwo_6x15_c2_f", "lfa_ditlast_r10_f",
      "lfa_stk_r4_f", "lfa_stk_r8_f"]),
  (3, 1, 4, [
      "lfa_cfused_10x5_c2_f", "lfa_cfused_4x11_c4_f", "lfa_cfused_6x7_c2_f",
      "lfa_ctwo_16x16_c4_f", "lfa_ctwo_16x5_c4_f", "lfa_ctwo_16x6_c4_f", "lfa_ctwo_16x9_c4_f",
      "lfa_stk0_r15_f", "lfa_stk0_r6_f", "lfa_stk0_r8_f"]),
  (4, 1, 4, [
      "lfa_bstk0_r5_f", "lfa_bstk0_r7_f", "lfa_cfused_20x4_c4_f", "lfa_cfused_4x2_c2_f",
      "lfa_cfused_4x4_c4_f", "lfa_cfused_8x16_c4_f", "lfa_csmall_n18_f", "lfa_ctwo_14x5_c2_f",
      "lfa_stk0_r9_f"]),
  (5, 1, 0, [
      "lfa_bstk0_r6_f", "lfa_cfused_12x5_c4_f", "lfa_cfused_18x3_c2_f", "lfa_cfused_6x3_c2_f",
      "lfa_cfused_8x7_c4_f", "lfa_csmall_n54_f", "lfa_leaf_r8_f", "lfa_stk0_r13_f",
      "lfa_stk_r3_f"]),
  (6, 1, 4, [
      "lfa_csmall_n13_f", "lfa_csmall_n30_f", "lfa_csmall_n39_f", "lfa_csmall_n52_f",
      "lfa_csmall_n55_f", "lfa_csmall_n56_f", "lfa_dit_r3_f"]),
  (3, 2, 0, [
      "lfa_bstklast_r7_f", "lfa_ctwo_20x12_c4_f", "lfa_ctwo_48x4_c4_f", "lfa_ditlast_r4_f",
      "lfa_stk_r10_f", "lfa_stk_r11_f"]),
  (4, 2, 4, [
      "lfa_bstklast_r9_f", "lfa_cfused_4x7_c4_f", "lfa_cfused_8x4_c4_f", "lfa_ctwo_18x9_c2_f",
      "lfa_ditlast_r9_f", "lfa_stk_r6_f"]),
  (2, 1, 0, [
      "lfa_bstk0_r8_f", "lfa_cfused_12x6_c4_f", "lfa_cfused_4x13_c4_f", "lfa_ctwo_20x5_c4_f",
      "lfa_ctwo_36x7_c4_f"]),
  (3, 1, 0, [
      "lfa_csmall_n16_f", "lfa_ctwo_16x10_c4_f", "lfa_ctwo_20x10_c4_f", "lfa_ctwo_28x7_c4_f",
      "lfa_stk0_r11_f"]),
  (7, 1, 4, [
      "lfa_csmall_n42_f", "lfa_csmall_n44_f", "lfa_csmall_n49_f", "lfa_stk0_r16_f"]),
  (2, 2, 4, [
      "lfa_ctwo_20x7_c4_f", "lfa_ctwo_6x11_c2_f", "lfa_stk_r5_f"]),
  (4, 1, 0, [
      "lfa_cfused_4x5_c4_f", "lfa_cfused_8x8_c4_f", "lfa_ctwo_20x4_c4_f"]),
  (4, 2, 0, [
      "lfa_cfused_4x10_c4_f", "lfa_cfused_8x10_c4_f", "lfa_csmall_n50_f"]),
  (8, 2, 4, [
      "lfa_cfused_4x8_c4_f", "lfa_csmall_n8_f", "lfa_dit_r12_f"]),
  (7, 1, 0, [
      "lfa_bstk_r13_f", "lfa_cfused_2x4_c2_f"]),
  (8, 1, 0, [
      "lfa_bstk_r9_f", "lfa_dit_r9_f"]),
  (8, 1, 4, [
      "lfa_bstk_r3_f", "lfa_csmall_n60_f"]),
  (9, 1, 4, [
      "lfa_csmall_n21_f", "lfa_stk_r12_f"]),
  (3, 2, 4, [
      "lfa_bstklast_r8_f"]),
  (6, 1, 0, [
      "lfa_ditlast_r32_f"]),
  (6, 2, 0, [
      "lfa_ditlast_r13_f"]),
  (7, 2, 4, [
      "lfa_csmall_n26_f"]),
  (8, 2, 0, [
      "lfa_bstk_r12_f"]),
  (9, 2, 0, [
      "lfa_dit_r13_f"]),
  (9, 2, 4, [
      "lfa_csmall_n33_f"])]

/-- The choice `(sched, foldLimit, constReg)` for a function, if one was timed as clearly better. A
backward function takes the choice of its forward twin: it differs in signs only. -/
def timedChoice (name : String) : Option (Nat × Nat × Nat) :=
  let fwd := if name.endsWith "_b" then (name.dropEnd 1).toString ++ "f"
    else if name.endsWith "_b_p2" then (name.dropEnd 4).toString ++ "f_p2" else name
  timedChoices.findSome? fun (s, f, c, names) => if names.contains fwd then some (s, f, c) else none

end LeanFFTW.Asm
