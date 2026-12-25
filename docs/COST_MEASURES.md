# Cost measures worth optimizing

Status: declared 2026-12-25 03:05 UTC, before any measurement for this study. Results are
appended below the line, never edited into this part.

## Question

Which cheap quantities predict the real cost of a plan or a kernel well enough to optimize
against, and does any of them beat simply timing the candidates?

A measure is *useful* if it either predicts time on sizes and kernels it was not fitted to,
or is a cost a user pays. Everything here is for this repository's x86-64 AVX-512 engine at
commit `9e0c50a`, one core.

## Measures

| | Measure | Needs |
|---|---|---|
| M1 | arithmetic operations of the schedule (`Weights.arith`) | code |
| M2 | arithmetic + memory operations: what the planner races by today | code |
| M3 | port bound of the emitted blocks × iterations (`Ports.bound`, proved lower bound) | code |
| M4 | micro-operations of the emitted blocks × iterations: what the allocator minimizes today | code |
| M5 | simulated cycles × iterations: ports, latencies and a finite out-of-order window | code |
| M6 | longest dependency chain × iterations | code |
| M7 | cache lines moved between levels (analytic or simulated) | code + cache sizes |
| M8 | M3 or M5 combined with M7, few coefficients fitted on development sizes only | fitted |
| M9 | sum of separately timed passes, each distinct (radix, position) timed once | a few timings |
| T1 | one quick timing of the whole plan (the planner's own first look) | timing every plan |
| U1 | planning time, and transforms needed to pay it back | what the user pays |

## Data

* Development sizes: 2^10, 2^12, 2^13, 2^15, 2^16, 2^18, 1000, 1960, 4725, 10368, 27000, 75600.
* **Held-out sizes: 2^11, 2^14, 2^17, 2^19, 2^20, 1200, 2520, 6000, 14400, 40320, 100000.**
  Nothing is fitted or chosen on them. 2^19, 2^20 and all six non-powers of two are in no
  earlier benchmark of this repository.
* Reference time of a plan: median over interleaved rounds of the minimum of a few timings,
  random order, candidates sharing the same input and output arrays.

## Scores, on held-out sizes

* Rank agreement with the reference time (Spearman), per size, median over sizes.
* Top-K regret: best reference time among the K plans the measure likes best, over the best
  reference time of all plans. Geometric mean and worst size, K = 1 and 4.

**A code-only or fitted measure counts as useful for planning if** median Spearman ≥ 0.8 and
top-4 regret ≤ 1.05 (geometric mean) and ≤ 1.15 (worst). Otherwise it failed.

## Optimization

1. **Planner.** Objective: planning time, subject to plan quality. Success: on held-out sizes,
   the plans chosen are no slower than those of the current planner (upper end of the 95% CI
   of the geometric-mean time ratio ≤ 1.02) and planning time falls by at least 3×.
   Failure: slower plans, or less than 3×.
2. **Kernels.** Objective: the measure that ranks kernel variants best on development
   kernels. Kept only if the held-out transform time falls by more than the timing spread
   (upper end of the 95% CI of the geometric-mean ratio < 1).

Constraints, never traded for speed: every emitted block passes the proved checker, every
plan used is bit-exact against `refTransform` where the reference is feasible, and the L2
error against a high-precision DFT stays within 1.1× of the error before.
Comparison with FFTW 3.3.10 (AVX-512 build) is reported for the same sizes.

### Addendum, 03:35 UTC, before any kernel was timed

Kernel variants: the 8 instruction orders of `schedOrders` × `foldLimit` 1, 2 × constants in
registers or not (32 per kernel), each through the proved checker. Development kernels:
`dit` 8, 16, 12, 7; `ditlast` 16, 9; `leaf` 16. **Held-out kernels:** `dit` 32, 4, 15, 13;
`ditlast` 8, 32, 5; `leaf` 8, 32. Score of a measure on a kernel: time of the variant it likes
best over the time of the fastest variant (regret), and Spearman over the 32 variants.

### Frozen after the development kernels, 03:50 UTC, before the held-out ones

M5 is `Sim.cycles8 / 8 + stores / 100`, ties by instruction count (`LeanFFTW/Asm/Sim.lean`;
port, latency and window parameters are published values, only the weight of the stores was
chosen, and any weight from 0.005 to 0.02 gives the same development picks). M4, the
allocator's criterion today, is the number of micro-operations, ties by instruction count.

### Second kernel study, 04:05 UTC, before any held-out transform was timed with new kernels

Timing the 32 variants of every forward kernel alone, on a small array, and taking the fastest
made transforms of the development sizes 0.8 % *slower* than the allocator's own choice. So the
variants were timed again as parts of real plans (`scripts/VariantLab.lean`), at 320 sizes that
exclude all held-out sizes, and `LeanFFTW/Asm/Choice.lean` takes a variant only if it won by 1 %
in each of two runs. The test is the one declared above: held-out transform time, new kernels
against the allocator's choice, both with the new planner; keep the choices only if the upper
end of the 95 % interval is below 1. Reported next to it: the choices from kernels timed alone.

### Deciding run for the kernels, 04:26 UTC, declared before it started

The first held-out run (5 to 10 rounds, three processes at a time) gave new / allocator's kernels
0.994 [0.982, 1.003] over the 11 sizes: undecided by the rule above. One longer run decides:
20 rounds, only these two builds, the three largest sizes one process at a time. Its interval
is the one that counts, and there is no further run.
