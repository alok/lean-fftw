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

---

# Results

Machine: a 4-core virtual machine on an Emerald Rapids processor (family 6, model 207), the
same model as the protocol run of i12. Other tenants slow about two samples in five by 1.4 to 2
times, in bursts of 20 to 100 ms, so everything below uses interleaved rounds. Raw data and the
scripts' outputs: `results/cost-measures/`. Code: base commit `9e0c50a`.

## Which measure finds the fastest plan?

All candidates of the planner, one core. Regret 1 is the time of the plan the measure likes best
over the time of the fastest plan; regret 4 is that of the fastest of its four favorites; rank is
the median Spearman correlation with the measured times.

| Measure | dev regret 1 | dev regret 4 | dev rank | **held-out regret 1** | **held-out regret 4** | worst regret 4 | **rank** | useful? |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| M1 arithmetic operations | 1.223 | 1.159 | 0.78 | 1.326 | 1.270 | 1.89 | 0.68 | no |
| M2 arithmetic + memory operations (race order) | 1.226 | 1.065 | 0.83 | 1.247 | 1.147 | 1.77 | 0.79 | no |
| M3 port bound (proved) | 1.213 | 1.157 | 0.69 | 1.326 | 1.282 | 1.89 | 0.58 | no |
| M4 micro-operations | 1.133 | 1.065 | 0.85 | 1.247 | 1.092 | 1.77 | 0.77 | no |
| M5 simulated cycles | 1.193 | 1.102 | 0.79 | 1.345 | 1.260 | 1.80 | 0.71 | no |
| M6 longest chain | 1.303 | 1.163 | 0.82 | 1.300 | 1.227 | 1.77 | 0.77 | no |
| M7 cache lines moved | 1.270 | 1.182 | 0.67 | 1.309 | 1.209 | 1.74 | 0.51 | no |
| M8 port bound + fitted memory terms | 1.208 | 1.126 | 0.86 | 1.298 | 1.205 | 1.77 | 0.71 | no |
| M8 simulated cycles + fitted memory terms | 1.191 | 1.141 | 0.86 | 1.334 | 1.216 | 1.82 | 0.71 | no |
| **M9 sum of separately timed passes** | 1.020 | 1.002 | 0.90 | **1.056** | **1.014** | 1.13 | **0.91** | **yes** |
| T1 one quick timing of every plan | 1.032 | 1.001 | 0.95 | 1.028 | 1.016 | 1.05 | 1.00 | (is a timing) |

* **No measure computed from the code passed, not even with coefficients fitted to times.** The
  fits looked better on the development sizes and were worse than plain micro-operations on the
  held-out ones.
* M9 is the only one that passed, and it is made of timings. It does not beat timing every plan
  in accuracy (1.056 against 1.028 for the first pick, 1.014 against 1.016 for four). It beats it
  in cost: hundreds of plans share a few dozen to a few hundred distinct passes.
* Operation counts are still good for ruling plans out. The fastest plan always had at most 1.07
  (development) and 1.09 (held-out) times the fewest operations, so the planner now drops
  everything above 1.2 for sizes that are not powers of two.
* At 2^14 a few regrets were below 1 in the raw scores (0.93 to 0.94): the reference time of the
  "fastest" plan came from fewer rounds than its rivals'. They show how large the noise is.

## Which measure finds the fastest instruction order?

Every forward kernel (268) in 32 variants plus the allocator's own choice, timed inside plans at
320 sizes, twice. The regret is measured in the second run.

| Measure | whole small transforms (147) | worst | passes of larger transforms (121) | worst |
|---|---:|---:|---:|---:|
| **timed inside plans (first run)** | **1.005** | 1.17 | **1.001** | 1.01 |
| timed alone, on a small array | 1.008 | 1.24 | 1.016 | 1.17 |
| M1 number of instructions | 1.060 | 1.21 | 1.021 | 1.11 |
| M3 port bound | 1.051 | 1.18 | 1.017 | 1.10 |
| M4 micro-operations (what the allocator minimizes) | 1.051 | 1.18 | 1.017 | 1.10 |
| M5 simulated cycles | 1.032 | 1.27 | 1.026 | 1.30 |
| M6 longest chain | 1.052 | 1.18 | 1.019 | 1.10 |
| average variant | 1.060 | 1.20 | 1.042 | 1.26 |

* **Timing a pass alone is no better than counting its micro-operations** once the pass is part of
  a larger transform. The orders that won alone made whole transforms slower: 1.011 [0.997, 1.017]
  on development sizes and 1.015 [1.004, 1.027] on nine held-out sizes. So "time it" is only right
  if what is timed is the thing in its place.
* The simulator is the best code-only measure for whole small transforms and the worst for passes.
  Its bad picks are very bad, so the allocator does not use it.
* 96 more variants per kernel, in random operand orders, gained less than 1 % over the best of the
  32 on nine kernels. Not used.
* The port bound is most useful as a stopping rule: the best radix 4, 8 and 16 passes run within
  about 5 % of it, so more search over orders cannot gain much there.

## What changed

1. **Planner** (`Effort.parts`, now the default; `LF_PLANNER=race` is the old one): times each
   distinct pass once, adds up, and times whole only the eight best sums and their cache-blocked
   variants. Sizes with more than 300 distinct passes interpolate over the distance first. Tables
   are shared between candidates.
2. **Tables**: the twiddle table is built by angle addition and falls back to the defining series
   where rounding could differ (`cosSin2PiTableFast`): four times faster and tested identical bit
   for bit, *not proved*. The leaf offsets are built from the table of the shorter list
   (`digitRevTable_eq`, proved).
3. **Cache blocking from 2^12** instead of 2^15: saves 7 % at 2^13 and 2^14.
4. **Instruction orders** from `LeanFFTW/Asm/Choice.lean`: 170 of 268 kernels, every block through the
   proved checker as before (1442 blocks checked, the same number as before).

Tried and dropped: 2 MB pages for the plan and the arrays (no measurable effect), random operand
orders, the simulator as the allocator's criterion, orders from kernels timed alone.

@HELD
