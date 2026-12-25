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
The clock times written in the declared part were estimates and run up to 45 minutes ahead; the
commit dates give the order (declaration 02:59 UTC, kernel split 03:05, frozen M5 03:06, second
kernel study 04:02, deciding run 04:25, each before the measurement it announces).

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

## Held-out sizes: before and after

Median over new processes that plan afresh, 95 % intervals from resampling the rounds
(`tools/costlab/ab.py`). "Before" is commit `9e0c50a`.

| N | time before (µs) | new planner (µs) | new planner + orders (µs) | after / before | 95 % | planning before (ms) | after (ms) |
|---:|---:|---:|---:|---:|---|---:|---:|
| 1200 | 1.49 | 1.50 | 1.44 | 0.966 | [0.960, 0.980] | 652 | 69 |
| 2048 | 2.63 | 2.56 | 2.59 | 0.985 | [0.974, 1.043] | 217 | 38 |
| 2520 | 3.84 | 3.84 | 3.72 | 0.969 | [0.961, 0.997] | 1,000 | 137 |
| 6000 | 10.7 | 10.7 | 10.5 | 0.982 | [0.980, 1.001] | 1,460 | 137 |
| 14400 | 25.8 | 25.5 | 25.2 | 0.977 | [0.967, 0.999] | 10,800 | 331 |
| 16384 | 31.6 | 29.6 | 29.3 | 0.928 | [0.923, 0.936] | 386 | 103 |
| 40320 | 91.5 | 94.1 | 94.9 | 1.037 | [1.009, 1.065] | 40,290 | 1,030 |
| 100000 | 407 | 404 | 404 | 0.992 | [0.969, 1.016] | 9,400 | 881 |
| 131072 | 474 | 487 | 484 | 1.022 | [1.006, 1.046] | 3,900 | 463 |
| 524288 | 2,360 | 2,360 | 2,380 | 1.008 | [0.935, 1.026] | 21,500 | 2,020 |
| 1048576 | 5,320 | 5,010 | 5,120 | 0.962 | [0.904, 1.026] | 48,800 | 4,030 |

| Geometric mean over the 11 held-out sizes | ratio | 95 % |
|---|---:|---|
| new planner / before, transform time | 0.990 | [0.981, 1.003] |
| new planner / before, planning time | **0.092** | [0.091, 0.093] |
| new orders / allocator's orders, transform time (first run) | 0.994 | [0.982, 1.003] |
| **new orders / allocator's orders, transform time (deciding run)** | **0.987** | [0.984, 0.992] |
| both / before, transform time | 0.984 | [0.975, 0.995] |

* **Planner: success** by the declared rule (upper end 1.003 ≤ 1.02; planning 10.9× less time ≥ 3×).
* **Orders: kept** by the declared rule (upper end 0.992 < 1). The gain is small and comes from the
  sizes that are not powers of two: 2 to 4 % up to 14400, 1 % at 40320 and 100000. The powers of two
  from 2^11 up do not change measurably.
* **Worse than before: 40320 (+4 %) and 131072 (+2 %).** Both slipped with the new planner, not with
  the orders. The old planner timed up to 2,800 whole plans for 40 s at 40320; the new one
  adds up passes for 1 s and now and then settles for a plan a few per cent slower. On six other
  sizes with many divisors (30240 to 65520) keeping 200 instead of 48 candidates, timing 24 instead of 8
  whole, or a looser operation cut changed the plans' time by less than 1 % either way
  (`results/cost-measures/ab/search-width.txt`), so this is open.
* **Paying back:** planning costs as much as this many transforms, before and after: 82,000 and
  14,700 at 2048; 440,000 and 10,900 at 40320; 9,200 and 790 at 2^20.

### Against FFTW 3.3.10

AVX-512 build, patient mode with wisdom made on this machine, 8 rounds. FFTW's other modes were
not run, so this is not a protocol run.

| | time / FFTW's time | 95 % |
|---|---:|---|
| held-out sizes (11), after | **0.870** | [0.839, 0.879] |
| powers of two 2 … 2^18 (18), before | 0.768 | [0.756, 0.779] |
| powers of two 2 … 2^18 (18), after | **0.750** | [0.739, 0.760] |
| the same 18 sizes, after / before | 0.977 | [0.963, 0.991] |

FFTW is still ahead at 512 (1.04) and at 100000 (1.14, then 1.08 with the follow-up below). Its
planner has a working cycle counter in this build, so patient mode does time its plans. Its patient planner took 75 s at 100000
and 914 s at 2^20 without wisdom; with wisdom it plans in under 3 ms, and this engine has no
wisdom.

## The same question on the Lean-compiled backend

`scripts/PassLab.lean` asks it again for `LeanFFTW/Native` (no assembly, runs anywhere): every order
of radices 2, 4, 8 and 16 with at most one pass more than needed, 2^10 … 2^20, on this machine.
First of three runs; the other two agree (sum of passes 1.010 and 1.013, one timing 1.009 and
1.008).

| Measure | regret 1 | regret 4 | worst regret 4 | mean rank |
|---|---:|---:|---:|---:|
| arithmetic operations | 1.489 | 1.279 | 1.64 | 0.46 |
| arithmetic + memory operations | 1.640 | 1.392 | 1.80 | 0.33 |
| **sum of separately timed passes** | **1.008** | 1.001 | 1.01 | 0.98 |
| one quick timing of every plan | 1.009 | 1.002 | 1.02 | 0.93 |

Adding up passes is as accurate as timing every plan. It costs more time up to 2^11, where there
are few plans, and 2 to 9 times less from 2^13 on (0.25 s against 2.2 s at 2^17).
`tools/costlab/m4.sh` repeats this on an M4 Max. It has been run on this machine only; its C code
was compiled for the M4, not executed there.

## Checks

* Every block of the engine passes the proved checker: 1442 checked, 56 without a specification
  (address arithmetic and moves), the same as before.
* Bit for bit against `refTransform`, no mismatch: `asm_test 12` (36,896 plans), `small` (596), `stk 60`
  (1,140), `plan 1 18` (with three threads from 2^14 to 2^17), `mixed 2 1300` and seven larger sizes up
  to 100000 (1,144).
* Twiddle table against its definition: 30 sizes up to 2^20, no difference.
* L2 error against libbench2's multiple-precision reference, 24 sizes: at most 1.076 times the error
  before (another plan at 8192; the limit was 1.1), at most 1.05 times FFTW's.
* FFTW's own test set (`tools/bigcheck.py`, libbench2 `--verify`): 50,702 of 50,702 problems pass and the
  30 that must be rejected are rejected, as for i12. The Lean-compiled backend: 1,770 plans bit for
  bit.
* The orders were timed on one processor model. On a second one they gain nothing on average (last
  section).
* The proofs were rebuilt later, on the final version: see the end.

## Answer

No measure computed from the code beats timing, and none came close enough to choose a plan or an
instruction order. The one measure worth optimizing against is a timing in smaller pieces: time each
distinct pass once and add up. It picks plans as well as timing them all, for about a tenth of the
planning time. The pieces must be timed where they run: a pass timed alone on a small array says no
more about its best instruction order than its micro-operation count does.

## Follow-up: larger passes for sizes with many factors 5

Declared before any of it was timed. FFTW was ahead at 100000 (1.14). Plans of sizes that are not
powers of two had no later pass above 16 points, so 100000 = 2^5 · 5^5 needs five or six passes.
Change: twiddled in-place passes of 20 and 25 points, and 32 also for these sizes.
Development sizes 10000, 12500, 20000, 25000, 50000, 62500. Held-out sizes 15000, 40000, 75000, 200000,
500000, 1000000, and 100000 (already looked at, so reported apart). Kept only if the upper end of the
95 % interval of the held-out geometric mean, with against without, is below 1; planning time on
the eleven sizes of the study may grow by at most a fifth.

### Result: kept

| N | before (µs) | with larger passes (µs) | ratio | 95 % |
|---:|---:|---:|---:|---|
| 15000 | 32.1 | 30.0 | 0.935 | [0.931, 0.938] |
| 40000 | 92.7 | 89.3 | 0.964 | [0.947, 0.988] |
| 75000 | 286 | 262 | 0.918 | [0.901, 0.942] |
| 200000 | 993 | 940 | 0.946 | [0.916, 0.996] |
| 500000 | 3,105 | 2,640 | 0.850 | [0.799, 0.889] |
| 1000000 | 6,565 | 5,360 | 0.816 | [0.789, 0.835] |
| **geometric mean, 6 held-out sizes** | | | **0.903** | [0.892, 0.915] |
| 100000 (seen before) | 405 | 386 | 0.951 | [0.911, 0.986] |
| development sizes (6) | | | 0.936 | [0.933, 0.942] |

"Before" is the new planner with the new orders. On the eleven sizes of the study planning time changes
by 1.016 [0.999, 1.029] and transform time by 0.988 [0.975, 1.000], nearly all of it from 100000.
Against FFTW (patient, wisdom, 7 rounds) on ten sizes of this family from 10000 to 200000 the two are
level: 1.001 [0.995, 1.014]. FFTW is ahead at 12500 (1.16), 75000 (1.10), 100000 (1.08, it was 1.14)
and 200000 (1.26).

The operation count did not suggest this change: a 25-point pass has as many operations per point as
two 5-point passes (515 / 25 against 2 · 52 / 5). What it saves is a trip through memory, which only
the timed passes see. The new kernels use the allocator's own orders; no variants were timed.

## Follow-up: arrays that do not start on a cache line

A lead from a separate session on an M4 Max: elements that straddle a page boundary are
expensive there, and a Lean `FloatArray` starts at 8 bytes modulo 16. `costlab align N 30` measures the
cost here: the plan made for arrays on a 64-byte boundary, run on arrays moved by 8 to 48 bytes.

| N | input moved | output moved | both moved | both, planned for those arrays |
|---:|---:|---:|---:|---:|
| 16 | 1.01 to 1.50 | 0.94 to 1.50 | 1.00 | 1.00 |
| 256 | 1.16 | 1.26 | 1.08 | 1.08 |
| 1024 | 1.06 | 1.19 | 1.21 | 1.14 |
| 4096 | 1.05 to 1.06 | 1.19 to 1.23 | 1.18 to 1.19 | 1.19 |
| 16384 | 1.03 | 1.47 | 1.46 | 1.32 |
| 65536 | 1.01 | 1.53 | 1.54 | 1.25 |
| 262144 | 1.05 | 1.45 | 1.51 | 1.33 |

* **An output array off a 64-byte boundary costs 20 to 50 % from 1024 up**, because the in-place
  schedule works in the output and every one of its 64-byte loads and stores then crosses a line. It
  hardly matters how far the array is moved.
* The planner measures on the caller's arrays, so it adapts and wins back up to half of the loss. It
  must be given the arrays that will be used.
* This is a larger effect than all instruction orders together. Nothing was changed for it: the cure
  is an output array that starts on a 64-byte boundary. FFTW's loss was not measured.
* Tried and dropped: letting powers of two use the blocked Stockham schedule, which works in its own
  aligned memory, when the output is not aligned. The planner took it at 512 (1.05) and 1024, where
  the plan then ran 1.6 times slower than the aligned one, and nowhere above.

## Checks on the final version

* 1450 blocks pass the proved checker (eight more than before: the 20- and 25-point passes).
* FFTW's own test set again: 50,702 of 50,702 pass, 30 of 30 rejected
  (`results/cost-measures/bigcheck.jsonl.gz`).
* Bit for bit against `refTransform`, no mismatch: `asm_test 10` (7,424 plans), `small` (596), `stk 60`
  (1,140), `plan 1 13`, `mixed 2 900`, and 10000, 12500, 15000, 20000, 25000, 40000, 50000, 75000, 200000 and
  1000000.
* L2 error on seven sizes from 10000 to 100000: at most 1.013 times the error before, at most 1.05
  times FFTW's.
* **Proofs:** `lake build LeanFFTW` with the pinned Mathlib, CSLib and FloatLib, compiled from source:
  no error, no `sorry`. `scripts/Axioms.lean`: all 46 audited theorems use only `propext`,
  `Classical.choice` and `Quot.sound`; so do the two new ones (`digitRevTable_eq`,
  `leafOffsets_eq_fast`). The fast twiddle table and the choice of plans are tested, not proved, as
  before.

### From the first commit to the last

One more run, 5 rounds, final version against `9e0c50a`, on the 11 held-out sizes of the study and the
six of the follow-up (which were picked for their factors 5, where the larger passes help most):

| Geometric mean over 17 sizes | final / before | 95 % |
|---|---:|---|
| transform time | **0.948** | [0.909, 0.978] |
| planning time | **0.088** | [0.085, 0.092] |

The best sizes are 1000000 (0.79) and 500000 (0.85). Worse than before: 40320, 1.072 [1.025, 1.112].
At 200000 (1.02) and 2048 (1.01) the difference is within the noise. The interval is wider than in
the longer runs above, which are the ones that decided what was kept.

## Follow-up: 40320, and cache blocking for sizes that are not powers of two

Declared before the change was timed. In the reference times of 40320 the eight fastest plans are
cache-blocked ones that end in a radix-16 pass (`8x3x7x15x16`: 78.5 µs, fastest plan without blocking
84.4 µs). Blocking needs regular leaf places, which only plans ending in 8, 16 or 32 have (or in 4 after an
even radix), and the planner tried it only on its eight best unblocked plans, where these seldom
appear. Change: also try it on the best plans that allow it.

Development sizes: 10368, 30240, 36960, 45360, 50400, 55440, 65520, 75600. Held-out sizes, not looked at
before: 8640, 20160, 34560, 48384, 64512, 80640, 110880, 161280. 40320 is reported apart. Kept only if the
upper end of the 95 % interval of the held-out geometric mean (with / without) is below 1 and planning
time grows by at most a quarter.

First run (14 rounds, three processes at a time): 1.001 [0.946, 1.100], undecided. The virtual
machine had been moved to another processor in the meantime (family 6, model 167 as reported, 2.3 GHz,
504 MiB of shared cache), and single sizes had intervals as wide as 0.7 to 1.5.
Declared before the deciding run: 30 rounds, one process at a time, and the lower quartile
of the rounds instead of the median, since a disturbance only ever adds time. Its interval counts.

### Result: kept

| N | before (µs) | with the change (µs) | ratio | 95 % |
|---:|---:|---:|---:|---|
| 8640 | 12.0 | 11.9 | 0.993 | [0.983, 1.012] |
| 20160 | 31.9 | 31.9 | 1.000 | [0.997, 1.003] |
| 34560 | 58.7 | 58.0 | 0.988 | [0.961, 1.007] |
| 48384 | 104.2 | 101.2 | 0.970 | [0.961, 0.980] |
| 64512 | 160.3 | 158.0 | 0.986 | [0.958, 1.015] |
| 80640 | 229 | 216 | 0.945 | [0.927, 0.957] |
| 110880 | 381 | 380 | 0.998 | [0.960, 1.024] |
| 161280 | 605 | 532 | 0.881 | [0.847, 0.969] |
| **geometric mean, 8 held-out sizes** | | | **0.969** | [0.959, 0.982] |
| 40320 (the reason for the change) | 76.8 | 73.3 | 0.955 | [0.946, 0.978] |

Planning time: 1.022 [1.015, 1.032]. 110880 has too few factors 2 to be blocked. (The medians of the
same rounds give 0.965 [0.935, 0.998].)

## On a second processor

Everything before the last follow-up was tuned and timed on the Emerald Rapids machine. The virtual
machine then moved to another processor (above), so the same programs were timed there, with nothing
tuned again (lower quartiles, `ab/second-cpu*.txt`):

| | ratio | 95 % |
|---|---:|---|
| final / commit `9e0c50a`, transform time, 8 sizes from 1200 to 131072 | **0.974** | [0.961, 0.979] |
| final / `9e0c50a`, planning time, the same 8 | **0.140** | [0.138, 0.142] |
| final / `9e0c50a`, planning time, 10 sizes with 40320 and 524288 (medians of 5 rounds) | 0.092 | [0.090, 0.101] |
| timed instruction orders / allocator's orders, transform time, 8 sizes | 0.997 | [0.987, 1.001] |

* The planner's gain carries over: it measures on the machine it runs on.
* **The instruction orders do not carry over as a whole.** They win 1.5 to 4 % up to 6000 and lose about
  4 % at 14400 and 16384. They are fitted to one processor. Choosing them per machine would need
  the variants in the engine and is not done.

## Checks after the last follow-up

FFTW's own test set a third time: 50,702 of 50,702 pass, 30 of 30 rejected. Bit for bit: `mixed 4096 4400`
and 8640, 10368, 20160, 34560, 40320, 48384, 64512, 80640, 161280, no mismatch. The library and proofs build with
`lake build LeanFFTW`, the engine and its programs with `scripts/build.sh`; the audit is as above.
