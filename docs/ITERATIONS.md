# Optimization iterations

> **Historical up to here.** The iterations and runs below used the C engine (`csrc/`,
> `tools/c/`), which was removed on 2026-11-10 in favour of assembly written by Lean
> (`LeanFFTW/Asm`). Those files are in the history up to commit `7cc9489`; the current state
> is in [TRUST.md](TRUST.md) and the README.

Every iteration is a commit. Each one passes the bit-exact differential test of every
enumerated plan against the Lean reference (`csrc/test_fast.c`) and libbench2 `--verify`.
The kernel correctness theorem (`butterflyK_correct`) is re-checked for every iteration.
"Quick" timings come from `tools/c/prof_fast.c` on an otherwise idle core; the protocol
measurements (docs/BENCHMARK_PROTOCOL.md) are in `results/`.

Times are for the forward complex transform `ocf<N>`, single thread.

## i0: baseline (commit 525cb2e + working tree, binary `bench-lean-i0`)

Stockham passes between two split (re/im) work arrays, generated AVX-512/AVX2 kernels,
measuring planner over radix sequences.

Protocol run `results/i0-baseline`: G(lean-i0 / FFTW best of MEASURE, PATIENT, EXHAUSTIVE)
= **1.252**, 95% CI [1.248, 1.267]. FFTW is the strongest verified competitor
(geometric-mean time 1.214 µs vs MKL 1.657 µs). Lean FFTW was faster than FFTW only at
N = 2, 4, 8.

Notes: the benchmark driver was pinned to CPU 0 partway through (row 500); a few
minutes of rows before that may be perturbed by profiling on the same core
(`results/i0-baseline/NOTES.txt`). The median over 10 interleaved runs limits the effect.

## i1: fused small transforms and the in-place schedule (commit 587ed30)

Hypotheses:

1. For N ≤ 512 the two passes of a plan `[R1, R2]` fit in registers; keeping the
   intermediate array in registers removes a store and reload of the whole array.
2. For N ≥ 1024 the working set (input, two split work arrays, output, twiddles) exceeds
   the 48 KB L1. Profiling individual passes (`tools/c/prof_pass.c`) showed each pass
   runs about 50% faster when only two arrays are live.

Change: fused kernels `lf_fused_R1xR2`; the in-place schedule `LF_INPLACE`: the first
pass reads the input in digit-reversed order and writes the output array in a blocked
layout (VL real parts, VL imaginary parts), then all passes run in place in the output
array; the last pass writes interleaved complex numbers. The butterflies and twiddles are
those of the Stockham schedule, so results are bit-identical to the Lean reference
(1782 plans, N ≤ 16384, out-of-place and in-place).

Quick timings (ns): N=64 75.7 → 50.3; 1024 1805 → 1191; 2048 4665 → 2949;
4096 10600 → 7546; 16384 52330 → 37376.

## i2: FMA contraction (commit f142764)

Hypothesis: the kernels are compute-bound for N ≤ 32768 and executed 5–27% more
operations than FFTW's genfft codelets, mostly standalone multiplications by constants.

Change: `SExpr.contract` rewrites `x*y ± c` and `c ± x*y` into single-rounding fused
operations before CSE. Exact values are unchanged (`ev_contract`), so
`butterflyK_correct` holds for the contracted kernels; binary64 results change (one
rounding fewer per contraction) and the Lean reference changes with them, since it
evaluates the same kernels.

Operation counts (twiddled radix-R butterfly, ours → genfft t1): R=8 80 (= 80),
R=16 216 (204), R=32 552 (496).

Quick timings (ns): N=512 563 → 533; 1024 1191 → 1140; 256 258 → 251.

Also in this commit: optional cache blocking of the in-place schedule
(`lf_set_blocking`), not yet used by the planner.

## i3: interleaved-complex kernels for whole small transforms (commit ea5260f)

Hypothesis: for N ≤ 128 the split re/im layout costs a deinterleave on input and a
re-interleave on output that are as expensive as the butterflies. FFTW's `n1fv` codelets
work directly on interleaved complex vectors.

Change: `LeanFFTW/Gen/Interleave.lean` vectorizes the same CSE'd straight-line kernel over
interleaved complex numbers (a vector holds whole complex values, so lanes mix real and
imaginary parts). Each output vector is built from scalar slots by `vpair`; operations whose
lanes need different add/sub use `fmaddsub`/`fmsubadd`, and anything else falls back to a
shuffle. A whole transform `N = R1·R2` becomes one function with constant twiddles
(`LF_CFUSED`). The arithmetic per scalar slot is the kernel's, so results stay bit-identical to
the Lean reference.

Quick timings (ns, i2 → i3): N=8 9.9 → 5.2; 16 19.1 → 9.2; 32 44.6 → 22.7; 64 49.9 → 48.6.

## i4: measuring planner over schedules and cache blocking (binary `bench-lean-i4`)

Hypotheses:

1. The planner chose among radix sequences but not among schedules; for several sizes the
   best schedule differs from the fixed choice.
2. For N ≥ 2^15 the in-place passes stream the whole array from L3 each time. Running the
   first T passes on groups of level-T blocks that fit in L2, and the later passes in
   chunks of Q columns, cuts L3 traffic.

Change: `lf_plan_measure` times every radix sequence under every applicable schedule (min of
5 runs of ≥ 0.2 ms), then for N ≥ 2^15 tries blocking (T from s−3 to s−1, Q ∈ {0, 32, 128})
on the 8 best in-place plans, and re-times the 4 leaders interleaved over 3 rounds to reduce
noise. Kernel signatures gained a twiddle stride (`tns`, `tq`) so column chunks index the
twiddle table directly. A buffered-chunk variant (copying each chunk to a small contiguous
buffer) and non-temporal stores were tried and removed: both were slower (per-row copy
overhead, then L2 set conflicts between power-of-two strided rows).

Tests: all 3,236 enumerated plans (both directions) for N ≤ 16384 (out-of-place and in-place) and every
blocking option of three radix sequences per size for N = 2^15 … 2^18 (470 plans) match the
Lean reference bit for bit; libbench2 `--verify` passes for N = 1 … 2^18, both directions,
in and out of place. Commands: `test_fast 14`, `test_fast -1 18`.

Quick timings (µs, i2 from the 3-run quick protocol → i4 single runs): N=32768 84.3 → 81.0; 65536 225 → 218; 131072 657 → 538;
262144 1543 → 1350.

## Hardware change after i4

The container was restarted after i4 and now runs on a different host CPU: Intel Xeon
model 85 stepping 7 (Cascade Lake), 2.8 GHz, 32 KB L1d, 1 MB L2 per core, 33 MB L3, AVX-512
(i0–i4 were developed on a Sapphire Rapids host, `results/i0-baseline/meta.json`). All
comparisons below are within one machine; the protocol run re-measures every iteration and
every competitor together. FFTW wisdom was regenerated for this CPU.

Quick run `clx-quick1` (2 interleaved runs, all 18 sizes): geometric-mean time lean-i4
1.503 µs, FFTW best of MEASURE/PATIENT 1.794 µs (ratio 0.84), MKL 2.464 µs. Weakest sizes:
N = 256 (1.30× FFTW), 512 (1.07×), 262144 (0.98×).

## i5: interleaved two-pass kernels and a better vectorizer (commit below)

Hypotheses:

1. N = 128…512 lose because the split-format passes pay a deinterleave/reinterleave and a
   transpose; the whole-transform interleaved kernels of i3 do not fit in registers beyond
   N = 128.
2. On this CPU (shuffles and 512-bit FMAs share port 5) the interleaved kernels' shuffle
   count matters: the 256-point kernel issued 596 `shuffle_pd`, mostly from pairing
   operands of the scalar kernel lane by lane in an unlucky order.
3. Loading every block's inputs before the first butterfly kept 64 vectors live (327 stack
   spills/reloads in the 256-point kernel).

Changes:

* `LF_CTWO` (`emitCFused … (mem := true)`): the i3 kernel with the pass-1 results stored to
  memory after each block's transposes, so N = R1·R2 up to 32·32 runs as two interleaved
  passes with constant twiddles.
* Vectorizer (`Interleave.lean`): operand orders are chosen by a lookahead cost estimate
  (`vcost`, depth 3); a pair may be built in the opposite lane order and exchanged with one
  shuffle; a bottom-up SLP plan (`slpPairs`) pairs each scalar operation with the operation
  on the partner lane before code is generated; `vsplit` reuses lanes already present.
  Shuffles in the 256-point kernel: 596 → 368 (248 after the compiler folds shuffles of
  constants), arithmetic vector operations 1016 → 792.
* Per-block emission order: each block is loaded, transformed and transposed in turn.
  Stack spills in the 256-point kernel: 327 → 32.

Tried and removed: interleaved Stockham passes for N ≥ 512 (`LF_CSTOCK`, every pass a loop
over interleaved twiddled kernels with a duplicated twiddle table). With the per-butterfly
`j mod ns` removed it was still slower than the in-place split schedule (N = 1024: 2088 ns
vs 1778 ns; 4096: 11.5 µs vs 9.9 µs), likely from the three live arrays and power-of-two
strides; a lookahead depth of 4 in `vcost` produced more shuffles than depth 3 and took 12×
longer to generate.

Tests: `test_fast 14 18`: 3,726 plans (all enumerated plans N ≤ 16384 plus 470 blocked
plans N = 2^15…2^18), 0 mismatches against the Lean reference; libbench2 `--verify` max
error < 1e-14 for N = 1…2^18, forward and backward, in and out of place.

Quick timings on Cascade Lake (ns; i4 from `clx-quick1`, i5 from `prof_fast`, so only
indicative): N=32 34.6 → 27.2; 64 63.6 → 52.9; 128 149 → 123; 256 440 → 275;
512 819 → 754.

## i6: direct dispatch of whole-transform kernels; planning on the caller's arrays

The first round of the final protocol run (i0–i5, aborted after round 1 to add this
iteration; kept as `results/clx-protocol-aborted1`) put i5 at G ≈ 0.84 against FFTW's best
mode, with i5 *slower than i4* at N = 2 and 4 (4.85 ns vs 3.65 ns, reproducible).

Hypotheses:

1. At N ≤ 16 the fixed cost of `lf_execute` matters. It saved six registers and set up a
   stack frame on every call, because the multi-pass schedules share its body, before
   calling a kernel that does 4–100 flops. Why the i4 binary is faster at N = 2 was not
   established: its `lf_execute` is instruction for instruction the same, and its kernels
   were compiled on the earlier CPU (recompiling i5's kernels with that CPU's
   false-dependency tuning did not help).
2. At N ≥ 2^15 the planner's choice is unstable: the plan that wins during planning runs
   on freshly allocated arrays and is then rebuilt with new work arrays. The same plan's
   time varies by up to 40% with the physical pages it gets (power-of-two strides,
   L2/L3 set conflicts).

Changes:

* `lf_execute` is now a small function: plans that are one kernel (N ≤ 8 small kernels,
  `LF_CFUSED`) store it in `p->direct` and are reached by a tail call; `LF_CTWO` is a
  tail call too; the multi-pass schedules moved to a separate function. N = 2: 4.83 → 2.43
  ns; 4: 4.96 → 3.33; 8: 7.22 → 5.46; 16: 13.0 → 11.4 (bench, CPU 3, single runs).
* The planner keeps the four leading plans it built, re-times them, and returns the
  winner as timed, with its work arrays, instead of rebuilding it.
  `lf_plan_measure_arrays` times on the caller's arrays, as FFTW's planner does with the
  user's arrays; the libbench2 backend now uses it (libbench2 zeroes the arrays after
  setup, for every implementation).
* Work arrays and twiddle tables of 1 MiB or more are 2 MiB aligned with
  `madvise(MADV_HUGEPAGE)`.

Finding: hypothesis 2 is only partly right. A fixed plan at N = 2^18 still varies from
2.0 to 3.0 ms between processes and within one process (min of 8 timings). That is the
machine itself (other tenants' memory traffic on the shared L3), and it affects FFTW
equally. The planner changes remove one source of mismatch but cannot remove that noise.
The protocol's median of 10 interleaved runs is what handles it.

Tests: `test_fast 14 18`: 3,726 plans, 0 mismatches against the Lean reference;
libbench2 `--verify` passes for `ocf`, `icf`, `ocb`, `icb` at N = 1…2^18 (76 problems), max
L2 error 4.8e-16.

## Hardware change after i6

The container was re-provisioned on Sapphire Rapids again (model 207, 2.1 GHz, L2 2 MiB),
the CPU i0–i4 were developed on. Every binary still runs; i7 was developed and measured
here (protocol amendment 3).

## i7: verified optimizations (commit 4f4e8b2)

Two changes, each with a proof that it changes nothing but speed.

**Tan-factored twiddle rotations (fast engine).** Comparing operation counts with FFTW's
FMA codelets showed that the radix-16 and radix-32 kernels had 8% and 15% more operations
(156 vs 144 and 428 vs 372; radix 2–8 already matched). The difference came from the
twiddle rotations by angles that are not multiples of π/4. Each one cost two
multiplications and two fused operations, and the multiplications could not fuse into
the butterfly additions that consume them. The generator now writes the rotation of
`a + ib` by `θ` as `cos θ · (a − tan θ · b) + i · cos θ · (b + tan θ · a)`, with a new
exact constant `tan θ` (`Cst.tan`, binary64 value from the same integer trigonometry).
That is one fused operation per part, and FMA contraction folds the product by `cos θ`
into the next additions. Counts (additions, multiplications, fused): n16 (116, 8, 32) →
(100, 0, 48); n32 (292, 40, 96) → (212, 0, 176); t16 (116, 38, 62) → (100, 30, 78); t32
(292, 102, 158) → (212, 62, 238). The rotation lemma `evC_rotQ` was reproved, using
`tan θ · cos θ = sin θ` for `0 < θ < π/4`. `butterflyK_correct` and every downstream
theorem are unchanged and still hold for the new kernels.

**`@[csimp]` executor for the generic engine.** Profiling the generic engine
(non-power-of-two sizes and all other problem types) showed most of its time in closure
calls, boxed complex values, allocation and the composed closures that sub-transforms
read their input through. `Core/FastExec.lean` adds `execFloatFast`. It materializes the
input once, reads each sub-transform at an offset and stride, and sums every output in a
tail-recursive loop over unboxed `Float` accumulators, performing the same operations in
the same order as `exec floatOps`. `execFloat_eq_fast : @execFloat = @execFloatFast` is
proved with Lean core only, since the executable library does not depend on Mathlib.
`@[csimp]` then makes the compiler use the fast version wherever `execFloat` is called.

Results (protocol run on Sapphire Rapids, [RESULTS.md](RESULTS.md)):

* G(i7) = 0.809 [0.795, 0.868] against FFTW's best mode. Against i6 in the same run,
  G = 0.990 [0.949, 1.037], so **no detectable change**. The planner picks radix-16/32
  passes mainly at the large, memory-bound sizes, and the radix 2–8 kernels it uses
  elsewhere did not change. Single-plan timings with fixed radices were 5–30% faster at
  some sizes, but that is within this VM's run-to-run noise.
* Generic engine: 2.8× faster than i6 on N = 6…10368 (CI [2.5, 3.2]), still about 300×
  slower than FFTW.

Finding: on this CPU FFTW is faster than every Lean FFTW iteration for N ≥ 1024 (ratio
1.11 for i7), unlike on Cascade Lake (0.94). The success criterion still holds because of
the small sizes. The remaining gap is in the multi-pass schedules at mid and large N, not
in operation counts.

Tests: `test_fast 14 18`: 3,726 plans, 0 mismatches against the Lean reference; libbench2
`--verify` passes for `ocf` at all 18 primary sizes and for `icf`, `ocb`, `icb` at 9 of
them; bigcheck 50,702 of 50,702 pass and 30 of 30 rejected; accuracy within 1.08× of
FFTW's best mode.

## i8: non-power-of-two sizes in the fast engine, with proved kernels (commit 566da8a)

Until i7, every size that is not a power of two ran in the pure-Lean generic engine, about
300× slower than FFTW. i8 runs every 1-D complex size whose prime factors are at most 13
through the C fast engine, with generated kernels for radices 3, 5, 6, 7, 9–13 and 15 and
whole-transform kernels for the 13-smooth sizes up to 64.

**Kernels (proved).** The generic algorithm evaluates a prime-length leaf as the direct
sum, one complex multiplication per term, and combines sub-transforms by full sums. Three
classical algorithms replace that in the generator (`Gen/SymDFT.lean`), each with a proof
that it denotes the DFT (`Proof/Butterfly.lean`), so `butterflyK_correct` and everything
downstream cover the new kernels unchanged:

* odd lengths pair terms `j` and `p − j`: `X_k = A_k ± i·S_k` with real cosine and sine
  coefficients (`oddLeaf_spec`). Every constant is kept in the first quadrant and the
  sign goes into the fused operation;
* mixed radix factors the combination as twiddles followed by short DFTs (`symDFT_spec`);
* coprime factors use the prime factor algorithm, with no twiddles at all
  (`dftSum_pfa`, `pfaDFT_spec`). The generator splits `R` into prime-power blocks and
  uses them only after a decidable check (`PfaOK`: product `R`, positive, pairwise
  coprime), so the proof needs no number theory about the split itself.

Operations per untwiddled kernel (adds + muls + fused, the direct-sum form of i7 → i8): radix 3: 20 → 12,
5: 72 → 36, 7: 156 → 66, 11: 420 → 150, 13: 600 → 204, 6: 56 → 36, 10: 172 → 92,
12: 144 → 96, 15: 332 → 168.

**Schedule (tested).** Mixed-radix plans run as Stockham passes with a vector length
chosen per pass (8 or 4, whichever needs fewer iterations). Where the butterfly count is
not a multiple of the vector length, the remainder runs as one more iteration with
AVX-512VL masked loads and stores. The first pass is vectorized for any radix: outputs are
transposed in registers when the vector length divides `R`, and go through a small buffer
otherwise. Sizes up to 64 use whole-transform kernels on interleaved data, one complex
number per 128-bit vector. The planner enumerates radix orders over
{2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 32} and times them as before.
Power-of-two plans are unchanged.

Results (run of 2026-10-31, [RESULTS.md](RESULTS.md)): the non-power-of-two workload went
from about 300× slower than FFTW to parity, G = 0.971 [0.950, 1.043] against FFTW's best
mode (i9 binary, whose kernels are i8's). Before the masked tails and the prime factor
algorithm, the same sizes were 1.3–1.7× FFTW; N = 1000 went 505 µs (i7) → 2.8 µs (scalar
tails) → 1.9 µs (vector first pass) → 1.6 µs (masked tails), and N = 15 went 22 → 13 ns with
the prime factor algorithm. The primary workload is unchanged in algorithm, but i8 measured
G = 0.777 against i7's 0.736 in the same run: see i9.

Tests: `test_fast 14 18`: 3,726 plans, 0 mismatches; `test_fast mixed 300 1000 3000 4725
7203 10368`: 6,496 plans, 0 mismatches; accuracy within 1.08× of FFTW at the primary sizes
and 1.11× at the secondary sizes. Axiom audit: 32 theorems, standard axioms only.

## i9: 64-byte code alignment (commit 195f21c)

In the i8 run, i8 took 2.47 ns at N = 2 against i7's 1.74 ns, and 2.80 vs 2.12 ns at N = 4,
in every one of the 10 process runs. The kernel and `lf_execute` are byte-identical between
the two builds; only their addresses differ (the generated file now has many more
functions). Compiling the fast engine with `-falign-functions=64` and the benchmark backend
with `-falign-functions=64 -falign-loops=64` brings N = 2 and 4 back to 1.77 and 2.12 ns
and is neutral at the other sizes checked (8 to 1024 and the secondary sizes).

Results: G(i9) = 0.750 [0.744, 0.765]; i9 / i8 = 0.965 [0.953, 0.979]. i9 is still 2%
slower than i7 (1.020 [1.003, 1.032]), mostly at N = 8 (3.64 vs 3.38 ns), another
sub-nanosecond placement effect that alignment did not remove. Bigcheck on i9: 50,702 of
50,702 pass and 30 of 30 rejected.

Finding: on this run, Lean FFTW is faster than FFTW for N ≥ 1024 (0.93 for i9, 0.91 for
i7), where the i7 run of 2026-10-17 had measured 1.11 for the same i7 binary. The large-N
schedule tuning planned for this round was therefore not needed on this evidence; the
remaining clear power-of-two loss is N = 512 (1.11).

## i10: Lean drives the planner and the in-place schedule (commits 0ccef5f–27a03db)

No kernel changes. Moved into Lean, with proofs, and measured ([LEAN_DRIVEN.md](LEAN_DRIVEN.md)):

* **Cost counts as a CSLib program.** `stockhamQ` is proved to evaluate to the Stockham
  schedule and to cost exactly `stockhamCost`, the counts the planner uses.
* **Planner in Lean.** Search ordered by proved operations per lane, candidates over 1.5× the
  best count of their schedule pruned, slow first measurements dropped. Experiment first:
  ranking by fitted cost models alone loses up to 2.3× (held-out regret,
  `results/lean-driven/costmodel-holdout.txt`), so the counts only order and prune; measurement
  still chooses. Planning at 2^18: 24.5 s → 8.7 s, same plan speed.
* **In-place schedule proved** equal to the Stockham schedule; the C executor's leaf offsets
  now come from the Lean function the proof is about.
* **Lean-compiled backend** (`LeanFFTW/Native`, not used by the benchmark binary): proved equal
  to `refTransform`, 2,236 plans bit-exact, 1.6–2.9× the C engine's time from N = 1024 up. The
  tuning steps and the two schedules that lost are in LEAN_DRIVEN.md and draft PR #1.

Results (Granite Rapids run, [RESULTS.md](RESULTS.md)): G(i10) = 0.814 [0.794, 0.829];
i10 / i9 = 0.990 [0.963, 1.008].

Tests: `test_fast 14 18` (unlimited stack): 3,726 plans, 0 mismatches; `test_fast mixed 300
1000 3000 4725 7203 10368`: 6,496 plans, 0 mismatches; libbench2 `--verify` at all primary
sizes; bigcheck 50,702 of 50,702 pass and 30 of 30 rejected; accuracy within 1.05× of FFTW.
Axiom audit: 40 theorems, standard axioms only.

## i11: no C; assembly written, checked and planned by Lean (commits 9619233–79069f3)

The engine was rewritten as x86-64 AVX-512 assembly that Lean produces (`LeanFFTW/Asm`), and
the C engine (600 hand-written lines around 193,000 generated ones, compiled by gcc) was
removed once the assembly engine was at least as fast at every size measured.

* **Instruction DSL, vector IR, register allocator** in Lean; output is GNU assembler text
  and `as` is the only external tool.
* **Translation validation with a proved checker.** Every block is checked against a
  specification instantiated from the proved kernels; `check_sound` says an accepted block
  computes its specification on every machine state. 1,398 of 1,454 blocks are checked
  (1,442 of 1,498 at i12; the 56 masked blocks have no specification yet). The checker caught an allocator bug (a spill
  slot released one instruction early) that no test had hit.
* **Schedules:** direct kernels for N ≤ 63, fused and two-pass kernels up to 256, the
  in-place schedule for powers of two, Stockham and blocked Stockham passes for mixed
  radices, prefetch of the first pass's outputs and page-sized column chunks for large
  sizes, a thread pool.
* Plans, twiddle tables, address tables and the planner are Lean. The only C left in the
  repository is the libbench2 adapter.

## i12: allocator guided by a proved cost model; in-place for all sizes (commits 448cc39, 07722b7)

* **Cost model** ([COST_MODEL.md](COST_MODEL.md)): a block is a CSLib `FreeM` program with
  three handlers (machine, checker, micro-operation weight). `block_cycles_ge` proves a lower
  bound on the cycles of every schedule of the block's micro-operations on the ports of the
  processor model. Measured passes run 1.05 to 1.18 times above the bound.
* **Allocator search by micro-operations:** eight instruction orders (four, each with and
  without the eager order that computes both halves of a butterfly together) and two fold
  limits, the fewest micro-operations wins, every candidate through the proved checker.
  Spill stores per body: radix-16 middle pass 57 → 1, radix-32 last pass 211 → 71.
* **In-place schedule for sizes that are not powers of two** (`leafGFn`, dit kernels for
  radices 3 to 15): ten sizes from 360 to 50000 went from 1.07 to 0.89 of FFTW's time on
  geometric mean.
* Tried and not used: constants kept in free registers (no change in time), a total
  throughput term fitted to the measurements (failed its one prediction), narrow lane stores
  in the first pass (faster only while the output fits the first-level cache).

Results (Emerald Rapids run, [RESULTS.md](RESULTS.md)): G(i11) = 0.807 [0.788, 0.827];
**G(i12) = 0.750 [0.734, 0.772]**; i12 / i11 = 0.929 [0.910, 0.957]; N ≥ 1024: 1.00 → 0.90.
Still behind FFTW at N = 128 (1.03), 2^17 (1.17) and 2^18 (1.08).

Tests: `asm_test` bit for bit against `refTransform` (small 596 plans, `stk` 6,956 runs,
`mixed` 1,380 plans at 345 sizes, 17,024 plans of the powers of two up to 2^11), no mismatch; libbench2 `--verify` at all
primary sizes; bigcheck 50,702 of 50,702 pass and 30 of 30 rejected; accuracy within 1.05× of
FFTW. Axiom audit: standard axioms only, no `sorry`.

## i13: planning by adding up timed passes; instruction orders timed inside plans

Declared, measured and scored in [COST_MEASURES.md](COST_MEASURES.md).

* **Planner:** each distinct pass of the candidates is timed once and plans are ranked by the sum.
  On 11 held-out sizes planning takes 0.092 [0.091, 0.093] of the time it took, and the plans take
  0.990 [0.981, 1.003] of the time.
* **Instruction orders:** 170 of 268 forward kernels use an order that won twice when timed inside
  plans. Held-out transforms take 0.987 [0.984, 0.992] of the time with the allocator's own orders.
* **Tables:** twiddles by angle addition (tested equal bit for bit, not proved), leaf offsets from
  the table of the shorter list (proved).
* Cache blocking is searched from 2^12 on instead of 2^15.
* Tried and not used: a simulator of the out-of-order core as the allocator's criterion, orders from
  kernels timed alone (transforms 1.5 % slower), 2 MB pages, random operand orders.
* **Follow-up, passes of 20 and 25 points** and 32 for sizes that are not powers of two: six held-out
  sizes from 15000 to 1000000 take 0.903 [0.892, 0.915] of the time.
* **Follow-up, cache blocking for sizes that are not powers of two:** the planner now also tries it on the
  best plans that allow it. Eight held-out sizes take 0.969 [0.959, 0.982] of the time, 40320 0.955.
* On a second processor the planner's gain holds; the timed instruction orders gain nothing on average.
