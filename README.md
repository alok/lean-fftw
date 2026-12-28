# Lean FFTW

A double-precision FFT library written in Lean 4, with kernel-checked proofs that what it
computes is the discrete Fourier transform. FFTW 3.3.10 is the benchmark competitor and the
source of the test harness; Lean FFTW never links or calls it.

![Lean FFTW, the assembly engine, against FFTW](results/optimization-emr.gif)

## Results

* **Speed, current engine (no C).** On the predeclared benchFFT workload (1-D complex, out of
  place, N = 2…2^18, one core), the assembly engine takes **0.750×** the time of FFTW's best
  planner mode per size, as a geometric mean over the 18 sizes (95% CI [0.734, 0.772],
  Emerald Rapids, 2026-11-10; target ≤ 0.90). Small sizes give the largest margin (0.43 for
  N ≤ 16), and the large ones are ahead too: **0.90 for N ≥ 1024** (the C engine: 0.93 to
  1.11, depending on the run). FFTW is still ahead at N = 128 (1.03), 2^17 (1.17) and 2^18
  (1.08). At 2^17 and 2^18 the planner's best plans match FFTW's, but it does not find them
  reliably. Planning took 8.8 s at 2^18 in that run; the planner that adds up separately timed
  passes needs 0.95 s ([docs/COST_MEASURES.md](docs/COST_MEASURES.md)). There is no wisdom.
  With that planner and instruction orders chosen by timing (2026-12-25, same CPU model, not a
  protocol run, FFTW in patient mode only): 0.768 before and 0.750 [0.739, 0.760] after on the
  same 18 sizes, and 0.870 [0.839, 0.879] on 11 sizes from 1200 to 2^20 that nothing was tuned on.
  Sizes with many factors 5 (ten from 10000 to 200000) are level with FFTW, 1.00, after passes of 20
  and 25 points made them faster; FFTW is ahead by 8 % at 100000 and 26 % at 200000.
  Details: [docs/RESULTS.md](docs/RESULTS.md).
* **Speed, earlier runs (C engine).** On the same workload (1-D complex, out of place, N = 2…2^18,
  one core), Lean FFTW took **0.75–0.83×** the time of FFTW's best planner mode per size,
  as a geometric mean over the 18 sizes. The repo's run gave 0.750 (95% CI [0.744, 0.765],
  Sapphire Rapids, 2026-10-31). An independent rerun on a fresh VM of the same CPU model, with
  FFTW rebuilt and its wisdom regenerated, gave **0.828 (CI [0.815, 0.853])**
  ([docs/REPRODUCTION.md](docs/REPRODUCTION.md)). Both meet the predeclared target of ≤ 0.90.
  **The margin comes from small sizes:** about 0.5× for N ≤ 16 in both runs. From N = 256 up,
  the two libraries are at parity. The repo's run had Lean FFTW ahead for N ≥ 1024 (0.93).
  The rerun did not reproduce that: it had Lean FFTW behind (1.03), slower at every size from
  4096 to 2^18 by 2–9%. A second, libbench2-free harness put the same sizes at 0.94–0.97. **Sizes whose prime
  factors are at most 13** run in the fast engine too, with proved radix-3–15 kernels. On the
  repo's seven secondary sizes (N = 6 … 10368) Lean FFTW is at parity with FFTW: 0.97
  (CI [0.95, 1.04]) in the repo's run, 0.99 in the rerun. Over all 18 benchFFT 13-smooth sizes
  (up to 165375) the rerun gives 1.04 (CI [1.03, 1.09]). Per size this ranges from 0.5× at
  N = 6 to 1.7× at N = 75600. Planning, which is not counted, is far slower than FFTW's: Lean
  FFTW measures every candidate plan and has no wisdom. In the repo's run MKL was slower than
  both (MKL was not part of the rerun). Details: [docs/RESULTS.md](docs/RESULTS.md).
  On a third CPU (Granite Rapids, 2026-11-07, FFTW wisdom regenerated) the current commit
  gives **0.814 (CI [0.794, 0.829])**, again all from small sizes; there FFTW is ahead from
  N = 512 up, by 1.3× at the two largest sizes.
* **Accuracy.** libbench2's multiple-precision check gives an L2 error within 1.08× of
  FFTW's at every primary size and 1.11× at the secondary sizes (rerun: within 1.04×;
  assembly engine: within 1.05×).
* **Tests.** FFTW's own harness (libbench2 `--verify` driven by `tests/check.pl`) passes
  over FFTW's double-precision guru surface: complex, r2c/c2r and all 11 r2r kinds, any
  rank, vector rank and strides, in and out of place, split or interleaved. That covers
  all 50,702 problems of FFTW's exhaustive bigcheck enumeration (`check.pl -a`). See
  [docs/FFTW_INVENTORY.md](docs/FFTW_INVENTORY.md) for everything FFTW has and what is not
  covered (other precisions, threads, MPI, wisdom, the `fftw3.h` C API). The full enumeration
  was rerun on the assembly engine on 2026-11-10: 50,702 of 50,702 problems pass and the 30
  problems the harness expects to be rejected are rejected
  ([results/bigcheck-i12](results/bigcheck-i12)).
* **Proofs.** No `sorry`, no new axioms ([scripts/Axioms.lean](scripts/Axioms.lean)):
  * the spec agrees with Mathlib's `ZMod.dft`;
  * the generated butterfly kernels and the Stockham schedule compute the DFT exactly;
  * the executable binary64 reference is within an explicit bound of the exact DFT,
    through FloatLib's IEEE model. Evaluated for the benchmark plans, the bound is valid but
    loose: 18× above the observed error at N = 4, and up to about 10⁵× at the largest sizes.
    The twiddle (τ) and constant (κ) accuracies it assumes were measured at 0.502 ulp and
    0.945 ulp ([docs/REPRODUCTION.md](docs/REPRODUCTION.md));
  * the in-place schedule the fast engine runs equals the Stockham schedule for every
    arithmetic, and the Lean-compiled backend equals the binary64 reference;
  * the checker accepts all 1,506 generated vector blocks, including all 56 masked
    Stockham tails. Under the instruction model's hypotheses, each active output
    lane has the specified value (`check_sound`), and memory outside active outputs
    and spill slots is unchanged (`check_preserves`);
  * the planner's operation counts are the query costs of a CSLib program that is also
    proved to compute the DFT;
  * every block of emitted code has a lower bound on its running time, proved for every
    schedule of its micro-operations on the ports of the processor model
    (`block_cycles_ge`); measured passes run 5 to 20% above it;
  * optimizations are proved too: the generator's rewrites (FMA contraction,
    tan-factored twiddle rotations) and its algorithms for radices that are not powers
    of two (paired odd-length DFTs, factored mixed radix, the Good–Thomas prime factor
    algorithm) are covered by the kernel theorem, and the generic engine's compiled
    code is a `@[csimp]` replacement proved equal to its specification.

  Details: [docs/THEOREMS.md](docs/THEOREMS.md).
  The cost of the emitted code, proved and measured: [docs/COST_MODEL.md](docs/COST_MODEL.md).

## No C in the library: Lean writes the machine code

Since 2026-11-10 the library contains no C. The fast engine is x86-64 AVX-512 assembly that
Lean writes itself (`LeanFFTW/Asm`): an instruction DSL, a vectorizer and a register
allocator in Lean produce GNU assembler text, and `as` is the only external tool between
Lean and the machine code. Planning, twiddle tables, address tables and the executor's
plan tree are Lean as well. The earlier engine (600 lines of hand-written C around 193,000
lines of C kernels printed by Lean, compiled by gcc) was removed once the assembly engine was
at least as fast at every size measured; it is in the history up to commit `7cc9489`.

Every vector block emitted by the vectorizer, scheduler and register allocator must
carry a specification derived from the proved kernels. The generator checks the
allocated instructions and refuses to emit the assembly if any block fails. This
caught a register-allocator bug that tests missed. A spill slot was released one
instruction early in the size-35 kernel.

The proof covers the block's instructions for arbitrary fixed mask bits. The planner's
two tail masks enable exactly the words of the remaining complex numbers
(`tailMask_spec`). Passing those bits to the right registers, computing addresses and
assembling the code are outside the block proof. See [TRUST.md](docs/TRUST.md).

The code is about 15,200 lines of hand-written Lean (5,400 in the assembly engine, 4,800 of
proofs). The only C left in the repository is
the 626-line adapter that plugs the library into FFTW's benchmark and test program
(`bench/backends`). For comparison, FFTW's generator is OCaml and its runtime is C, at
roughly 1 line of OCaml to 5 of hand-written C.

`LeanFFTW.Native` is a second backend, compiled by Lean's own compiler over unboxed
`FloatArray`, proved to compute `refTransform`; it is 1.6–2.9× slower than SIMD code from
N = 1024 up ([docs/LEAN_DRIVEN.md](docs/LEAN_DRIVEN.md)).

**Speed of the assembly engine.** Protocol run of 2026-11-10 on Emerald Rapids
([docs/RESULTS.md](docs/RESULTS.md), `results/emr-i12`), one core, against FFTW's best of
three planner modes with wisdom:

| | Geometric mean of time / FFTW's time | 95% CI |
|---|---:|---|
| i11: first state without C (commit `79069f3`) | 0.807 | [0.788, 0.827] |
| i12: allocator guided by the proved cost model (commit `07722b7`) | **0.750** | [0.734, 0.772] |
| i12 against i11 | 0.929 | [0.910, 0.957] |

The 7% between the two is the cost model at work ([docs/COST_MODEL.md](docs/COST_MODEL.md)):
the allocator picks, among instruction orders that all pass the proved checker, the one with
the fewest micro-operations. It moved the sizes from 1024 up from parity with FFTW (1.00) to
0.90.

Quick measurements on the same machine, not protocol runs (`results/emr-quick`, FFTW in
patient mode): ten sizes that are not powers of two, 360 to 50000, run at 0.73–1.04× FFTW's
time, geometric mean 0.89. With threads (4 virtual CPUs, FFTW built with `--enable-threads`,
N = 4096 to 2^18): 0.52–0.72× FFTW's time at 2 threads and 0.28–0.77× at 4; the engine itself
gains 2.6–2.9× from 1 to 4 threads at 2^16 and 2^18 and under 1.2× at 16384 and below. No GPU
was available, so nothing was built or measured for one.

The history of the C engine (i0–i9, 2026-10-31):

![C engine optimization history against FFTW and MKL](results/optimization.gif)

## How the pieces fit

```
Lean spec (dftSum = Mathlib ZMod.dft)
   │ proved
Lean codelet generator ── butterflyK kernels ── Stockham schedule (stockhamWith)
   │ proved: exact DFT; binary64 error bound for refTransform
   │ instantiated lane by lane as the specification of every vector block
Lean vectorizer, scheduler, register allocator ── AVX-512 instructions
   │ each block checked by a checker proved sound (check_sound)
   │ printed as assembler text, assembled by `as`
assembly engine (1-D complex, prime factors ≤ 13), plans built and run from Lean
   │ tested bit for bit against refTransform
libbench2 / check.pl (FFTW's harness)
```

Everything outside the fast engine runs in the generic engine, which is pure Lean. Its
algorithm is proved correct in exact arithmetic, and the fast code the compiler runs for
it is proved equal to that algorithm (`@[csimp]`), but its floating-point error is not
analysed. [docs/TRUST.md](docs/TRUST.md) lists every link and how it is established.

## Layout

| Path | Contents |
|---|---|
| `LeanFFTW/Spec` | the DFT specification |
| `LeanFFTW/Gen` | codelet generator (symbolic DFT, simplifier, CSE, operation counts) |
| `LeanFFTW/Asm` | the assembly engine: instruction DSL, vector IR, register allocator, checker and its soundness proof, kernels and schedules, plans, planner |
| `LeanFFTW/Core` | generic engine (mixed radix, r2c/c2r, r2r, guru problems), twiddles |
| `LeanFFTW/Native` | the Lean-compiled backend (generated kernels, executor, unsafe primitives) |
| `LeanFFTW/Proof` | correctness and floating-point proofs |
| `scripts` | build script, the assembly writer (`gen_asm`), tests (`asm_test`), axiom audit |
| `bench/backends` | libbench2 adapters (Lean FFTW, MKL): the only C in the repository |
| `tools` | protocol runner and analysis, accuracy, bigcheck, GIF; `tools/costlab`: which cost measures predict time |
| `results` | raw and analysed benchmark data |
| `docs` | contract, FFTW inventory, protocol, iteration log, results, theorems, trust |

## Building

Requirements: Lean 4.35.0 (`lean-toolchain`), the Mathlib, CSLib and FloatLib revisions in
`lake-manifest.json`, GNU `as`, and an x86-64 CPU with AVX-512 (F, DQ and VL) for the fast
engine. A C compiler is needed only by Lean's own tool chain and for the benchmark adapter.

```sh
lake build                                   # library and proofs
lake env lean scripts/Axioms.lean            # axiom audit
LEAN=<lean-4.35.0 dir> OUT=build FFTW_SRC=<fftw-3.3.10 tree> scripts/build.sh
build/asm_test 12                            # every plan of the powers of two, bit for bit
build/asm_test small                         # direct and two-pass kernels
build/asm_test masks                         # check all 56 tails and reject mask mutations
build/asm_test stk-tails                     # all tail lengths, both directions and placements
build/asm_test stk 120                       # Stockham and blocked schedules, mixed radices
build/asm_test mixed 2 1000 4725 50000       # the planner's choice at every 13-smooth size
build/bench-lean -s ocf1024                  # libbench2 speed run
lake build native_bench && .lake/build/bin/native_bench check 12   # Lean backend, bit-exact
```

`scripts/build.sh` runs `gen_asm`, which generates the engine (about 3 MB of code), checks
every block and writes the assembler file; nothing generated is committed. `FFTW_SRC` is
only needed for libbench2 (`libbench2.a`), FFTW's benchmark harness; leave it unset to build
only the library and its tests. The protocol runner is `tools/bench.py`
([docs/BENCHMARK_PROTOCOL.md](docs/BENCHMARK_PROTOCOL.md)).

## License

MIT ([LICENSE](LICENSE)). FFTW, libbench2 and MKL are not included.
