# Raw data of docs/COST_MEASURES.md

Emerald Rapids virtual machine, 4 cores, 2026-12-24/25. Times in ns unless noted.

* `plans/reference-dev.txt.xz`, `reference-held-out.txt.xz`: `costlab time`, all sizes one after the
  other: `label | time per round`. `candidates.txt.xz`: `costlab cands`. `passes.txt.xz`:
  `costlab passes` (lines starting with `P` list the passes of a candidate). Scores:
  `tools/costlab/rank_plans.py`, output in `rank_plans.txt`.
* `kernels-alone.tar.xz` (33 variants), `kernels-drawn-orders.tar.xz` (nine kernels, 96 more):
  `tools/costlab/kernels.py`: function, variant, minimum, lower quartile, median, instructions,
  arithmetic, shuffles, loads, stores, port bound, simulated cycles, longest chain.
* `kernels-in-plans.tar.xz`: two runs of `tools/costlab/variant_run.py`: size, kernel, part, time of
  each variant. Scores: `tools/costlab/rank_inplace.py`, output in `rank_inplace.txt`.
* `ab/`: `tools/costlab/ab.py`: size, build, transform time (s), planning time (s). Builds: `old` =
  commit 9e0c50a; `plan` = new planner, allocator's own orders; `new` = also the orders of
  `Choice.lean`; `iso` = orders from kernels timed alone. `heldall.txt` joins `held1.txt` and
  `heldbig.txt`; `decide.txt` is the deciding run for the kernels.
  `fftw.txt`, `pow2.txt`: against FFTW 3.3.10 (patient, wisdom). `search-width.txt`: the planner
  with wider searches (`K`: 200 candidates kept after interpolation; `L`: 24 timed whole; `KL`: both;
  `C`: both and operation cut 1.5).
* `native/`: output of `tools/costlab/m4.sh` on this machine.
* `accuracy-*.json`: `tools/accuracy.py` (old, new, FFTW). `bigcheck.jsonl.gz`: `tools/bigcheck.py`.
* `ab/larger-passes-*.txt`: the follow-up on passes of 20 and 25 points (`r25`) against the state before
  it (`new`), and against FFTW.
* `ab/final.txt`: the final version (`final`) against `9e0c50a` (`old`).
* `ab/mixed-blocking*.txt`: cache blocking for mixed radices (`final` without, `blk` with).
* `ab/second-cpu*.txt`: the builds `old`, `plan`, `new` and `blk` on a second processor.
