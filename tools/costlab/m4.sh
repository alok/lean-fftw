#!/bin/sh
# The timing half of docs/COST_MEASURES.md on this machine, made for the M4 Max.
#
#     tools/costlab/m4.sh [OUT_DIR]          default OUT_DIR: results/cost-measures-<machine>-<date>
#
# Needs only the Lean toolchain of `lean-toolchain` (through elan) and python3: nothing is
# downloaded, Mathlib is not used, and no file outside OUT_DIR and a temporary folder is
# written. It takes 5 to 15 minutes; leave the machine idle and on mains power.
#
# What it does: builds the Lean-compiled backend (LeanFFTW/Native), checks it bit for bit against
# the reference, then scores the measures at 2^10 … 2^20 (scripts/PassLab.lean), three times.
# What it cannot do: the assembly engine and its instruction orders are AVX-512, so that half of
# the study has no counterpart on this machine.
set -e
cd "$(dirname "$0")/../.."
name=$(uname -s)-$(uname -m)
out=${1:-results/cost-measures-$name-$(date +%Y%m%d-%H%M)}
mkdir -p "$out"
b=$(mktemp -d)
trap 'rm -rf "$b"' EXIT
command -v lean >/dev/null || { echo "no lean in PATH: install the toolchain in ./lean-toolchain with elan" >&2; exit 1; }
prefix=$(lean --print-prefix)
PATH="$prefix/bin:$PATH"
case $(uname -m) in
    arm64 | aarch64) cpu=native; set -- --copt -mcpu=$cpu ;;
    *) set -- --copt -march=native --copt -mprefer-vector-width=512 ;;
esac
{
    git log -1 --format='commit %H%n%cd' 2>/dev/null || true
    git status --short 2>/dev/null | head -20
    uname -a
    sysctl -n machdep.cpu.brand_string hw.perflevel0.physicalcpu hw.perflevel0.l1dcachesize hw.perflevel0.l2cachesize 2>/dev/null || lscpu 2>/dev/null | head -20
    lean --version
} > "$out/machine.txt"
python3 tools/devbuild.py "$b" "$@" --copt -ffp-contract=off \
    --copt -mllvm --copt -runtime-memory-check-threshold=8192 \
    --copt -mllvm --copt -vectorize-memory-check-threshold=8192 \
    --exe passlab=PassLab --exe native_bench=NativeBench > "$out/build.txt" 2>&1 ||
    { tail -20 "$out/build.txt" >&2; exit 1; }
"$b/native_bench" check 11 | tee "$out/check.txt"
for r in 1 2 3; do
    "$b/passlab" 10 11 12 13 14 15 16 17 18 19 20 > "$out/passlab-$r.txt"
    echo "run $r:"; tail -5 "$out/passlab-$r.txt"
done
echo "written to $out"
