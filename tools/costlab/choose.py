#!/usr/bin/env python3
"""Write LeanFFTW/Asm/Choice.lean from two runs of tools/costlab/variant_run.py.

    choose.py RUN1 RUN2 > LeanFFTW/Asm/Choice.lean

The score of a variant of a kernel in a run is the geometric mean, over the parts of plans that run
the kernel, of its time over the time of the order that the allocator chooses by itself. A kernel
gets the variant with the best score over both runs if it is at least 1 % faster in each."""
import collections, glob, math, sys

TAGS = [(1, 2, 0)] + [(s, f, c) for s in range(2, 10) for f in (1, 2) for c in (0, 4)]


def scores(d):
    logs = collections.defaultdict(list)
    for f in glob.glob(d + "/*.txt"):
        for l in open(f):
            r = l.split()
            t = [float(x) for x in r[3:]]
            logs[r[1]].append([math.log(x / t[0]) for x in t])
    return {k: [sum(c) / len(v) for c in zip(*v)] for k, v in logs.items()}


a, b = scores(sys.argv[1]), scores(sys.argv[2])
out = {}
total = len(set(a) & set(b))
for k in sorted(set(a) & set(b)):
    i = min(range(len(TAGS)), key=lambda i: a[k][i] + b[k][i])
    if max(a[k][i], b[k][i]) < math.log(0.99):
        out.setdefault(TAGS[i], []).append(k)

print('''/-!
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
def timedChoices : List (Nat × Nat × Nat × List String) := [''')
items = sorted(out.items(), key=lambda t: (-len(t[1]), t[0]))
lines = []
for (s, fl, c), names in items:
    body, line = [], "     "
    for n in names:
        w = f' "{n}",'
        if len(line) + len(w) > 98:
            body.append(line); line = "     "
        line += w
    body.append(line)
    lines.append(f"  ({s}, {fl}, {c}, [\n" + "\n".join(body).rstrip(",") + "])")
print(",\n".join(lines) + "]")
print('''
/-- The choice `(sched, foldLimit, constReg)` for a function, if one was timed as clearly better. A
backward function takes the choice of its forward twin: it differs in signs only. -/
def timedChoice (name : String) : Option (Nat × Nat × Nat) :=
  let fwd := if name.endsWith "_b" then (name.dropEnd 1).toString ++ "f"
    else if name.endsWith "_b_p2" then (name.dropEnd 4).toString ++ "f_p2" else name
  timedChoices.findSome? fun (s, f, c, names) => if names.contains fwd then some (s, f, c) else none

end LeanFFTW.Asm''')
print(f"{sum(map(len, out.values()))} of {total} functions", file=sys.stderr)
