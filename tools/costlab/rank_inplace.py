#!/usr/bin/env python3
"""Score kernel measures against the time of the variants inside plans.

    rank_inplace.py ALONE RUN1 RUN2

ALONE: output of kernels.py (every kernel timed alone, with the code-only measures); RUN1, RUN2:
output of variant_run.py. The reference is RUN2; `inside plans` picks from RUN1. Regret: time of
the variant a measure picks over the time of the fastest variant."""
import collections, glob, math, sys

TAGS = ["s1"] + [f"s{s}f{f}c{c}" for s in range(2, 10) for f in (1, 2) for c in (0, 4)]


def load(d):
    t = collections.defaultdict(list)
    for f in glob.glob(d + "/*.txt"):
        for l in open(f):
            r = l.split()
            t[r[1]].append([math.log(float(x) / float(r[3])) for x in r[3:]])
    return {k: [math.exp(sum(c) / len(v)) for c in zip(*v)] for k, v in t.items()}


alone = {}
for f in glob.glob(sys.argv[1] + "/*.txt"):
    for l in open(f):
        r = l.split()
        # tag -> time, instrs, fp, shuf, load, store, bound, sim, chain
        alone.setdefault(r[0], {})[r[1]] = [float(r[3])] + [float(x) for x in r[5:]]
a, b = load(sys.argv[2]), load(sys.argv[3])
small = lambda k: k.split("_")[1] in ("csmall", "cfused", "ctwo")
for title, ks in (("whole small transforms", [k for k in b if small(k)]), ("passes of larger transforms", [k for k in b if not small(k)])):
    reg = collections.defaultdict(list)
    for k in ks:
        q = alone[k]
        best = min(b[k])
        pick = lambda key: b[k][TAGS.index(min((t for t in TAGS if t in q), key=lambda t: key(q[t])))] / best
        reg["timed inside plans"].append(b[k][min(range(33), key=lambda i: a[k][i])] / best)
        reg["timed alone"].append(pick(lambda x: x[0]))
        reg["M1/instructions"].append(pick(lambda x: x[1]))
        reg["M3 port bound"].append(pick(lambda x: x[6]))
        reg["M4 micro-operations (allocator)"].append(1 / best)
        reg["M5 simulated cycles"].append(pick(lambda x: x[7] + x[5] / 100))
        reg["M6 chain"].append(pick(lambda x: x[8]))
        reg["average variant"].append(math.exp(sum(map(math.log, b[k])) / 33) / best)
    print(f"{title} ({len(ks)} kernels): geometric mean, worst")
    for m, v in reg.items():
        print(f"  {m:32} {math.exp(sum(map(math.log, v)) / len(v)):.3f}  {max(v):.3f}")
