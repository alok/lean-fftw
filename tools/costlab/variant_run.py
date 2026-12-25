#!/usr/bin/env python3
"""Run `variantlab time` (scripts/VariantLab.lean) over many sizes.

    variant_run.py VARIANTLAB OUT CPUS      e.g. variant_run.py ./variantlab run1 1,2,3

The sizes: every size up to 1100 with prime factors at most 13, 56 larger ones drawn with a fixed
seed, and the development sizes of docs/COST_MEASURES.md; never a held-out size of that study."""
import math, os, queue, random, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

HELD = {2**11, 2**14, 2**17, 2**19, 2**20, 1200, 2520, 6000, 14400, 40320, 100000}
random.seed(5)
smooth = []
for n in range(2, 130000):
    m = n
    for p in (2, 3, 5, 7, 11, 13):
        while m % p == 0:
            m //= p
    if m == 1:
        smooth.append(n)
big = [n for n in smooth if n > 1100 and n not in HELD and n & (n - 1)]
sizes = {n for n in smooth if n <= 1100} | {2**k for k in (12, 13, 15, 16, 18)} | {1960, 4725, 10368, 27000, 75600}
for i in range(56):
    x = 1100 * (120000 / 1100) ** ((i + 0.5) / 56)
    sizes.add(random.choice([n for n in big if abs(math.log(n / x)) < 0.045]))
lab, out, cpus = sys.argv[1], sys.argv[2], sys.argv[3].split(",")
os.makedirs(out, exist_ok=True)
q = queue.Queue()
for n in sorted(sizes, reverse=True):
    q.put(n)


def work(cpu):
    pin = ["taskset", "-c", cpu] if cpu != "-" else []
    while True:
        try:
            n = q.get_nowait()
        except queue.Empty:
            return
        rounds, tmin = ("16", "40") if n < 20000 else ("8", "100")
        s = subprocess.run(pin + [lab, "time", str(n), rounds, tmin], capture_output=True, text=True, check=True).stdout
        open(f"{out}/{n}.txt", "w").write(s)


with ThreadPoolExecutor(len(cpus)) as ex:
    list(ex.map(work, cpus))
