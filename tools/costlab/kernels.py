#!/usr/bin/env python3
"""Generate and time the allocator's variants of kernels (docs/COST_MEASURES.md).
  kernels.py BUILD IMAGES OUT CPU ROUNDS FN ...
BUILD holds costlab and kbench; IMAGES the records written by `costlab images`. Writes
OUT/FN.txt: `fn tag min lowerquartile median` and the measures of the variant. DRAWN=n in the environment adds n variants with drawn orders."""
import os, subprocess, sys, tempfile, shutil
B, IMG, OUT, CPU, ROUNDS = sys.argv[1:6]
os.makedirs(OUT, exist_ok=True)
for fn in sys.argv[6:]:
    if os.path.exists(f"{OUT}/{fn}.txt"): continue
    d = tempfile.mkdtemp(prefix="kv")
    r = subprocess.run(["taskset", "-c", CPU, f"{B}/costlab", "variants", d, fn, os.environ.get("DRAWN", "0")], capture_output=True, text=True, check=True)
    feats = {}; same = []
    for l in r.stdout.splitlines():
        f = l.split()
        if f[1] == "=": same.append((f[0], f[2]))
        else: feats[f[0]] = f[1:]
    for t in feats: subprocess.check_call(["gcc", "-shared", "-nostdlib", "-o", f"{d}/{t}.so", f"{d}/{t}.s"])
    r = subprocess.run(["taskset", "-c", CPU, f"{B}/kbench", f"{IMG}/{fn}.img", ROUNDS] + [f"{d}/{t}.so" for t in feats],
                       capture_output=True, text=True, check=True)
    tm = {os.path.basename(l.split()[1])[:-3]: l.split()[2:] for l in r.stdout.splitlines()}
    with open(f"{OUT}/{fn}.txt.tmp", "w") as f:
        for t in feats: f.write(" ".join([fn, t] + tm[t] + feats[t]) + "\n")
        for t, u in same: f.write(" ".join([fn, t] + tm[u] + feats[u]) + "\n")
    os.rename(f"{OUT}/{fn}.txt.tmp", f"{OUT}/{fn}.txt"); shutil.rmtree(d)
