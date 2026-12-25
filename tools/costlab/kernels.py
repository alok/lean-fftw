#!/usr/bin/env python3
"""Generate and time allocator variants of kernels (docs/COST_MEASURES.md).
  kernels.py BUILD OUT CPU KIND:R:NAME ...      e.g. dit:8:lfa_dit_r8_f"""
import os, subprocess, sys
B, OUT, CPU = sys.argv[1:4]
os.makedirs(OUT, exist_ok=True)
for spec in sys.argv[4:]:
    kind, R, fn = spec.split(":")
    d = os.path.join(OUT, fn); os.makedirs(d, exist_ok=True)
    sos = []; feats = {}; seen = {}
    for sched in range(2, 10):
        for fold in (1, 2):
            for cr in (0, 4):
                tag = f"s{sched}f{fold}c{cr}"; s = f"{d}/{tag}.s"
                r = subprocess.run(["taskset", "-c", CPU, f"{B}/costlab", "emit", s, fn, f"{fn}={fold},{sched},1,{fold},{cr}"], capture_output=True, text=True)
                line = [l for l in r.stdout.splitlines() if l.split()[0] == fn]
                if r.returncode or not line: print("fail", fn, tag, r.stderr[:200]); continue
                feats[tag] = line[0].split()[1:]
                txt = open(s).read()
                if txt in seen: feats[tag].append("="+seen[txt]); continue
                seen[txt] = tag
                subprocess.check_call(["gcc", "-shared", "-nostdlib", "-o", f"{d}/{tag}.so", s]); sos.append(f"{d}/{tag}.so")
    r = subprocess.run(["taskset", "-c", CPU, f"{B}/kbench", kind, R, fn, "41"] + sos, capture_output=True, text=True, check=True)
    with open(f"{OUT}/{fn}.txt", "w") as f:
        for l in r.stdout.splitlines():
            _, so, med, mn, q1, q3 = l.split(); tag = os.path.basename(so)[:-3]
            f.write(" ".join([fn, tag, med, mn, q1, q3] + feats[tag][:9]) + "\n")
    print(fn, len(sos), "distinct variants")
