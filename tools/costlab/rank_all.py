#!/usr/bin/env python3
"""Scores of the code-only measures over all kernels timed by kernels.py: rank_all.py DIR
Regret: time (lower quartile) of the variant a measure likes best (mean over ties) over the fastest."""
import glob, sys, numpy as np, pandas as pd
cols = "fn tag mn q1 med instrs fp shuf load store bound sim chain".split()
dev = {"lfa_dit_r8_f","lfa_dit_r16_f","lfa_dit_r12_f","lfa_dit_r7_f","lfa_ditlast_r16_f","lfa_ditlast_r9_f","lfa_leaf_r16_f"}
rows = []
for f in sorted(glob.glob(sys.argv[1] + "/*.txt")):
    d = pd.read_csv(f, sep=" ", names=cols); d = d[d.tag != "s1"].drop_duplicates(cols[2:])
    if len(d) < 4 or d.fn.iloc[0] in dev: continue
    u = d.fp + d.shuf + d.load + d.store; b = d.q1.min()
    M = {"instructions": d.instrs, "M4 uops": u*1e4 + d.instrs, "M3 bound": d.bound, "M6 chain": d.chain, "stores (spills)": d.store,
         "M5 sim": (d.sim + d.store*0.01)*1e4 + d.instrs*1e-3, "random variant": u*0}
    r = {"fn": d.fn.iloc[0], "spread": d.q1.max()/b, "gap": b}
    for m, v in M.items():
        r[m] = d.q1[v == v.min()].mean()/b; r["rho " + m] = v.rank().corr(d.q1.rank()) if v.nunique() > 1 else np.nan
    rows.append(r)
R = pd.DataFrame(rows); print(len(R), "kernels; slowest/fastest variant: geomean %.3f" % np.exp(np.log(R.spread).mean()))
for m in ["instructions","M4 uops","M3 bound","M6 chain","stores (spills)","M5 sim","random variant"]:
    print(m.ljust(17), "regret geomean %.3f  p90 %.3f  worst %.3f   median Spearman %5.2f" % (np.exp(np.log(R[m]).mean()), R[m].quantile(.9), R[m].max(), R["rho "+m].median()))
best = np.minimum(R["M4 uops"], R["M5 sim"]); print("better of M4 and M5".ljust(17), "%.3f" % np.exp(np.log(best).mean()))
