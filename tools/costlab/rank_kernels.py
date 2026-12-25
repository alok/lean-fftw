#!/usr/bin/env python3
"""Scores of the code-only measures on kernel variants: regret and Spearman per kernel."""
import sys, numpy as np, pandas as pd
cols="fn tag med mn q1 q3 lanes instrs fp shuf load store bound sim chain".split()
def meas(d):
    u=d.fp+d.shuf+d.load+d.store
    return {"instrs":d.instrs,"uops(M4)":u*1e4+d.instrs,"bound(M3)":d.bound,"bound,uops":d.bound*1e6+u,
            "chain(M6)":d.chain,"spills":d.store,"sim":d.sim,"sim+st(M5)":((d.sim+d.store*0.01)*1e4).round()+d.instrs*1e-3}
tot={}
print("kernel".ljust(20),"spread best/worst cyc".ljust(24),*[m.rjust(13) for m in meas(pd.DataFrame({c:[0.0] for c in cols}))])
for f in sys.argv[1:]:
    d=pd.read_csv(f,sep=" ",names=cols)
    best=d.med.min(); out=[]
    for m,v in meas(d).items():
        tie=d.med[v==v.min()]           # mean over ties: a measure that cannot tell gets no credit
        reg=tie.mean()/best; rho=v.rank().corr(d.med.rank()) if v.nunique()>1 else float("nan")
        tot.setdefault(m,[]).append((reg,rho)); out.append(f"{reg:5.3f}/{rho:5.2f}".rjust(13))
    iqr=((d.q3-d.q1)/d.med).median()
    print(d.fn[0].ljust(20),f"{best:.1f}/{d.med.max():.1f} iqr{100*iqr:.0f}%".ljust(24),*out)
print("geomean regret".ljust(45),*[f"{np.exp(np.mean(np.log([r for r,_ in v]))):.3f}".rjust(13) for v in tot.values()])
print("worst regret".ljust(45),*[f"{max(r for r,_ in v):.3f}".rjust(13) for v in tot.values()])
print("median Spearman".ljust(45),*[f"{np.nanmedian([r for _,r in v]):.2f}".rjust(13) for v in tot.values()])
