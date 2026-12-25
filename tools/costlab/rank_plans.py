#!/usr/bin/env python3
"""Scores of cost measures on whole plans (docs/COST_MEASURES.md).
  rank_plans.py DIR dev N ... -- test N ...
DIR holds kernels.txt (costlab kernels), c_N.txt (cands), p_N.txt (passes) and t_N.txt or
h_N.txt (time). The memory coefficients of M8 are fitted on the dev sizes only."""
import sys, re, os, numpy as np
D = sys.argv[1]; a = sys.argv[2:]; i = a.index("--")
dev = [int(x) for x in a[1:i]]; test = [int(x) for x in a[i+2:]]
L1, L2 = 48*1024, 2*1024*1024
GHZ = float(os.environ.get("NSCYC", "0.351"))   # ns per cycle (asm_test calib)
K = {}
for l in open(f"{D}/kernels.txt"):
    f = l.split(); v = [float(x) for x in f[1:]]
    K.setdefault(f[0], []).append(dict(zip("lanes instrs fp shuf load store bound sim chain".split(), v)))
def kern(fn):
    bs = K[fn]
    if fn.startswith(("lfa_cfused", "lfa_ctwo", "lfa_csmall")): return {k: sum(b[k] for b in bs) for k in bs[0]}
    return max(bs, key=lambda b: b["instrs"])
def iters(fn, a):
    if fn.startswith("lfa_dit"): return a[3]*a[4]
    if fn.startswith("lfa_leaf"): return a[1]
    if fn.startswith("lfa_stk0"): return a[3]+(a[4] > 0)
    if fn.startswith("lfa_stk_"): return a[5]*(a[6]+(a[7] > 0))
    if fn.startswith("lfa_bstk0"): return a[2]+a[3]
    if fn.startswith("lfa_bstklast"): return a[4]*a[5]
    if fn.startswith("lfa_bstk"): return a[5]*a[6]
    return 1
def radix(fn):
    m = re.search(r"_r(\d+)_", fn); return int(m.group(1)) if m else 0
OPS = {}
def feats(N, lab, calls):
    mode, rs, T, Q, pf = lab.split(":"); T, Q, pf = int(T), int(Q), int(pf)
    R = [int(x) for x in rs.split("x")]
    x = dict(bound=0, sim=0, uops=0, chain=0, arith=0, mem=0, its=0, l2=0, l3=0, conf=0, npass=len(calls))
    ns = 1; nsT = 1
    for r in R[:T]: nsT *= r
    D_ = N//nsT
    for j, (fn, a, m) in enumerate(calls):
        k = kern(fn); n = iters(fn, a)*m
        for f, g in (("bound", "bound"), ("sim", "sim"), ("chain", "chain"), ("arith", "fp")): x[f] += k[g]*n
        x["sim"] += 0.01*k["store"]*n
        x["uops"] += (k["fp"]+k["shuf"]+k["load"]+k["store"])*n
        x["mem"] += (k["load"]+k["store"])*n; x["its"] += n
        if mode in ("csmall", "cfused", "ctwo"): continue
        r = radix(fn); lines = N/4.
        if mode == "inplace":
            t = j; tw = 16*(r-1)*ns if t else 0
            if t == 0: foot = 32*N; ln = 2*lines
            elif T and t < T: foot = 16*8*nsT; ln = lines
            elif T and t > T: foot = 16*(Q or nsT)*D_; ln = lines
            else: foot = 16*N; ln = lines
            foot += tw
            if t and 16*ns >= 4096 and r > 12: x["conf"] += lines
            if t: ln += tw/64.*(m if tw > L2 else 1)
        else: foot = 32*N; ln = 2*lines
        if foot > L2: x["l3"] += ln
        elif foot > L1: x["l2"] += ln
        ns *= r
    x["pf"] = x["l3"] if pf else 0
    return x
def load(N):
    ref = {}
    for p in (f"{D}/t_{N}.txt", f"{D}/h_{N}.txt"):
        if os.path.exists(p):
            for l in open(p):
                f = l.split(); ref[f[1]] = [float(v) for v in f[2:]]
    F = {}
    for l in open(f"{D}/c_{N}.txt"):
        f = l.split(); calls = []
        for c in f[2:]:
            m = re.match(r"(\w+)\((.*)\)\*(\d+)", c); calls.append((m.group(1), [int(v) for v in m.group(2).split(",") if v], int(m.group(3))))
        F[f[1]] = feats(N, f[1], calls)
    add = {}
    p = f"{D}/p_{N}.txt"
    if os.path.exists(p):
        tm = {}; parts = {}
        for l in open(p):
            f = l.split()
            if f[0] == "P": parts[f[2]] = [int(v) for v in f[3:]]
            else: tm[int(f[1])] = min(float(v) for v in f[3:])
        if tm: add = {k: sum(tm[i] for i in v) for k, v in parts.items()}
    nr = max(len(v) for v in ref.values())
    rows = []
    for lab, ts in ref.items():
        if lab not in F: continue
        rows.append(dict(lab=lab, first=ts[0], full=len(ts) == nr, t=float(np.median(ts[1:] if len(ts) > 2 else ts)), add=add.get(lab, np.nan), **F[lab]))
    return rows
C8 = ["l2", "l3", "conf", "pf", "its"]
def fit(rs, base):
    A = np.array([[r[c] for c in C8] for r in rs]); y = np.array([r["t"]/GHZ - r[base] for r in rs]); w = 1/np.array([r["t"]/GHZ for r in rs])
    # non-negative except the prefetch term
    act = list(range(len(C8)))
    while True:
        c, *_ = np.linalg.lstsq(A[:, act]*w[:, None], y*w, rcond=None)
        bad = [k for k, v in zip(act, c) if v < 0 and C8[k] != "pf"]
        if not bad: break
        act = [k for k in act if k not in bad]
    out = np.zeros(len(C8)); out[act] = c; return out
data = {N: load(N) for N in dev+test}
devrows = [r for N in dev for r in data[N]]
cb, cs = fit(devrows, "bound"), fit(devrows, "sim")
print("M8 coefficients (cycles) on", C8, ": bound", np.round(cb, 3), " sim", np.round(cs, 3))
M = {"M1 arith": lambda r: r["arith"], "M2 arith+mem": lambda r: r["arith"]+r["mem"], "M3 bound": lambda r: r["bound"],
     "M4 uops": lambda r: r["uops"], "M5 sim": lambda r: r["sim"], "M6 chain": lambda r: r["chain"],
     "M7 lines": lambda r: r["l2"]+4*r["l3"], "M8 bound+mem": lambda r: r["bound"]+sum(k*r[c] for k, c in zip(cb, C8)),
     "M8 sim+mem": lambda r: r["sim"]+sum(k*r[c] for k, c in zip(cs, C8)), "M9 passes": lambda r: r["add"], "T1 first look": lambda r: r["first"]}
def rank(v): 
    o = np.argsort(np.argsort(v)); return o
for name, S in (("dev", dev), ("HELD OUT", test)):
    if not S: continue
    print(f"\n{name}: regret top-1 / top-4, Spearman"); print("measure".ljust(15), *[str(N).rjust(17) for N in S], "  geo1  geo4 wor4  medS")
    for m, fn in M.items():
        cells = []; r1 = []; r4 = []; sp = []
        for N in S:
            rs = data[N]; v = np.array([fn(r) for r in rs]); t = np.array([r["t"] for r in rs]); ok = ~np.isnan(v)
            if ok.sum() < 3: cells.append("-".rjust(17)); continue
            best = min(r["t"] for r in rs if r["full"]); v, t = v[ok], t[ok]
            o = np.lexsort((np.random.default_rng(0).random(len(v)), v)); a1, a4 = t[o[0]]/best, t[o[:4]].min()/best
            s = np.corrcoef(rank(v), rank(t))[0, 1]; r1.append(a1); r4.append(a4); sp.append(s)
            cells.append(f"{a1:.2f}/{a4:.2f} {s:5.2f}".rjust(17))
        g = lambda x: np.exp(np.mean(np.log(x))) if x else float("nan")
        print(m.ljust(15), *cells, f"  {g(r1):.3f} {g(r4):.3f} {max(r4 or [0]):.2f}  {np.median(sp) if sp else 0:.2f}")
