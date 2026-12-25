#!/usr/bin/env python3
"""Compare builds of the benchmark program on transform and planning time.

    ab.py run OUT ROUNDS CPUS SIZES NAME=CMD [NAME=CMD ...]     SIZES: 2048,16384 or held | dev | pow2
    ab.py report OUT REF [NAME ...]

`CMD` is a libbench2 program with its options (as built by scripts/build.sh). In each round every
build runs once on every size, in a random order, each time in a new process that plans afresh. The
report gives, for each size, the median time and planning time and the ratio to REF, and the
geometric mean of the ratios with a 95 % interval from resampling the rounds of every size."""
import os, random, re, shlex, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

SETS = {"held": [2 ** 11, 2 ** 14, 2 ** 17, 2 ** 19, 2 ** 20, 1200, 2520, 6000, 14400, 40320, 100000],
        "dev": [2 ** 10, 2 ** 12, 2 ** 13, 2 ** 15, 2 ** 16, 2 ** 18, 1000, 1960, 4725, 10368, 27000, 75600],
        "pow2": [2 ** k for k in range(1, 19)]}
UNITS = {"ns": 1e-9, "us": 1e-6, "ms": 1e-3, "s": 1.0}
PAT = re.compile(r"setup:\s*([0-9.e+-]+)\s*(ns|us|ms|s),\s*time:\s*([0-9.e+-]+)\s*(ns|us|ms|s)")


def once(cmd, cpu, n):
    pin = ["taskset", "-c", cpu] if cpu != "-" else []
    p = subprocess.run(pin + shlex.split(cmd) + ["-s", str(n)], capture_output=True, text=True)
    m = PAT.search(p.stdout)
    if not m:
        raise SystemExit(f"{cmd} {n}: {p.stdout}{p.stderr}")
    return float(m[1]) * UNITS[m[2]], float(m[3]) * UNITS[m[4]]


def run(out, rounds, cpus, sizes, impls):
    sizes = SETS.get(sizes) or [int(x) for x in sizes.split(",")]
    impls = [i.split("=", 1) for i in impls]
    cpus = cpus.split(",")
    parts = [sizes[i::len(cpus)] for i in range(len(cpus))]
    with open(out, "a") as f:
        def work(a):
            cpu, part = a
            for r in range(rounds):
                for n in part:
                    order = impls[:]
                    random.shuffle(order)
                    for name, cmd in order:
                        s, t = once(cmd, cpu, n)
                        f.write(f"{n} {name} {t:.6g} {s:.6g}\n")
                        f.flush()
        with ThreadPoolExecutor(len(cpus)) as ex:
            list(ex.map(work, zip(cpus, parts)))


def med(v):
    """The median, or the lower quartile with QUARTILE=1 in the environment (for noisy machines)."""
    v = sorted(v)
    if os.environ.get("QUARTILE"):
        return v[(len(v) - 1) // 4]
    k = len(v) // 2
    return v[k] if len(v) % 2 else (v[k - 1] + v[k]) / 2


def gm(v):
    p = 1.0
    for x in v:
        p *= x ** (1 / len(v))
    return p


def ratios(d, a, b, col, resample=False):
    out = []
    for n in sorted(d):
        x, y = [r[col] for r in d[n][a]], [r[col] for r in d[n][b]]
        if resample:
            x, y = random.choices(x, k=len(x)), random.choices(y, k=len(y))
        out.append(med(x) / med(y))
    return out


def report(path, ref, names):
    d = {}
    for l in open(path):
        n, name, t, s = l.split()
        d.setdefault(int(n), {}).setdefault(name, []).append((float(t), float(s)))
    names = names or [x for x in next(iter(d.values())) if x != ref]
    print("size      " + f"{ref + ' us':>12} {'plan ms':>9}" + "".join(f"{x + ' us':>12} {'plan ms':>9} {'ratio':>7} {'95%':>15}" for x in names))
    for n in sorted(d):
        line = f"{n:<10}{med([r[0] for r in d[n][ref]]) * 1e6:12.4g} {med([r[1] for r in d[n][ref]]) * 1e3:9.4g}"
        for x in names:
            one = {n: d[n]}
            bs = sorted(ratios(one, x, ref, 0, True)[0] for _ in range(1000))
            line += (f"{med([r[0] for r in d[n][x]]) * 1e6:12.4g} {med([r[1] for r in d[n][x]]) * 1e3:9.4g} "
                     f"{ratios(one, x, ref, 0)[0]:7.3f}  [{bs[25]:.3f}, {bs[974]:.3f}]")
        print(line)
    for x in names:
        for col, what in ((0, "transform time"), (1, "planning time")):
            bs = sorted(gm(ratios(d, x, ref, col, True)) for _ in range(2000))
            print(f"{x} / {ref}, {what}: {gm(ratios(d, x, ref, col)):.3f}  [{bs[50]:.3f}, {bs[1949]:.3f}]  over {len(d)} sizes")


if __name__ == "__main__":
    if sys.argv[1] == "run":
        run(sys.argv[2], int(sys.argv[3]), sys.argv[4], sys.argv[5], sys.argv[6:])
    else:
        random.seed(1)
        report(sys.argv[2], sys.argv[3], sys.argv[4:])
