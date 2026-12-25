#!/usr/bin/env python3
"""Make the object with all variants of the kernels that scripts/VariantLab.lean times.

    variants.py ENGINE.s VARIANTLAB DIR JOBS     writes DIR/variants.o

`ENGINE.s` is the engine as `gen_asm OUT.s untimed` writes it; `VARIANTLAB` any build of variantlab
(`names` and `gen` do not call the variants)."""
import re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

eng, lab, d, jobs = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
names = subprocess.run([lab, "names"], capture_output=True, text=True, check=True).stdout.split("\n")
tags = [l for l in names if l.startswith("tags ")][0].split()[1:]
names = [n for n in names if n and not n.startswith("tags ")]
fwd = lambda n: n.endswith("_f") or n.endswith("_f_p2")
with ThreadPoolExecutor(jobs) as ex:
    list(ex.map(lambda i: subprocess.run([lab, "gen", d, str(i), str(jobs)], check=True), range(jobs)))


def assemble(j):
    s = open(f"{d}/v{j}.s").read()
    s = re.sub(r"\blfa_", f"v{j}_", s)
    open(f"{d}/v{j}.s", "w").write(s)
    subprocess.run(["as", f"{d}/v{j}.s", "-o", f"{d}/v{j}.o"], check=True)


with ThreadPoolExecutor(jobs) as ex:
    list(ex.map(assemble, range(1, len(tags))))
s = open(eng).read().replace('\t.section .data.rel.ro,"aw"', "\t.data")
n = len(names)
s += f"""
\t.text
\t.p2align 6
\t.globl lfa_variant
lfa_variant:
\timul rsi, rdi, {8 * n}
\tlea rax, lfa_variants[rip]
\tadd rsi, rax
\tlea rdi, lfa_table[rip]
\tmov ecx, {n}
\trep movsq
\tmov rdi, 0
\tjmp lfa_ok_unit@PLT
\t.data
\t.p2align 3
lfa_variants:
"""
for j in range(len(tags)):
    for x in names:
        s += "\t.quad " + (x if j == 0 or not fwd(x) else re.sub(r"^lfa_", f"v{j}_", x)) + "\n"
open(f"{d}/engine.s", "w").write(s)
subprocess.run(["as", f"{d}/engine.s", "-o", f"{d}/engine.o"], check=True)
subprocess.run(["ld", "-r", "-o", f"{d}/variants.o", f"{d}/engine.o"] + [f"{d}/v{j}.o" for j in range(1, len(tags))], check=True)
