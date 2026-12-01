"""Independent check of the C enumerator's examples.

The C program solves force balance. Here each example is re-solved by rope-length
bookkeeping (kinematics): move the load by 1, require every rope to keep its
length, and read off how far the hand moves. The two answers must agree.
"""
import sys, re
from fractions import Fraction as Fr

def solve(desc):
    ropes = [r.split() for r in desc.split(" | ")]
    nodes = sorted({int(m) for m in re.findall(r"P(\d+)", desc)})
    idx = {j: i for i, j in enumerate(nodes)}
    F = len(nodes)
    # unknowns: v_1..v_F, u (hand). Load velocity fixed to 1.
    rows = []
    for rope in ropes:
        row = [Fr(0)] * (F + 1); rhs = Fr(0)
        for t in rope:
            if t in ("A", "^"): continue
            if t == "H": row[F] += 1; continue
            sheave = t.startswith("(")
            t = t.strip("()")
            s = 1 if t.endswith("+") else -1
            c = 2 if sheave else 1
            name = t[:-1]
            if name == "L": rhs -= c * s
            else: row[idx[int(name[1:])]] += c * s
        rows.append(row + [rhs])
    n = F + 1
    assert len(rows) == n, desc
    M = rows
    for col in range(n):
        piv = next(r for r in range(col, n) if M[r][col] != 0)
        M[col], M[piv] = M[piv], M[col]
        M[col] = [x / M[col][col] for x in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                M[r] = [a - M[r][col] * b for a, b in zip(M[r], M[col])]
    return abs(M[F][n])

bad = total = 0
for fn in sys.argv[1:]:
    for line in open(fn):
        if "\t" not in line: continue
        val, desc = line.rstrip("\n").split("\t")
        total += 1
        if solve(desc) != Fr(val):
            bad += 1; print("MISMATCH", fn, val, desc, solve(desc))
print(f"checked {total} examples, {bad} mismatches")
