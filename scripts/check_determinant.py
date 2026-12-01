"""Check the determinant formula for the ratio on every example rig in data/.

For each rig, build the graph whose vertices are the bodies (anchor, load,
floating pulleys, hand) and whose edges are the straight strands of the ropes.
Each rope gives one row: the alternating sum of the edge vectors of its strands.
With the anchor's column dropped, the ratio should be |minor without the hand
column| / |minor without the load column|.

The script also expands both minors over all ways of choosing one strand from
each rope, and checks that every term is 0, +1 or -1 and that a term is nonzero
exactly when the chosen strands form a spanning tree.
"""
import glob, itertools, os, sys
from fractions import Fraction as Fr

def parse(desc):
    ropes = []
    for part in desc.split(" | "):
        rope = []
        for t in part.split():
            if t == "A" or t == "^": rope.append("g")       # anchor end or redirect: the fixed body
            elif t == "H": rope.append("h")
            else:
                name = t.strip("()")[:-1]
                rope.append("o" if name == "L" else int(name[1:]))
        ropes.append(rope)
    return ropes

def det(M):
    M = [row[:] for row in M]; n = len(M); d = Fr(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c] != 0), None)
        if piv is None: return Fr(0)
        if piv != c: M[c], M[piv] = M[piv], M[c]; d = -d
        d *= M[c][c]
        for r in range(c + 1, n):
            f = M[r][c] / M[c][c]
            if f: M[r] = [a - f * b for a, b in zip(M[r], M[c])]
    return d

def is_tree(edges, verts, merged):
    """Do the edges form a spanning tree once the vertices in `merged` are identified?"""
    rep = {v: v for v in verts}
    for v in merged: rep[v] = merged[0]
    parent = {rep[v]: rep[v] for v in verts}
    def find(x):
        while parent[x] != x: x = parent[x]
        return x
    for a, b in edges:
        ra, rb = find(rep[a]), find(rep[b])
        if ra == rb: return False
        parent[ra] = rb
    return len({find(rep[v]) for v in verts}) == 1

checked = terms = 0
for fn in sorted(glob.glob(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "data", "*.txt"))):
    for line in open(fn):
        if "\t" not in line: continue
        val, desc = line.rstrip("\n").split("\t"); q = Fr(val)
        ropes = parse(desc)
        fl = sorted({b for r in ropes for b in r if isinstance(b, int)})
        cols = ["o"] + fl + ["h"]; idx = {c: i for i, c in enumerate(cols)}
        verts = ["g"] + cols
        def vec(a, b, sign):
            v = [Fr(0)] * len(cols)
            if a != "g": v[idx[a]] += sign
            if b != "g": v[idx[b]] -= sign
            return v
        strands = [[(r[i], r[i + 1], (-1) ** i) for i in range(len(r) - 1)] for r in ropes]
        rows = [[sum(x) for x in zip(*[vec(a, b, s) for a, b, s in st])] for st in strands]
        def minor(skip, M):
            return det([[x for j, x in enumerate(row) if j != idx[skip]] for row in M])
        dh, do = minor("h", rows), minor("o", rows)
        assert do != 0 and abs(dh) / abs(do) == q, (desc, val, dh, do)
        product = mu = nu = 1
        for st in strands:
            product *= len(st)
            mu *= sum(1 for x, y, _ in st if not {x, y} <= {"g", "h"})   # an end on the load or a floating pulley
            nu *= sum(1 for x, y, _ in st if not {x, y} <= {"g", "o"})   # an end on a floating pulley or in the hand
        assert abs(dh) <= mu <= product and abs(do) <= nu <= product, desc
        # expansion over one strand per rope
        sh = so = Fr(0)
        for choice in itertools.product(*strands):
            M = [vec(a, b, s) for a, b, s in choice]
            th, to = minor("h", M), minor("o", M)
            assert th in (-1, 0, 1) and to in (-1, 0, 1), desc
            edges = [(a, b) for a, b, s in choice]
            assert (th != 0) == is_tree(edges, verts, ["g", "h"]), desc
            assert (to != 0) == is_tree(edges, verts, ["g", "o"]), desc
            sh += th; so += to; terms += 1
        assert sh == dh and so == do, desc
        checked += 1
print(f"checked {checked} rigs and {terms} strand selections: determinant formula, mu and nu bounds, unit terms and spanning-tree criterion all hold")
