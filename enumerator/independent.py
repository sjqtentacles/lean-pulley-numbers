"""A second, independent enumerator, for checking the C program on small cases.

It shares no code with enumerator/pulley.c. It builds every rope as a token
sequence, keeps the ropes that obey the direction rules, combines them into
rigs, and solves each rig's equilibrium with exact fractions.

For n pulleys it prints the number of valid rigs and the set of ratios, and
compares both with data/gen<n>.txt or data/pra<n>.txt.

Rigs are counted up to reordering the ropes and reversing a rope end for end,
and in the same normal form as the C program: no redirect next to an anchor or
hand end, and never three redirects in a row.

Usage: python3 enumerator/independent.py N g|p
"""
import itertools, os, sys
from fractions import Fraction as Fr

A, H, R = "A", "H", "R"


def scan(practical, rope):
    """Direction rules along one rope. Returns (ok, height relations)."""
    first, after_anchor, prev, flips, edges = True, False, None, 0, []
    for tok in rope:
        if tok == A:
            if first:
                after_anchor = True
            elif practical and (flips != 0 or (prev is not None and not prev[1])):
                return False, edges
            flips = 0
        elif tok == H:
            if practical and flips != 0:
                return False, edges
            flips = 0
        elif tok == R:
            flips += 1
        else:
            _, node, up = tok
            if practical and node == "L" and not up:
                return False, edges
            if prev is None:
                if practical and ((after_anchor and not up) or flips != 0):
                    return False, edges
            else:
                m, upm = prev
                if (upm != up) != (flips % 2 == 0):
                    return False, edges
                if practical and (flips > 1 or (flips == 1 and not up)):
                    return False, edges
                if flips == 0 and m != "L" and node != "L":
                    if m == node:
                        return False, edges
                    edges.append((m, node) if upm else (node, m))
            prev, flips = (node, up), 0
        first = False
    return True, edges


def ropes(F, extra, practical, hand):
    """All direction-legal ropes in normal form, as (tokens, sheave mask, extra pulleys, forces, edges)."""
    nodes = ["L"] + list(range(F))
    ties = [("t", n, u) for n in nodes for u in (True, False)]
    overs = [("o", n, u) for n in nodes for u in (True, False)]
    out = []

    def finish(seq):
        ok, edges = scan(practical, seq)
        if not ok:
            return
        force = {}
        for t in seq:
            if isinstance(t, tuple):
                force[t[1]] = force.get(t[1], 0) + (2 if t[0] == "o" else 1) * (1 if t[2] else -1)
        mask = sum(1 << t[1] for t in seq if isinstance(t, tuple) and t[0] == "o" and t[1] != "L")
        used = sum(1 for t in seq if t == R or (isinstance(t, tuple) and t[0] == "o" and t[1] == "L"))
        if F > 0 and not any(n != "L" for n in force):
            return  # touches no floating pulley: its tension would be undetermined
        out.append((tuple(seq), mask, used, force, edges))

    def grow(seq, mask, used):
        # close the rope
        if seq[-1] != R:
            ends = [H] if hand else [A] + ties
            for e in ends:
                finish(seq + [e])
        elif not hand:
            for e in ties:
                finish(seq + [e])
        # add a redirect
        if used < extra and seq[-1] != A and not (len(seq) >= 2 and seq[-1] == R and seq[-2] == R):
            if scan(practical, seq + [R])[0]:
                grow(seq + [R], mask, used + 1)
        # add a sheave
        for o in overs:
            n = o[1]
            if n == "L":
                if used >= extra:
                    continue
                nm, nu = mask, used + 1
            else:
                if mask >> n & 1:
                    continue
                nm, nu = mask | (1 << n), used
            if scan(practical, seq + [o])[0]:
                grow(seq + [o], nm, nu)

    for s in [A] + ties:
        grow([s], 0, 0)
    return out


def acyclic(F, edges):
    above = {i: set() for i in range(F)}
    for lo, hi in edges:
        above[lo].add(hi)
    state = {}

    def visit(i):
        if state.get(i) == 1:
            return False
        if state.get(i) == 2:
            return True
        state[i] = 1
        if not all(visit(j) for j in above[i]):
            return False
        state[i] = 2
        return True

    return all(visit(i) for i in range(F))


def ratio(F, practical, chosen):
    """chosen[0] is the hand rope. Returns the ratio, or None if the rig is not valid."""
    forces = [c[3] for c in chosen]
    for j in range(F):
        col = [f.get(j, 0) for f in forces]
        if not (any(x > 0 for x in col) and any(x < 0 for x in col)):
            return None
    if not acyclic(F, [e for c in chosen for e in c[4]]):
        return None
    # tensions: hand rope has tension 1; solve the F balance equations for the others
    M = [[Fr(forces[r + 1].get(j, 0)) for r in range(F)] + [Fr(-forces[0].get(j, 0))] for j in range(F)]
    for c in range(F):
        piv = next((i for i in range(c, F) if M[i][c] != 0), None)
        if piv is None:
            return None
        M[c], M[piv] = M[piv], M[c]
        M[c] = [x / M[c][c] for x in M[c]]
        for i in range(F):
            if i != c and M[i][c] != 0:
                M[i] = [a - M[i][c] * b for a, b in zip(M[i], M[c])]
    t = [Fr(1)] + [M[j][F] for j in range(F)]
    if any(x <= 0 for x in t):
        return None
    W = sum(Fr(f.get("L", 0)) * x for f, x in zip(forces, t))
    if W == 0 or (practical and W < 0):
        return None
    return abs(W)


def key(tok):
    if tok == A: return (0, 0, 0)
    if tok == H: return (1, 0, 0)
    if tok == R: return (2, 0, 0)
    return (3 if tok[0] == "t" else 4, -1 if tok[1] == "L" else tok[1], int(tok[2]))


def enumerate_rigs(n, practical):
    found, canon = set(), set()
    for F in range(n + 1):
        extra = n - F
        full = (1 << F) - 1
        hands = ropes(F, extra, practical, True)
        others = ropes(F, extra, practical, False)

        def pick(start, k, mask, used, chosen):
            if k == 0:
                if mask != full:
                    return
                q = ratio(F, practical, chosen)
                if q is None:
                    return
                found.add(q)
                rest = []
                for c in chosen[1:]:
                    a = tuple(key(t) for t in c[0])
                    rest.append(min(a, a[::-1]))
                canon.add((tuple(key(t) for t in chosen[0][0]), tuple(sorted(rest))))
                return
            for i in range(start, len(others)):
                c = others[i]
                if c[1] & mask or used + c[2] > extra:
                    continue
                pick(i, k - 1, mask | c[1], used + c[2], chosen + [c])

        for h in hands:
            pick(0, F, h[1], h[2], [h])
    return found, len(canon)


if __name__ == "__main__":
    n, mode = int(sys.argv[1]), sys.argv[2]
    practical = mode == "p"
    found, count = enumerate_rigs(n, practical)
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    fn = os.path.join(root, "data", ("pra" if practical else "gen") + f"{n}.txt")
    if not os.path.exists(fn):
        print(f"{'practical' if practical else 'general'} n={n}: independent enumerator finds {len(found)} ratios "
              f"from {count} valid rigs; no data file to compare with")
        sys.exit(0)
    lines = open(fn).read().splitlines()
    theirs = {Fr(l.split("\t")[0]) for l in lines[1:] if "\t" in l}
    their_count = int(lines[0].split(" distinct ratios, ")[1].split(" valid")[0])
    print(f"{'practical' if practical else 'general'} n={n}: independent enumerator finds {len(found)} ratios from {count} valid rigs; "
          f"C program has {len(theirs)} ratios from {their_count} valid rigs")
    print("   ratio sets equal:", found == theirs, "  rig counts equal:", count == their_count)
    if found != theirs:
        print("   only here:", sorted(found - theirs)[:10], " only in C:", sorted(theirs - found)[:10])
