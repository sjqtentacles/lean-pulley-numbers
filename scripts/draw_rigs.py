"""Draw rigs from the data files as SVG pictures.

Only the practical variant is drawn: anchors overhead, load at the bottom, every
rope lifting. For each ratio the rig from the smallest pulley count is used.

The model is one-dimensional (all strands vertical). The pictures spread the
parts out sideways so the ropes can be followed; slanted strands stand for
vertical ones. Every strand is checked to leave its contact in the direction
the notation says (up or down), so a picture cannot contradict its rig.

Run from the project root:  python3 scripts/draw_rigs.py
Writes pictures/practical/*.svg and pictures/practical.html
"""
import glob, html, itertools, math, os, re, sys
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen_lean import parse, tensions, heights  # noqa: E402

RW = 13          # wheel radius
SLOT = 62        # horizontal spacing of pulleys
LEFT = 46
CEIL = 54        # y of the ceiling
LEVEL = 78       # vertical spacing of floating pulleys
HOOK = 9
COLORS = ["#c2410c", "#1d4ed8", "#15803d", "#7e22ce", "#b45309", "#0e7490"]
# ratios whose pictures are also written, without heading or notation, for the paper
PAPER_FIGURES = {Fr(3, 2), Fr(8), Fr(7), Fr(6, 5), Fr(3), Fr(16, 7)}


def frac(q):
    return str(q.numerator) if q.denominator == 1 else f"{q.numerator}/{q.denominator}"


class Drawing:
    def __init__(self, desc, ratio, perm=None):
        self.desc, self.ratio, self.perm = desc, ratio, perm
        self.ropes = parse(desc)
        nodes = [t[1] for rope in self.ropes for t in rope if isinstance(t[1], int)]
        self.F = 1 + max(nodes, default=-1)
        ts = tensions(self.ropes, self.F)
        self.tension = [Fr(t, ts[0]) for t in ts]
        self.h = heights(self.ropes, self.F)
        self.pulleys = self.F + sum(1 for rope in self.ropes for t in rope
                                    if t[0] == "redirect" or (t[0] == "over" and t[1] == "L"))
        self.layout()

    # ---- layout -------------------------------------------------------
    def layout(self):
        maxh = max(self.h, default=-1)
        self.fy = [CEIL + 70 + (maxh - h) * LEVEL for h in self.h]
        self.YL = CEIL + 70 + (maxh + 1) * LEVEL + 34
        slot = [0]

        def new_x():
            slot[0] += 1
            k = slot[0] - 1
            if self.perm is not None and k < len(self.perm):
                k = self.perm[k]
            return LEFT + k * SLOT

        self.fx = [None] * self.F
        ents = []
        for rope in self.ropes:
            row = []
            for kind, node, up in rope:
                e = {"kind": kind, "node": node, "up": up, "x": None, "y": None}
                if kind == "over" and node != "L":
                    if self.fx[node] is None:
                        self.fx[node] = new_x()
                    e["x"], e["y"] = self.fx[node], self.fy[node]
                elif kind == "over":
                    e["x"], e["y"] = new_x(), self.YL - 8 - RW
                elif kind == "redirect":
                    e["x"], e["y"] = new_x(), CEIL + 8 + RW
                row.append(e)
            ents.append(row)
        # ties to floating pulleys sit on the pulley's own column
        for row in ents:
            for e in row:
                if e["kind"] == "tie" and e["node"] != "L":
                    e["x"] = self.fx[e["node"]]
                    e["y"] = self.fy[e["node"]] + (-(RW + HOOK) if e["up"] else (RW + HOOK))
        # choose the direction in which the rope travels round each wheel
        for row in ents:
            for k, e in enumerate(row):
                if e["kind"] not in ("over", "redirect"):
                    continue
                px = row[k - 1]["x"] if k > 0 else None
                nx = row[k + 1]["x"] if k + 1 < len(row) else None
                if px is not None and nx is not None and px != nx:
                    ltr = px < nx
                elif px is not None and px != e["x"]:
                    ltr = px < e["x"]
                elif nx is not None and nx != e["x"]:
                    ltr = nx > e["x"]
                else:
                    ltr = True
                e["ltr"] = ltr
                over_top = e["kind"] == "redirect" or not e["up"]
                # rho > 0: wheel centre lies to the right of the rope's direction of travel
                e["rho"] = RW if ltr == over_top else -RW
        # free ends hang straight below or above the strand they belong to
        for row in ents:
            for k, e in enumerate(row):
                if e["kind"] in ("over", "redirect") or e["x"] is not None:
                    continue
                nb = row[k + 1] if k == 0 else row[k - 1]
                if nb["kind"] in ("over", "redirect"):
                    arriving = k == 0
                    left = nb["ltr"] == arriving
                    x = nb["x"] - RW if left else nb["x"] + RW
                elif nb["x"] is not None:
                    x = nb["x"]
                else:
                    x = new_x()
                    nb["x"] = x
                e["x"] = x
            for k, e in enumerate(row):
                if e["kind"] == "anchor":
                    e["y"] = CEIL
                elif e["kind"] == "tie" and e["node"] == "L":
                    e["y"] = self.YL
                elif e["kind"] == "hand":
                    prev = next(p for p in reversed(row[:k]) if p["kind"] in ("tie", "over"))
                    e["pull_up"] = prev["up"]
                    e["y"] = CEIL + 16 if prev["up"] else self.YL - 30
        # tangent points: every strand is a straight line touching the wheels it joins
        for row in ents:
            for a, b in zip(row, row[1:]):
                ra, rb = a.get("rho", 0), b.get("rho", 0)
                vx, vy = b["x"] - a["x"], b["y"] - a["y"]
                D = math.hypot(vx, vy)
                ux, uy = vx / D, vy / D
                al = (rb - ra) / D
                be = math.sqrt(max(0.0, 1 - al * al))
                nx_, ny_ = al * ux + be * (-uy), al * uy + be * ux
                a["out"] = (a["x"] - ra * nx_, a["y"] - ra * ny_)
                b["in"] = (b["x"] - rb * nx_, b["y"] - rb * ny_)
        self.ents = ents
        self.nslots = slot[0]
        self.width = max(LEFT * 2 + (slot[0] - 1) * SLOT, 230, int(24 + 5.5 * len(self.desc)))
        self.check()

    def cost(self):
        """Lower is tidier: strands close to vertical, few crossings."""
        segs = [(a["out"], b["in"], id(a), id(b)) for row in self.ents for a, b in zip(row, row[1:])]
        total = sum(abs(q[0] - p[0]) for p, q, _, _ in segs)

        def side(p, q, r):
            return (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])

        for i in range(len(segs)):
            for j in range(i + 1, len(segs)):
                p1, q1, a1, b1 = segs[i]
                p2, q2, a2, b2 = segs[j]
                if {a1, b1} & {a2, b2}:
                    continue
                if side(p1, q1, p2) * side(p1, q1, q2) < 0 and side(p2, q2, p1) * side(p2, q2, q1) < 0:
                    total += 150
        return total

    @classmethod
    def tidiest(cls, desc, ratio):
        """Try every left-to-right order of the pulleys and keep the tidiest picture."""
        base = cls(desc, ratio)
        best, best_cost = base, base.cost()
        if base.nslots <= 6:
            for perm in itertools.permutations(range(base.nslots)):
                try:
                    d = cls(desc, ratio, perm)
                except (AssertionError, ZeroDivisionError):
                    continue
                c = d.cost()
                if c < best_cost - 1e-9:
                    best, best_cost = d, c
        return best

    def check(self):
        """Every strand must leave its contact in the direction the notation gives."""
        for row in self.ents:
            for a, b in zip(row, row[1:]):
                pa, pb = a["out"], b["in"]
                for e, here, there in ((a, pa, pb), (b, pb, pa)):
                    if e["kind"] in ("tie", "over"):
                        goes_up = there[1] < here[1]
                        assert goes_up == e["up"], (self.desc, e, here, there)
                    elif e["kind"] == "redirect":
                        assert there[1] > here[1], (self.desc, e)

    # ---- drawing ------------------------------------------------------
    def svg(self, plain=False):
        W, YL = self.width, self.YL
        if plain:
            W = max(LEFT * 2 + (self.nslots - 1) * SLOT, 170)
            top = CEIL - 12
            H = YL + 40 + 8 + 16 * len(self.ropes)
            o = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 {top} {W} {H - top}" width="{W}" height="{H - top}" '
                 f'font-family="Libertinus Serif, serif">']
        else:
            H = YL + 40 + 22 + 18 * len(self.ropes)
            o = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" '
                 f'font-family="system-ui, -apple-system, sans-serif">',
                 f'<rect width="{W}" height="{H}" fill="#fbfaf7"/>']
            num, den = self.ratio.numerator, self.ratio.denominator
            o.append(f'<text x="12" y="24" font-size="20" font-weight="700" fill="#1c1917">{num} : {den}</text>')
            o.append(f'<text x="{W - 12}" y="24" font-size="11" text-anchor="end" fill="#78716c">'
                     f'{self.pulleys} pulley{"" if self.pulleys == 1 else "s"}</text>')
        # ceiling
        o.append(f'<line x1="8" y1="{CEIL}" x2="{W - 8}" y2="{CEIL}" stroke="#44403c" stroke-width="3"/>')
        for x in range(12, W - 8, 9):
            o.append(f'<line x1="{x}" y1="{CEIL}" x2="{x + 6}" y2="{CEIL - 7}" stroke="#a8a29e" stroke-width="1"/>')
        # load
        lx = [e["x"] for row in self.ents for e in row if e["node"] == "L"]
        x0, x1 = min(lx) - 26, max(lx) + 26
        o.append(f'<rect x="{x0}" y="{YL}" width="{x1 - x0}" height="30" rx="3" fill="#d6d3d1" stroke="#57534e"/>')
        o.append(f'<text x="{(x0 + x1) / 2}" y="{YL + 20}" font-size="12" text-anchor="middle" fill="#292524">'
                 f'load {frac(self.ratio)}</text>')
        # wheels
        seen = set()
        for row in self.ents:
            for e in row:
                if e["kind"] == "redirect":
                    o.append(f'<line x1="{e["x"]}" y1="{CEIL}" x2="{e["x"]}" y2="{e["y"]}" stroke="#57534e" stroke-width="2"/>')
                elif e["kind"] == "over" and e["node"] == "L":
                    o.append(f'<line x1="{e["x"]}" y1="{e["y"]}" x2="{e["x"]}" y2="{YL}" stroke="#57534e" stroke-width="2"/>')
                if e["kind"] in ("over", "redirect"):
                    key = (e["x"], e["y"])
                    if key in seen:
                        continue
                    seen.add(key)
                    o.append(f'<circle cx="{e["x"]}" cy="{e["y"]}" r="{RW}" fill="#f5f5f4" stroke="#57534e" stroke-width="1.5"/>')
                    o.append(f'<circle cx="{e["x"]}" cy="{e["y"]}" r="2.2" fill="#57534e"/>')
        # ropes
        for r, row in enumerate(self.ents):
            col = COLORS[r % len(COLORS)]
            d = [f'M{row[0]["out"][0]:.1f} {row[0]["out"][1]:.1f}']
            for e in row[1:]:
                d.append(f'L{e["in"][0]:.1f} {e["in"][1]:.1f}')
                if e["kind"] in ("over", "redirect"):
                    a0 = math.atan2(e["in"][1] - e["y"], e["in"][0] - e["x"])
                    a1 = math.atan2(e["out"][1] - e["y"], e["out"][0] - e["x"])
                    sweep = 1 if e["rho"] > 0 else 0
                    turn = (a1 - a0) % (2 * math.pi) if sweep else (a0 - a1) % (2 * math.pi)
                    large = 1 if turn > math.pi else 0
                    d.append(f'A{RW} {RW} 0 {large} {sweep} {e["out"][0]:.1f} {e["out"][1]:.1f}')
            o.append(f'<path d="{" ".join(d)}" fill="none" stroke="{col}" stroke-width="2.2" '
                     f'stroke-linejoin="round" stroke-linecap="round"/>')
            for e in row:
                if e["kind"] == "tie" and e["node"] != "L":
                    cy = self.fy[e["node"]]
                    o.append(f'<line x1="{e["x"]}" y1="{cy}" x2="{e["x"]}" y2="{e["y"]}" stroke="#57534e" stroke-width="2"/>')
                    o.append(f'<circle cx="{e["x"]}" cy="{e["y"]}" r="3" fill="{col}"/>')
                elif e["kind"] in ("anchor", "tie"):
                    o.append(f'<circle cx="{e["x"]}" cy="{e["y"]}" r="3" fill="{col}"/>')
                elif e["kind"] == "hand":
                    x, y = e["x"], e["y"]
                    tip = y - 9 if e["pull_up"] else y + 9
                    o.append(f'<path d="M{x - 5} {y} L{x + 5} {y} L{x} {tip} Z" fill="{col}"/>')
                    o.append(f'<text x="{x + 9}" y="{y + 4}" font-size="11" fill="{col}">pull 1</text>')
        # pulley labels
        for i in range(self.F):
            o.append(f'<circle cx="{self.fx[i]}" cy="{self.fy[i]}" r="7.5" fill="#f5f5f4"/>')
            o.append(f'<text x="{self.fx[i]}" y="{self.fy[i] + 3}" font-size="8.5" text-anchor="middle" fill="#57534e">P{i + 1}</text>')
        # legend
        y = YL + (50 if plain else 54)
        for r in range(len(self.ropes)):
            col = COLORS[r % len(COLORS)]
            o.append(f'<line x1="12" y1="{y - 4}" x2="34" y2="{y - 4}" stroke="{col}" stroke-width="2.2"/>')
            who = " (hand rope)" if r == 0 and not plain else ""
            o.append(f'<text x="40" y="{y}" font-size="11" fill="#44403c">tension {frac(self.tension[r])}{who}</text>')
            y += 16 if plain else 18
        if not plain:
            o.append(f'<text x="12" y="{y + 2}" font-size="9" font-family="ui-monospace, Menlo, monospace" fill="#a8a29e">'
                     f'{html.escape(self.desc)}</text>')
        o.append("</svg>")
        return "\n".join(o)


def minimal_rigs(root, prefix):
    """ratio -> (pulley count, description), from the smallest file that has it."""
    best = {}
    for fn in sorted(glob.glob(os.path.join(root, "data", prefix + "*.txt"))):
        n = int(re.search(r"(\d)\.txt$", fn).group(1))
        for line in open(fn):
            if "\t" in line:
                val, desc = line.rstrip("\n").split("\t")
                best.setdefault(Fr(val), (n, desc))
    if Fr(1) in best:
        best[Fr(1)] = (0, "L+ H")
    return best


def main():
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    out = os.path.join(root, "pictures", "practical")
    os.makedirs(out, exist_ok=True)
    rigs = minimal_rigs(root, "pra")
    cards = {}
    for q in sorted(rigs):
        n, desc = rigs[q]
        d = Drawing.tidiest(desc, q)
        assert d.pulleys == n, (q, n, d.pulleys, desc)
        svg = d.svg()
        open(os.path.join(out, f"{q.numerator}_{q.denominator}.svg"), "w").write(svg)
        if q in PAPER_FIGURES:
            figs = os.path.join(root, "paper", "figures")
            os.makedirs(figs, exist_ok=True)
            open(os.path.join(figs, f"{q.numerator}_{q.denominator}.svg"), "w").write(d.svg(plain=True))
        cards.setdefault(n, []).append(svg)
    page = ["<!doctype html><meta charset='utf-8'><title>Pulley rigs</title>",
            "<style>body{font-family:system-ui,-apple-system,sans-serif;background:#f5f5f4;color:#1c1917;margin:24px}"
            "h1{font-size:22px;margin:0 0 4px}p{color:#57534e;max-width:70ch}h2{font-size:15px;margin:28px 0 10px}"
            ".g{display:flex;flex-wrap:wrap;gap:14px;align-items:flex-start}.g svg{border:1px solid #d6d3d1;border-radius:6px;height:auto;max-width:100%}</style>",
            "<h1>Pulley rigs, practical variant</h1>",
            "<p>One rig for every lifting ratio reachable with up to four pulleys, each drawn with the fewest "
            "pulleys that reach it. Anchors are overhead and every rope lifts. Strands are drawn slanted only "
            "to keep them apart; in the model they are all vertical.</p>"]
    for n in sorted(cards):
        page.append(f"<h2>{n} pulley{'' if n == 1 else 's'}: {len(cards[n])} new ratio{'' if len(cards[n]) == 1 else 's'}</h2><div class='g'>")
        page += cards[n]
        page.append("</div>")
    open(os.path.join(root, "pictures", "practical.html"), "w").write("\n".join(page))
    print(f"drew {len(rigs)} rigs:", {n: len(c) for n, c in sorted(cards.items())})


if __name__ == "__main__":
    main()
