"""Merge the per-slice outputs of a parallel enumerator run into one data file."""
import glob, os, re, sys
from fractions import Fraction as Fr

n, mode, tmp = sys.argv[1], sys.argv[2], sys.argv[3]
best, valid, cand = {}, 0, 0
for fn in sorted(glob.glob(os.path.join(tmp, "slice_*.txt"))):
    for line in open(fn):
        if "\t" in line:
            val, desc = line.rstrip("\n").split("\t")
            q = Fr(val)
            if q not in best or (len(desc), desc) < (len(best[q]), best[q]):
                best[q] = desc
        else:
            m = re.search(r"(\d+) valid systems of (\d+) candidates", line)
            if m:
                valid += int(m.group(1)); cand += int(m.group(2))
name = "practical" if mode == "p" else "general"
print(f"{name} N={n} pulleys: {len(best)} distinct ratios, {valid} valid systems of {cand} candidates")
for q in sorted(best):
    s = str(q.numerator) if q.denominator == 1 else f"{q.numerator}/{q.denominator}"
    print(f"{s}\t{best[q]}")
