# Pulley numbers

Which lifting ratios can be rigged with *n* pulleys?

A ratio is a "pulley number of order *n*" if some arrangement of at most *n* ideal
pulleys and any number of ropes lets a hand force of 1 hold a load of that size.
This project computes those sets for up to five pulleys, proves bounds on them,
and checks the main bound and every listed ratio in Lean 4.

**Main result.** No arrangement of *n* ideal pulleys lifts more than 2^*n* times
the hand force, and in fact the ratio is at most the product, over the ropes, of
the number of straight strands of each rope. This is proved in Lean for every
rig ([`PulleyNumbers/Bound.lean`](PulleyNumbers/Bound.lean)) and written up in
[`paper/pulley-numbers.pdf`](paper/pulley-numbers.pdf).

## Status

| Part | State |
|---|---|
| Model definition | Written down below. It is this project's own definition. |
| Exhaustive enumeration | Done for 0–5 pulleys in both variants, in C (`enumerator/pulley.c`). |
| Independent check of the solver | Done: 958 example rigs re-solved by a different method, 0 mismatches. |
| Lean | Builds with Lean 4.36.0 and Mathlib. The full model is defined in Lean, and all 958 (variant, pulleys, ratio) entries of the tables are proved achievable. |
| Bound in Lean | The strand-product bound is proved in Lean for all rigs: every ratio with at most *n* pulleys is a fraction *p*/*q* with 1 ≤ *p*, *q* ≤ 2^*n*. |
| Gap | The gap for overhead anchors is proved on paper only. |
| Completeness of the lists | Rests on the enumerators: two independent programs agree up to four pulleys in both variants. Five pulleys rests on one program. |

## The model

- Pulleys and ropes are weightless and frictionless. All forces are vertical.
- A pulley is fixed to the anchor, mounted on the load, or floating. Exactly one
  rope runs over each pulley, and both strands leave it in the same direction.
- A rope has one tension along its whole length. Each rope end is tied to the
  anchor, the load, the block of a floating pulley, or is held in the hand.
  Exactly one end is in the hand. Ropes are never tied to other ropes.
- Along a rope, the pulls on successive contacts alternate between up and down,
  unless a fixed pulley sits between them as a redirect, which costs one pulley.
  Two redirects in a row restore the alternation (general variant only).
- With *F* floating pulleys there are exactly *F* + 1 ropes, the tensions are
  determined uniquely up to scale, and every tension is strictly positive.
- Floating pulleys are points and their heights must be consistent: a rope
  segment joining two of them directly, with no redirect in between, puts one
  above the other, and these relations must not form a cycle.

Two variants:

- **general**: anchor points at any height, and ropes may pull the load downward.
- **practical**: anchors only overhead, and ropes only lift the load.

## Results

Number of distinct ratios achievable with at most *n* pulleys:

| *n* | general | practical |
|---|---|---|
| 0 | 1 | 1 |
| 1 | 3 | 2 |
| 2 | 10 | 6 |
| 3 | 32 | 20 |
| 4 | 115 | 72 |
| 5 | 424 | 274 |

Observations for *n* ≤ 5 in both variants. The first, and the smallest general
ratio in the second, are now proved for all *n* in Lean; that 13, 14 and 25–30
are missing follows from the gap theorem, proved on paper; the rest is computed
only:

- The largest ratio is 2^*n* in both variants.
- General: every whole number from 1 to 2^*n* is achievable; the smallest ratio is 1/2^*n*.
- Practical, *n* = 4: whole numbers 1–12, 15 and 16 are achievable; 13 and 14 are not.
- Practical, *n* = 5: whole numbers 1–24, 31 and 32 are achievable; 25–30 are not.
- Practical: the smallest ratio is 1, 1/2, 1/5, 1/11, 1/23 for *n* = 1, …, 5. The
  value 1/23 was predicted from the first four (denominator 3·2^(*n*−2) − 1)
  before the five-pulley run.
- Non-trivial denominators appear: 3 at *n* = 2 (general), 5 at *n* = 3, and 7, 9, 11 at *n* = 4.

The full sets, with one example rig per ratio, are in `data/` (`gen*.txt` general,
`pra*.txt` practical).

### Reading a rig

`L+ (P1-) H | L+ (P2-) P1+ | L+ ^ P2+` is three ropes separated by `|`.

- `A` anchor, `H` hand, `L` load, `P1` floating pulley 1.
- `X+` a rope end tied to `X`, pulling it up (`-` down).
- `(X+)` the rope runs over the sheave of `X`, pulling it up with twice the tension.
- `^` a fixed redirect pulley.

## Pictures

`pictures/practical.html` is a gallery of all 274 practical-variant ratios for up
to five pulleys, each drawn with the fewest pulleys that reach it. The same
drawings are in `pictures/practical/` as one SVG per ratio, for example
`7_1.svg`.

![The 7 : 1 rig](pictures/practical/7_1.svg)

The model is one-dimensional, so the pictures spread the parts sideways and
draw strands slanted to keep them apart. The script checks that every strand
leaves its contact in the direction the notation says, and tries every
left-to-right order of the pulleys to pick the tidiest. The general variant
(floor anchors, ropes pulling down on the load) is not drawn yet.

```bash
python3 scripts/draw_rigs.py
```

## Reproducing

```bash
cc -O2 -o enumerator/pulley enumerator/pulley.c
```

```bash
./enumerator/pulley 3 p v
```

Arguments: number of pulleys, `g` or `p` for the variant, and any third argument
to print an example rig per ratio. Four pulleys takes about a minute in the
general variant.

```bash
python3 enumerator/crosscheck.py data/*.txt
```

The cross-check re-solves every example by rope-length bookkeeping (move the load
by 1, keep every rope's length fixed, read off the hand's movement) and compares
with the force-balance answer from the C program.

## Known limits

- The Lean model and the C enumerator are two separate encodings of the model
  above. They agree on all 958 examples but have not been proved equivalent.
- An earlier version of the enumerator never tried two redirects in a row. Adding
  that found 940 more valid four-pulley rigs but no new ratio. Other omissions
  of that kind may remain.

- A second enumerator, `enumerator/independent.py`, written separately in Python,
  reproduces both the ratio sets and the exact numbers of valid rigs for up to
  four pulleys in both variants (144,769 practical and 1,144,168 general rigs;
  the general run took about six hours). For five pulleys completeness rests on
  the C program alone.
- Five pulleys in the general variant took 26 CPU-hours (174 million valid rigs); six is out of reach for this program.
- Rescue riggers also clamp ropes onto other ropes (rope grabs). That is outside
  this model and would change the sets.
- A direct query of the OEIS finds no entry containing 1, 3, 10, 32, 115, 424.
  The practical sequence 1, 2, 6, 20, 72, 274 appears at the start of four
  entries (A186576, A272485, A338184, A348351; after a leading 1 in three of them), which continue 1083, 1084, 1088,
  1088. The count for six pulleys has not been computed, so a connection cannot
  be ruled out, though none is expected. An earlier five-term match with A150129
  was a coincidence.

## Prior work

Classical statics already has three standard families, the "systems of pulleys"
of nineteenth-century textbooks: with *n* pulleys the first system gives 2^*n*
and the third gives 2^*n* − 1, while the second, a single rope over all the
pulleys, gives at most *n* + 1 by this project's count of pulleys. Seamanship manuals tabulate
the powers of named tackles (luff, Spanish burton, luff upon luff), and there is
a per-sheave friction formula for the ordinary block and tackle. Rope-rescue
practice has the "T-method" for working out the ratio of one given rig.

A wider survey in November 2026 found the following.

- **The 2^*n* maximum was conjectured before, not proved.** Tuomas Pöysti's
  article "Pulley system analysis" (RopeLab, 2019), written for rope-rescue
  practitioners, concludes that the largest ideal advantage of *N* pulleys is
  2^*N* if two stated premises hold, and leaves the premises unproved. The
  bound here proves it in this model.
- **The proof technique has a close relative.** In simple stochastic games,
  Auger, Badin de Montjoye and Strozecki (MFCS 2021, arXiv 2102.04922) bound
  the denominators of values by 2^*r* using Cramer's rule and the matrix-tree
  theorem, counting spanning trees with one arc per averaging vertex. Rigs with
  one sheave per rope are averaging systems of that kind. Ropes over several
  sheaves, the product-of-strands form and the bound on the numerator were not
  found anywhere.
- **Rainbow spanning trees** (one edge of each colour) are known as mixed
  discriminants (Barvinok, arXiv 1806.05105), in unsigned form.
- **Tendon-driven robots** use graph theory for tendon routing over pulleys
  (Tsai and Lee, 1988), for control and not for ratio sets.
- **Resistance sets** (OEIS A048211; Khan, arXiv 1004.3346) are the nearest
  "values from *n* components" literature, along with "fusible numbers"
  (Erickson, Nivasch, Xu), the times measurable by burning fuses.
- **Equal flow** in network optimisation is related in form: rope tensions are
  a flow in which all strands of one rope carry the same amount.

Not found anywhere: a list or count of the ratios *n* pulleys can produce,
any mention of fractional ratios, the gap, or a formalisation in a proof
assistant. Applied fields (lift roping, cranes, sailing, stage rigging, rope
rescue, cable robots) use a handful of whole-number ratios and do not ask the
general question.

Limits of the survey: open web, arXiv and OEIS by keyword. No journal
databases, MathOverflow and Stack Exchange could not be reached, and the longer
classical treatises (for example Routh's *Analytical Statics*) were not read.
Loney's *Elements of Statics and Dynamics* (arts. 147–150) was read for the
three systems. A search cannot prove absence.

## Main results

Proved in Lean (`PulleyNumbers/Bound.lean`), for every rig and every *n*:

- **Strand-product bound.** The ratio of a rig is a fraction *p*/*q* in which
  *p* and *q* are both at most the product, over its ropes, of the number of
  straight strands of each rope (`certifies_strand_quotient`).
- **Ceiling and floor.** With at most *n* pulleys no ratio exceeds 2^*n*
  (`Achievable.le_two_pow`), none is below 2^(−*n*) (`Achievable.two_pow_ge`),
  and every ratio is a fraction with numerator and denominator at most 2^*n*
  (`Achievable.quotient`).
- For 1 ≤ *n* ≤ 5 both extremes are attained, so they are exact (`max_ratio`,
  `min_ratio_general` in `PulleyNumbers/Extremes.lean`).

Proved on paper only (in `paper/pulley-numbers.pdf`; not checked in Lean or by a human reader):

- **Extremes for all *n*.** The chains that attain 2^*n* and 2^(−*n*) for every *n*.
- **Spanning-tree formula.** The ratio is a quotient of two signed counts of
  spanning trees that use one strand of each rope.
- **Gap.** In the practical variant with *n* ≥ 2, every ratio is 2^*n*, 2^*n* − 1,
  or at most 3·2^(*n*−2).

`scripts/check_determinant.py` checks the determinant and spanning-tree formulas
on every example rig in `data/`. `enumerator/pulley_bound.c` tests the bound on
every enumerated rig; with `RS=1 RH=1` in the environment it also tests
arrangements with negative tensions and inconsistent heights.
`scripts/check_unit_rigs.py N` enumerates the practical rigs with one sheave per
rope and checks each step of the gap proof on them.

The proof of the bound was read by a second AI instance acting as referee. It
re-derived the checks with its own code (including about 1.6 million relaxed
three-pulley systems and 200,000 random systems of up to nine pulleys) and found
no error in the mathematics. Its corrections to wording and to the status of
the observations are incorporated. The bound has since been proved in Lean; the
gap has not, and nothing has been read by a human.

## Paper

`paper/pulley-numbers.pdf` is a thirteen-page draft write-up. Its source is
`paper/pulley-numbers.typ`, with references in `paper/refs.yml`. Build it from
the project root with Typst:

```bash
typst compile --root . paper/pulley-numbers.typ
```

## Lean files

- `PulleyNumbers/Basic.lean`: forces only. Rigs as lists of contacts, force
  balance, and a checker `hasRatio` over whole-number tensions.
- `PulleyNumbers/Examples.lean`: seven well-known rigs checked at the force level.
- `PulleyNumbers/Model.lean`: the full model. `certifies` checks a rig written in
  the data-file notation for shape, pulley count, direction rules, heights,
  equilibrium, uniqueness of tensions and ratio. `Achievable v n num den` says
  some rig with at most `n` pulleys passes.
- `PulleyNumbers/Theorems.lean`: statements about all rigs, proved without
  computation. More pulleys never lose a ratio (`Achievable.mono`); a ratio is a
  fraction, not a pair of numbers (`Achievable.scale`); every practical rig is a
  general rig (`Achievable.general_of_practical`).
- `PulleyNumbers/Strands.lean`: the facts about ropes that the bound needs, in
  core Lean. The force of a rope is a sum of one vector per strand; each vector
  has entries 0, 1, −1 with at most one 1 and one −1; a rope has one more strand
  than sheaves.
- `PulleyNumbers/Bound.lean`: the strand-product bound, using Mathlib's
  determinants. A square matrix whose rows are strand vectors has determinant
  0, 1 or −1; a determinant whose rows are sums of such vectors is at most the
  product of the numbers of summands; and equilibrium gives
  `det M * t₀ = W * D` by the adjugate.
- `PulleyNumbers/Extremes.lean`: for one to five pulleys the largest ratio is
  exactly 2^*n* and the smallest general ratio exactly 2^(−*n*).
- `PulleyNumbers/Data/General.lean`, `PulleyNumbers/Data/Practical.lean`:
  generated. One theorem per table entry, for example
  `practical_3_7_1 : Achievable .practical 3 7 1`, each proved by `decide`.

Regenerate the data theorems after changing `data/`:

```bash
python3 scripts/gen_lean.py
```

```bash
lake exe cache get
```

```bash
lake build
```

The first command downloads prebuilt Mathlib; only `Bound.lean` and
`Extremes.lean` import it. The generator supplies tensions and heights as witnesses; Lean re-checks
everything, so the generator does not need to be trusted. The theorems depend
only on Lean's three standard axioms.

What Lean proves: every listed ratio is achievable under the Lean definition of
the model, and no ratio lies outside the bounds above. It does not prove that
the lists are complete.

## Citation

Sarkisyan, A. (2026). *Pulley Numbers: Which Lifting Ratios Can n Ideal Pulleys
Produce?* (Version 1.0). Zenodo. https://doi.org/10.5281/zenodo.24719722

The DOI [10.5281/zenodo.24719721](https://doi.org/10.5281/zenodo.24719721) always
resolves to the latest version.

## Licence

Code is under the MIT licence (`LICENSE`). The paper in `paper/` is under CC BY 4.0
(`paper/LICENSE`).
