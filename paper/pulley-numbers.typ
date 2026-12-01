// Pulley numbers: which lifting ratios can n ideal pulleys produce?
// Build from the project root:  typst compile --root . paper/pulley-numbers.typ

#let title = "Pulley Numbers"
#let subtitle = [Which lifting ratios can $n$ ideal pulleys produce?]
#let author = "Allen Sarkisyan"
#let affiliation = ""  // optional: affiliation or contact line
#let date = "Draft of 1 December 2026"
#let repo = link("https://github.com/sjqtentacles/lean-pulley-numbers")[the accompanying repository]

#let accent = rgb("#1a4d8f")
#let muted = rgb("#5b6470")

#set document(title: title, author: author)
#set page(
  paper: "a4",
  margin: (x: 2.7cm, top: 2.8cm, bottom: 2.6cm),
  numbering: "1",
  header: context {
    if counter(page).get().first() > 1 {
      set text(size: 8.5pt, fill: muted)
      grid(columns: (1fr, 1fr), align: (left, right), smallcaps(title), author)
      v(-0.55em)
      line(length: 100%, stroke: 0.4pt + muted.lighten(40%))
    }
  },
)
#set text(font: "Libertinus Serif", size: 10.5pt, lang: "en")
#set par(justify: true, leading: 0.64em, spacing: 0.95em)
#set heading(numbering: "1.1")
#show heading.where(level: 1): it => block(above: 1.7em, below: 0.85em)[
  #set text(size: 12.5pt, weight: "bold")
  #if it.numbering != none [#text(fill: accent)[#counter(heading).display("1")] #h(0.5em)]
  #it.body
]
#show heading.where(level: 2): it => block(above: 1.3em, below: 0.7em)[
  #set text(size: 10.5pt, weight: "bold", style: "italic")
  #if it.numbering != none [#counter(heading).display("1.1") #h(0.4em)]
  #it.body
]
#set enum(indent: 0.6em, numbering: "(i)")
#set list(indent: 0.6em, marker: text(fill: accent)[•])
#show link: set text(fill: accent)
#show figure.caption: set text(size: 9.3pt)
#set figure(gap: 0.9em)
#set math.equation(numbering: "(1)", supplement: none)
#show ref: it => {
  let el = it.element
  if el != none and el.func() == math.equation {
    link(el.location(), numbering(el.numbering, ..counter(math.equation).at(el.location())))
  } else { it }
}

// Numbered statements. All kinds share one counter, so numbers run in order of appearance.
#let env(kind, name: none, upright: false, body) = figure(
  kind: "env", supplement: kind, numbering: "1", caption: name,
  if upright { body } else { emph(body) },
)
#show figure.where(kind: "env"): it => block(
  width: 100%, breakable: true, above: 1.05em, below: 1.05em,
  inset: (left: 0.95em, top: 0.15em, bottom: 0.15em),
  stroke: (left: 1.6pt + accent.lighten(30%)),
)[
  #set align(left)
  #strong[#it.supplement #context it.counter.display(it.numbering)#if it.caption != none [ (#it.caption.body)].]
  #it.body
]
#let theorem = env.with("Theorem")
#let lemma = env.with("Lemma")
#let proposition = env.with("Proposition")
#let definition = env.with("Definition", upright: true)
#let proof(body, title: [Proof]) = block(above: 0.9em, below: 1.1em)[
  _#title._ #body #h(1fr) $square$
]
#let step(body) = [#text(style: "italic")[#body]]
// A rig picture at a common scale, so that pulleys are the same size in every figure.
#let rig(name, w, h, scale: 0.0205cm) = image("figures/" + name + ".svg", width: w * scale, height: h * scale)

// ---------------------------------------------------------------- title

#align(center)[
  #text(size: 19pt, weight: "bold")[#title]
  #v(0.35em)
  #text(size: 12pt, style: "italic")[#subtitle]
  #v(1em)
  #text(size: 11pt)[#author]
  #if affiliation != "" [ \ #text(size: 9.5pt)[#affiliation] ]
  #v(0.15em)
  #text(size: 9.5pt, fill: muted)[#date]
]

#v(0.9em)
#block(inset: (x: 1.6em))[
  #line(length: 100%, stroke: 0.5pt + muted.lighten(30%))
  #v(-0.2em)
  #set text(size: 9.8pt)
  #set par(leading: 0.6em)
  *Abstract.* Classical statics describes three families of pulley systems. Built
  from $n$ pulleys, two of them multiply an applied force by $2^n$ and by
  $2^n - 1$, and the third, a single rope over all the pulleys, by at most
  $n + 1$. We ask what else is possible: which numbers are the mechanical
  advantage of _some_ arrangement of at most $n$ ideal pulleys? For a
  one-dimensional model we enumerate every arrangement of up to five pulleys.
  With anchors overhead there are $1, 2, 6, 20, 72, 274$ attainable ratios for
  $n = 0, dots, 5$, and $1, 3, 10, 32, 115, 424$ when anchors may also be placed
  below; most are fractions, such as $3\/2$ and $16\/7$. Our main result is that
  the ratio of any arrangement is at most the product, over its ropes, of the
  number of straight strands of each rope. It follows that $2^n$ is the largest
  ratio, that $2^(-n)$ bounds the ratios from below, and that every ratio is a
  fraction with numerator and denominator at most $2^n$. The proof writes the
  ratio as a quotient of two determinants and expands them over spanning trees
  that use one strand of each rope. With overhead anchors we then show that no
  ratio lies strictly between $3 dot 2^(n-2)$ and $2^n - 1$; here the extremal
  arrangements are systems of averages and behave like random walks. The bound
  $2^n$, and the attainability of every ratio in our tables, are checked in the
  Lean 4 proof assistant.
  #v(0.3em)
  #text(size: 9pt, fill: muted)[
    *Keywords:* pulley systems, mechanical advantage, exhaustive enumeration, formal verification. \
    *MSC 2020:* 70C20, 05A15, 68V20.
  ]
  #v(-0.3em)
  #line(length: 100%, stroke: 0.5pt + muted.lighten(30%))
]

// ---------------------------------------------------------------- 1

= Introduction

Hang a pulley from a load, tie one end of a rope to the ceiling, pass the rope
under the pulley and pull up on the other end. The load is carried by two
strands, so it feels twice the force of the hand. Hang that arrangement from a
second pulley and the force doubles again. Statics textbooks since the
nineteenth century call a chain of $n$ such pulleys the _first system_, with
mechanical advantage $2^n$. They describe a _second system_, in which a single
rope runs over all the pulleys and the advantage is the number of strands that
carry the load, and a _third system_ with advantage $2^n - 1$
#cite(<greaves1886>) #cite(<loney1932>). Lifts,
cranes, sailing boats and rescue teams use many further tackles, nearly always
with a small whole-number advantage, and a rigger can compute the advantage of
any one of them by following the tension along its ropes.

These are particular designs. We ask the converse question.

#block(inset: (left: 0.95em, y: 0.15em), stroke: (left: 1.6pt + accent.lighten(30%)), above: 1.05em, below: 1.05em)[
  *Question.* Which numbers are the mechanical advantage of _some_ arrangement of
  at most $n$ ideal pulleys?
]

We call such a number a _pulley number of order $n$_. The answer is not confined
to whole numbers: the two-pulley rig on the right of @fig-example lifts exactly
$3\/2$ times the applied force. The question belongs with other problems that
ask what a simple physical process can produce, such as which resistances can be
built from $n$ unit resistors, or which times can be measured by burning fuses
#cite(<erickson2022>).

#figure(
  grid(
    columns: (auto, auto),
    column-gutter: 3.2em,
    align: bottom,
    rig("3_1", 170, 180, scale: 0.026cm),
    rig("3_2", 170, 274, scale: 0.026cm),
  ),
  placement: auto,
  caption: [Two rigs with two pulleys. Left: one rope tied to the load, over a
    fixed pulley, under a pulley on the load and up to the hand; three strands
    carry the load and the ratio is 3. Right: the hand pulls up on a floating
    pulley $P_1$; the second rope has tension $1\/2$ and touches the load with
    three strands, so the ratio is $3\/2$.],
) <fig-example>

*Results.* We fix a model in @sec-model. It is our own formalisation, and other
reasonable choices would change the numbers; we return to this in @sec-open.

- _Data_ (@sec-data). We enumerate every valid arrangement of at most five
  pulleys, in two variants of the model, and record the set of ratios.
- _A bound_ (@sec-bound). The ratio never exceeds the product of the numbers of
  strands of the ropes (@thm-bound). Consequently the largest ratio with $n$
  pulleys is exactly $2^n$, every ratio is at least $2^(-n)$, and every ratio is
  a fraction $p \/ q$ with $p, q <= 2^n$. The ratio is a quotient of two signed
  counts of spanning trees (@cor-trees), much as the resistance of an electrical
  network is.
- _A gap_ (@sec-gap). With overhead anchors and $n >= 2$, every ratio is $2^n$,
  $2^n - 1$, or at most $3 dot 2^(n-2)$ (@thm-gap), and all three occur.
- _Verification_ (@sec-lean). The model is defined in Lean 4. Each of the 958
  ratios in our tables with $n >= 1$ comes with a machine-checked rig that
  attains it, and the strand-product bound is proved in Lean for all rigs.

We keep three kinds of statement apart: those proved here on paper, those
checked by machine, and those only observed in the data. @tab-status collects
them.

*Related work.* The textbooks present the three classical systems as families
of designs and do not ask what is best or what else is possible
#cite(<greaves1886>) #cite(<loney1932>). The closest statement we found is in an
article written for rope-rescue practitioners by #cite(<poysti2019>, form: "prose").
It expands the advantage of a tackle with lossy pulleys as a sum of products of
the pulleys' efficiencies and concludes that, if two premises about these
products hold, the largest ideal advantage of $N$ pulleys is $2^N$. The article
leaves the premises unproved and says so. They also force the ideal advantage to
be a whole number, so they cannot hold for a rig such as the one of ratio $3\/2$
in @fig-example. @cor-ceiling proves the conclusion, in our model, for all rigs.

The method of @sec-bound has close relatives. Kirchhoff's theorem writes the
resistance of an electrical network as a quotient of two counts of spanning
trees #cite(<biggs1993>). In a simple stochastic game the value of a position is
the average of the values of its successors, and the values are fractions whose
denominator is at most $4^r$ when there are $r$ averaging positions
#cite(<condon1992>). #cite(<auger2021>, form: "prose") improve this to $2^r$ by
Cramer's rule and the matrix-tree theorem, counting spanning trees that use one
incoming arc at each averaging position. Our choice of one strand of each rope
is the same idea. The rigs of @sec-gap with no rope over more than one sheave
are systems of averages of this kind, and for them the bound on the denominator
in @cor-ceiling is close to theirs. A rope over several sheaves does not give an
average, and this is the case that @thm-bound adds, together with the bound on
the numerator. The spanning trees
of @cor-trees use one strand of each rope. Counts of spanning trees with one
edge of each colour are known to be mixed discriminants #cite(<barvinok2018>). Ours carry signs.

Two neighbouring literatures ask different questions. Work on tendon-driven
robot mechanisms describes the routing of tendons over pulleys by graphs
#cite(<tsai1988>), with the aim of controlling the joints and not of listing
ratios. The set of resistances obtainable from $n$ equal
resistors has been enumerated and bounded #cite(<khan2010>) #cite(<oeis>), and
is the closest analogue of our question that we know.

We found no enumeration of the ratios of pulley systems, no mention of ratios
that are not whole numbers, no result like the gap of @sec-gap, and no
formalisation of pulley systems in a proof assistant. The search has limits. It
was made by keyword on the open web, the arXiv and the OEIS. We had no access
to journal databases, and we did not read the longer classical treatises on
statics. It cannot establish that the question is new.

// ---------------------------------------------------------------- 2

= The model <sec-model>

All forces are vertical. Pulleys and ropes are weightless and frictionless, and
ropes do not stretch.

#definition(name: [rigs])[
  There are three kinds of body: the _anchor_, which is fixed; the _load_; and
  _floating pulleys_. A _pulley_ is fixed to the anchor, mounted on the load, or
  floating, and exactly one rope runs over its sheave. A rope has a single
  tension $T$ along its length; where it runs over a sheave both strands leave
  in the same direction, so it pulls the body carrying the sheave with force
  $2 T$, and where an end is tied it pulls with force $T$. Each rope end is tied
  to the anchor, to the load or to the block of a floating pulley, or is held in
  the _hand_. Exactly one rope end is in the hand, and ropes are not tied to
  other ropes. A _rig_ is such an arrangement of pulleys and ropes.
]

A pulley fixed to the anchor only turns a rope round; we call it a _redirect_.
The proofs below use the following conventions about directions.

- _Strands._ If a rope pulls a body $X$ upward at a contact, the strand that
  leaves this contact rises from $X$; the body at its other end lies above $X$
  and is pulled downward by it.
- _Alternation._ Call the two ends of a rope and the sheaves it runs over its
  _contacts_, in order along the rope; redirects, anchor ends and the hand
  count. A rope reverses direction at every sheave, so its pulls on successive
  contacts alternate between upward and downward. In particular the two contacts
  on either side of a single redirect are pulled in the same direction.
- _Excluded arrangements._ A strand does not join a floating pulley to itself.
  A redirect is not placed next to an anchor end or next to the hand, where it
  would change no force, and a rope does not run over three redirects in
  succession, which would act as one. These exclusions affect the numbers of
  rigs in @tab-counts but not the sets of ratios.

#definition(name: [valid rigs and ratios])[
  A rig with $F$ floating pulleys is _valid_ if
  + it has exactly $F + 1$ ropes;
  + the equilibrium equations of the floating pulleys determine the tensions
    uniquely up to a common factor, and all tensions are positive;
  + heights are consistent: the relation "joined by a straight strand, hence one
    above the other" among floating pulleys has no cycle;
  + the net force of the ropes on the load is not zero.
  The _ratio_ of a valid rig is the absolute value of the net force of the ropes
  on the load, divided by the tension of the rope in the hand. Its number of pulleys $n$ counts
  floating pulleys, pulleys on the load and redirects alike.
]

Condition (i) is the count needed for the rig to be a mechanism with one degree
of freedom, and (ii) makes that precise and keeps every rope taut. We study two
variants.

- In the _general_ variant, anchor points are available at any height, and a
  rope may pull the load downward.
- In the _practical_ variant, anchors are overhead only: every strand to an
  anchor point or to a redirect rises to it. Thus the contact next to an anchor
  end is pulled upward, the contacts on either side of a redirect are both
  pulled upward, and no two redirects are adjacent on a rope. Moreover every
  rope that touches the load pulls it upward. The hand may pull either way.

We write $cal(P)_n$ and $cal(G)_n$ for the sets of ratios of valid rigs with at
most $n$ pulleys in the practical and the general variant. Every practical rig
is a general rig, so $cal(P)_n subset.eq cal(G)_n$, and both families increase
with $n$.

*Example.* In the right-hand rig of @fig-example the hand rope is tied to the
floating pulley $P_1$ and has tension $1$. The other rope is tied to the load,
passes over $P_1$, under a pulley on the load, and ends at the anchor; let its
tension be $t$. The pulley $P_1$ is pulled up by $1$ and down by $2 t$, so
$t = 1\/2$. That rope touches the load with one end and one sheave, so the load
feels $t + 2 t = 3\/2$.

// ---------------------------------------------------------------- 3

= What $n$ pulleys can do <sec-data>

A program generates every valid rig with at most $n$ pulleys and records its
ratio. @tab-counts gives the number of distinct ratios, and @fig-rigs shows three
of the rigs.

#figure(
  table(
    columns: 5,
    align: (center, right, right, right, right),
    stroke: none,
    inset: (x: 1em, y: 0.38em),
    table.hline(stroke: 0.8pt),
    table.header[$n$][$|cal(G)_n|$][valid general rigs][$|cal(P)_n|$][valid practical rigs],
    table.hline(stroke: 0.4pt),
    [0], [1], [2], [1], [1],
    [1], [3], [16], [2], [5],
    [2], [10], [274], [6], [59],
    [3], [32], [12,772], [20], [1,985],
    [4], [115], [1,144,168], [72], [144,769],
    [5], [424], [173,884,954], [274], [18,884,194],
    table.hline(stroke: 0.8pt),
  ),
  caption: [Distinct ratios attainable with at most $n$ pulleys, and the number
    of valid rigs behind them. Rigs are counted up to reordering and reversing
    their ropes; rigs that differ only in the numbering of their floating
    pulleys are counted separately.],
) <tab-counts>

The smallest sets are
$ cal(P)_1 = {1, 2}, quad
  cal(P)_2 = {1/2, 1, 3/2, 2, 3, 4}, quad
  cal(G)_2 = cal(P)_2 union {1/4, 1/3, 2/3, 3/4}. $
The sequence $1, 3, 10, 32, 115, 424$ is not in the OEIS #cite(<oeis>). The
sequence $1, 2, 6, 20, 72, 274$ occurs at the start of four entries there
(A186576, A272485, A338184 and A348351, in three of them after a leading $1$),
which continue $1083$, $1084$, $1088$ and $1088$; we have not computed
$|cal(P)_6|$ and see no reason to expect a connection.

#figure(
  grid(
    columns: (auto, auto, auto),
    column-gutter: 2.2em,
    align: bottom,
    rig("8_1", 216, 368),
    rig("7_1", 216, 368),
    rig("6_5", 216, 368),
  ),
  placement: auto,
  caption: [Three practical rigs with three pulleys. Left: the first classical
    system, ratio $8$. Middle: the third classical system, ratio $7$. Right: a
    rig of ratio $6\/5$ in which the two floating pulleys determine each other.
    The model is one-dimensional; strands are drawn slanted only to keep them
    apart.],
) <fig-rigs>

The following hold for every $n <= 5$. They are observations about the data.
Observation (i), the second half of (ii) and the first half of (iii) are proved
for all $n$ in @sec-bound and @sec-gap. The rest is open.

+ The largest ratio is $2^n$, in both variants.
+ In the general variant every whole number from $1$ to $2^n$ is a ratio, and the
  smallest ratio is $2^(-n)$.
+ In the practical variant with $n >= 2$, the only ratios above $3 dot 2^(n-2)$
  are $2^n - 1$ and $2^n$, and the whole numbers that occur are exactly
  $1, dots, 3 dot 2^(n-2)$ and those two. For instance $cal(P)_5$ has 274
  elements and none lies strictly between $24$ and $31$.
+ In the practical variant with $n >= 2$, the smallest ratio is
  $1 \/ (3 dot 2^(n-2) - 1)$.
+ For $n >= 1$ the practical sets are not closed under taking reciprocals.

Observation (iii) is special to overhead anchors. In the general variant $13$
and $14$ are ratios with four pulleys, and with five pulleys the ratios strictly
between $24$ and $31$ are the whole numbers $25$ to $30$.

*How far the data can be trusted.* That the listed ratios are attainable is
certain under the Lean encoding of the model: each comes with an explicit rig,
checked in Lean (@sec-lean). That the
lists are complete depends on the enumeration. A second program, written
separately and sharing no code with the first, reproduces both the sets of
ratios and the exact numbers of valid rigs in @tab-counts for $n <= 4$ in both
variants. For $n = 5$ completeness rests on the first program alone.

// ---------------------------------------------------------------- 4

= The strand-product bound <sec-bound>

For a rig, let $s_r$ be the number of sheaves, of any kind, that rope $r$ runs
over. The rope then consists of $s_r + 1$ straight _strands_, each joining two
bodies. Every sheave lies on exactly one rope, so $sum_r s_r = n$. Let $mu_r$ be
the number of strands of rope $r$ that have an end on the load or on a floating
pulley, and $nu_r$ the number that have an end on a floating pulley or in the
hand. Both are at most $s_r + 1$.

#theorem(name: [strand-product bound])[
  The ratio of a valid rig is a quotient $p \/ q$ of positive whole numbers with
  $p <= product_r mu_r$ and $q <= product_r nu_r$. In particular
  $ 1 / (product_r (s_r + 1)) <= "ratio" <= product_r (s_r + 1) . $
] <thm-bound>

Since $s + 1 <= 2^s$, with equality only for $s = 0$ and $s = 1$, the theorem has
the following consequences.

#env("Corollary")[
  Let $n >= 0$.
  + The largest ratio of a rig with $n$ pulleys is $2^n$, in both variants, and a
    rig that attains it has no rope over more than one sheave.
  + Every ratio of a rig with $n$ pulleys is at least $2^(-n)$, and in the
    general variant $2^(-n)$ is attained.
  + Every element of $cal(G)_n$ is a fraction $p \/ q$ with
    $1 <= p, q <= 2^n$. Hence $|cal(G)_n| <= 4^n$.
  + For $n >= 2$, a rig with a rope over two or more sheaves has ratio at most
    $3 dot 2^(n-2)$.
] <cor-ceiling>

The two extreme values are attained by chains. For $2^n$ with $n >= 1$ take pulleys
$Q_1, dots, Q_n$ from top to bottom, the lowest mounted on the load and the
others floating. The hand rope runs from the anchor under $Q_1$ and up to the
hand. For each $k < n$ a further rope is tied to the block of $Q_k$, runs under
$Q_(k+1)$ and up to the anchor. The tensions are $1, 2, dots, 2^(n-1)$, and the
last rope lifts the load with twice its tension, $2^n$. This is the first
classical system, and it is practical. For $2^(-n)$ with $n >= 1$ take floating pulleys $P_1, dots, P_n$
from bottom to top with the load above them. The hand pulls down on the block of
$P_1$, and for each $k$ a rope runs from the anchor under $P_k$ and up to the
block of $P_(k+1)$, the last one to the load. The tensions are
$1, 1\/2, dots, 2^(-n)$, and the load is pulled down with force $2^(-n)$. For $n = 0$ a single rope
from the load to the hand has ratio $1$.

For (iv), note that $s + 1 <= 3 dot 2^(s-2)$ for $s >= 2$. So if some rope has
$s_r >= 2$, the product $product_r (s_r + 1)$ is at most
$3 dot 2^(s_r - 2) dot product_(r' != r) 2^(s_(r')) = 3 dot 2^(n-2)$. Part (i)
settles Observation (i) of @sec-data, part (ii) the second half of Observation
(ii), and (iii) bounds the growth observed in @tab-counts. Applied to a rig with
a single rope, the theorem also gives the ratio $n + 1$ as the most that the
second classical system can reach.

== The strand graph

Let $G$ be the graph whose vertices are the anchor, the load, the floating
pulleys and the hand, and which has one edge for every strand, joining the two
bodies at its ends. A redirect counts as part of the anchor and a pulley on the
load as part of the load. Number the contacts of rope $r$ in order as
$b_0, b_1, dots, b_(s_r + 1)$, so that $b_0$ and $b_(s_r + 1)$ carry its ends and
the others its sheaves; its strands join $b_i$ to $b_(i+1)$.

Write $u_X$ for the velocity of body $X$, upward counted positive. The anchor has
$u = 0$, and we let the load rise with $u = 1$. A rope reverses direction at
each sheave, so its strands are alternately rising and falling, and it keeps its
length exactly when
$ sum_(i=0)^(s_r) (-1)^i (u_(b_i) - u_(b_(i+1))) = 0 . $ <eq-length>
There is one such equation for each of the $F + 1$ ropes, and the unknowns are
the velocities of the $F$ floating pulleys and of the hand.

#lemma(name: [velocities])[
  In a valid rig the equations @eq-length have exactly one solution, and the
  ratio equals $|u_h|$, the speed of the hand.
] <lem-work>

#proof[
  Let $beta_(r X)$ be the coefficient of $u_X$ in the equation of rope $r$. In
  @eq-length the velocity of the contact $b_i$ appears with coefficient $(-1)^i$
  if $b_i$ is an end of the rope and $2 (-1)^i$ if it is a sheave, so
  $beta_(r X)$ is the sum of these coefficients over the contacts of $r$ on $X$.
  Let $t_r > 0$ be the tension of rope $r$, and put $tau_r = t_r$ if the rope
  pulls $b_0$ upward and $tau_r = -t_r$ otherwise. By the alternation of pulls
  (@sec-model) the rope pulls $b_i$ upward with force $(-1)^i tau_r$ at an end
  and $2 (-1)^i tau_r$ at a sheave. Hence the upward force of rope $r$ on body
  $X$ is $tau_r beta_(r X)$. Equilibrium of a floating pulley $k$ therefore reads
  $sum_r tau_r beta_(r k) = 0$, and the net force on the load is
  $W = sum_r tau_r beta_(r ell)$, where $ell$ denotes the load. The hand is an
  end of the hand rope and touches no other rope, so its coefficient is $plus.minus 1$
  in that equation and $0$ in the others.

  Multiply the equation of rope $r$ by $tau_r$ and add. The floating pulleys
  drop out by equilibrium, and what remains is $W plus.minus tau_h u_h = 0$,
  where $tau_h$ belongs to the hand rope. Hence $|u_h| = |W| \/ t_h$, the ratio.

  For uniqueness, apply the same computation to a solution of the homogeneous
  equations, in which the load does not move: it gives $u_h = 0$. The velocities
  $u_k$ of the floating pulleys then satisfy $sum_k beta_(r k) u_k = 0$ for every
  rope $r$. The equilibrium equations determine the tensions up to scale, so the
  matrix $(beta_(r k))$, with $F + 1$ rows and $F$ columns, has rank $F$, and
  $u_k = 0$ for all $k$. As there are as many equations as unknowns, a solution
  exists and is unique.
]

== Proof of @thm-bound

Let $beta$ be the matrix of coefficients of @eq-length, with one row for each
rope and one column for each of the load, the floating pulleys and the hand; the
anchor needs no column because its velocity is $0$. For a column $c$ let
$Delta_c$ be the determinant of $beta$ with column $c$ removed. By @lem-work the
equations are uniquely solvable, so $Delta_ell != 0$, and by Cramer's rule
$ "ratio" = |u_h| = (|Delta_h|) / (|Delta_ell|) . $ <eq-cramer>

Let $e_X$ be the row vector with entry $1$ in the column of body $X$ and zeros
elsewhere, with $e_X = 0$ if $X$ is the anchor, and put
$epsilon(X, Y) = e_X - e_Y$. This vector is zero when $X = Y$. By @eq-length the row of rope $r$ is
$ sum_(i=0)^(s_r) (-1)^i epsilon(b_i, b_(i+1)) , $
a signed sum of one vector for each strand of the rope. A determinant is linear
in each of its rows. Expanding every row,
$ Delta_c = sum_sigma plus.minus det D^sigma_c , $ <eq-expand>
where $sigma$ runs over the ways of choosing one strand from each rope, and
$D^sigma_c$ is the square matrix whose rows are the vectors of the chosen
strands, with column $c$ removed.

Each row of $D^sigma_c$ has at most one entry $1$, at most one entry $-1$, and
zeros elsewhere; removing a column does not change this. The transpose of such a
matrix has at most one $1$ and one $-1$ in each column, and matrices of that kind
are totally unimodular #cite(<schrijver1986>): the determinant is $0$, $1$ or
$-1$. So every term of @eq-expand is $0$ or
$plus.minus 1$, and $|Delta_c|$ is at most the number of terms that do not
vanish.

A strand with both ends on the anchor or in the hand has the zero vector once
the column of the hand is removed, so a choice $sigma$ can contribute to
$Delta_h$ only if every chosen strand has an end on the load or on a floating
pulley. There are $product_r mu_r$ such choices. In the same way
$|Delta_ell| <= product_r nu_r$. Finally $Delta_h$ and $Delta_ell$ are whole
numbers, and neither is zero, the first because the ratio of a valid rig is not
zero. The theorem follows from @eq-cramer with $p = |Delta_h|$ and
$q = |Delta_ell|$. #h(1fr) $square$

The upper bound uses little about a rig. It needs only that the velocities are
determined, that is $Delta_ell != 0$; the proof of @lem-work goes through with
tensions of either sign. It does not use that tensions are positive or that
heights are consistent, and it applies to both variants alike. The lower bound
needs in addition that the force on the load is not zero.

== Spanning trees

The terms of @eq-expand have a combinatorial meaning. Colour each strand by its
rope, and call a set of strands _rainbow_ if it contains exactly one strand of
each rope. A square matrix of strand vectors, with the columns of the anchor and
of one further body $c$ removed, has determinant $plus.minus 1$ exactly when the
strands form a spanning tree of the graph obtained from $G$ by identifying $c$
with the anchor, and determinant $0$ otherwise #cite(<biggs1993>). Hence:

#env("Corollary")[
  Let $cal(T)_h$ be the set of rainbow sets of strands that form a spanning tree
  of $G$ once the hand is identified with the anchor, and $cal(T)_ell$ the same
  with the load in place of the hand. Then, for suitable signs
  $"sgn"(T) = plus.minus 1$,
  $ "ratio" = (|sum_(T in cal(T)_h) "sgn"(T)|) / (|sum_(T in cal(T)_ell) "sgn"(T)|) . $
] <cor-trees>

This is a counterpart, for pulleys, of Kirchhoff's description of the resistance
of an electrical network as a quotient of two counts of spanning trees. For the
left-hand rig of @fig-example, with its single rope, each of the three strands
alone is a spanning tree once the hand is identified with the anchor, while only
the strand from the load to the hand is one once the load is; the signs agree
and the ratio is $3 \/ 1$.

== Checks

Before we found the proof we tested the bound by computer, and the tests remain
a check on the argument. A second run of the enumeration confirmed that the
ratio is at most $product_r mu_r$ and lies between $1 \/ product_r (s_r + 1)$
and $product_r (s_r + 1)$ on every valid rig: all 1,144,168 general rigs with at
most four pulleys and all 18,884,194 practical rigs with at most five. For every one of these rigs it also
computed the speed of the hand from @eq-length and the ratio from forces, and
they agreed, as @lem-work asserts. A separate script verified @eq-cramer,
the bounds $|Delta_h| <= product_r mu_r$ and $|Delta_ell| <= product_r nu_r$,
and @cor-trees on the 958 example rigs of our tables, checking each of the
17,225 terms of @eq-expand individually. Finally, in keeping with the remark
after the proof, the upper bound also held for all 341,498 arrangements of at
most three pulleys that remain when tensions need only be nonzero, not
positive, and heights need not be consistent.

// ---------------------------------------------------------------- 5

= The gap <sec-gap>

Throughout this section rigs are practical and $n >= 2$.

#theorem(name: [gap])[
  The ratio of a valid practical rig with $n >= 2$ pulleys is $2^n$, or
  $2^n - 1$, or at most $3 dot 2^(n-2)$.
] <thm-gap>

All three possibilities occur. The first and third classical systems have
ratios $2^n$ and $2^n - 1$. The value $3 dot 2^(n-2)$ is attained by the
left-hand rig of @fig-example when its hand end, instead of being held, is tied
to the block of the lowest pulley, the one farthest from the hand, of a chain of
$n - 2$ floating pulleys of the first system. A rig with fewer than $n$ pulleys has ratio at most $2^(n-1)$ by @cor-ceiling.
So the theorem describes the top of $cal(P)_n$ completely: it contains
$3 dot 2^(n-2)$, then nothing until $2^n - 1$ and $2^n$. For $n = 2$ the chain
is empty and $3 dot 2^(n-2) = 2^n - 1 = 3$.

#definition(name: [unit rigs])[
  A _unit rig_ is a rig in which no rope runs over more than one sheave.
]

By @cor-ceiling (iv), a rig that is not a unit rig has ratio at most
$3 dot 2^(n-2)$. So @thm-gap follows from the next result, which is sharper for
unit rigs.

#theorem[
  The ratio of a valid practical unit rig with $n >= 2$ pulleys is $2^n$, or
  $2^n - 1$, or at most $2^(n-1)$. In the first case the rig is a chain of the
  first kind and in the second a chain of the third kind, as described after
  @lem-chain.
] <thm-unit>

The rest of this section proves @thm-unit.

== A unit rig is a system of averages

Write $u_X$ for the velocity of body $X$, so that $u = 0$ at the anchor and
$u = 1$ at the load. By @eq-length, a rope over one sheave on body $X$, with
ends on bodies $A$ and $B$, imposes
$ u_X = (u_A + u_B) / 2 , $ <eq-average>
and a rope with no sheave between $A$ and $B$ imposes $u_A = u_B$.

In a unit rig with $F$ floating pulleys the sheaves of the floating pulleys lie
on $F$ different ropes; write $rho_k$ for the rope over pulley $k$. One rope,
which we call $E$, is left over. Either $E$ has no sheave, and $n = F$, or it
has one sheave, on the load or on a redirect, and $n = F + 1$.

By @eq-average the velocity of each floating pulley is the average of the
velocities of the two bodies to which its rope is tied. This is the equation of
a random walk: from pulley $k$, step to either end of $rho_k$ with probability
$1\/2$, and stop on reaching the anchor, the load or the hand. In a valid rig the
walk stops with probability $1$. Otherwise there would be a set $S$ of floating
pulleys all of whose ropes are tied within $S$. The averaging equations of these
pulleys would involve only the velocities in $S$ and would be satisfied by every
constant, so they would be linearly dependent, contradicting the uniqueness in
@lem-work. If the hand moves with velocity $v$, then
$ u_k = p_k + q_k v , $
where $p_k$ and $q_k$ are the probabilities that the walk from $k$ stops at the
load and at the hand. We put $(p, q) = (0, 0)$ at the anchor and $(1, 0)$ at the
load. The equation of $E$ then determines $v$, and the ratio is $|v|$.

We use one fact about these probabilities. If the hand can be reached from $k$
along a route that passes through $d$ pulleys, counting $k$ itself, then
$q_k >= 2^(-d)$; and the shortest such route has $d <= F$. Since $v$ is a
quotient of sums and differences of such probabilities, ratios such as $5\/3$
arise whose denominators are not powers of two.

== Types and signed tensions

Call a floating pulley _up-type_ if its rope passes under it, so that both
strands rise from it, and _down-type_ if its rope passes over it. The ends of an
up-type pulley's rope are at the anchor, on higher pulleys, or in a hand that
pulls up; those of a down-type pulley's rope are on the load, on lower pulleys,
or in a hand that pulls down.

Let $tilde(a)_k$ be the tension of $rho_k$, counted positive if pulley $k$ is
up-type and negative if it is down-type. With upward forces positive, the sheave
pulls pulley $k$ with force $2 tilde(a)_k$, and $rho_m$ pulls each body to which
it is tied with force $- tilde(a)_m$. Equilibrium of pulley $k$ therefore reads
$ 2 tilde(a)_k = sum_(m : rho_m "tied to" k) tilde(a)_m - e_k , $ <eq-balance>
where $e_k$ is the total upward pull of $E$ on pulley $k$, and a rope with both
ends on $k$ is counted twice in the sum.

#lemma(name: [chain lemma])[
  Suppose the floating pulleys of a valid practical unit rig can be listed
  $j_1, dots, j_F$ so that
  + the rope of $j_k$ is tied to $j_(k+1)$ for $k < F$, and the rope of $j_F$
    ends in the hand;
  + the other end of each of these ropes is at the anchor, on the load, or on a
    pulley earlier in the list;
  + $E$ pulls on no floating pulley other than $j_1$.
  Then no rope is tied to an earlier pulley, and all the pulleys have the same
  type: up-type if $E$ pulls $j_1$ down, and down-type if $E$ pulls it up.
] <lem-chain>

#proof[
  Write $tilde(a)_k$ for the signed tension at $j_k$, and say that $j_k$ has
  _sign_ $+$ or $-$ accordingly. The ends of a pulley's rope lie above it if its
  sign is $+$ and below it if its sign is $-$.

  Suppose some rope is tied to an earlier pulley, and let $m$ be the largest
  index for which the rope of $j_m$ is tied to an earlier pulley, say $j_i$ with
  $i < m$. No pulley after $j_m$ is tied back and $m >= 2$, so @eq-balance at
  $j_m$ reads $2 tilde(a)_m = tilde(a)_(m-1)$. Let $s$ be the common sign of
  $j_(m-1)$ and $j_m$.

  Since $j_m$ has sign $s$ and its rope is tied to $j_i$, the pulley $j_i$ lies
  on the $s$ side of $j_m$. On the other hand each step from $j_k$ to $j_(k+1)$
  moves to the side given by the sign of $j_k$. So the steps from $j_i$ to $j_m$
  move to the $-s$ side in total, although the last of them moves to the $s$
  side. Hence $i <= m - 2$, and some $k$ with $i <= k <= m - 2$ has sign $-s$.
  Take the largest such $k$. Then $j_(k+1), dots, j_m$ all have sign $s$.

  At $j_(k+1)$, on which $E$ does not pull, @eq-balance reads
  $2 tilde(a)_(k+1) = tilde(a)_k + c$, where $c$ is the sum of the signed
  tensions of the later ropes tied to $j_(k+1)$. The left side has sign $s$ and
  $tilde(a)_k$ has sign $-s$, so some later pulley $j_(m')$ of sign $s$ is tied
  to $j_(k+1)$. It is not $j_m$, whose rope is tied to $j_i$, so
  $k + 1 < m' < m$. Every step from $j_(k+1)$ to $j_(m')$ moves to the $s$ side,
  so $j_(m')$ lies on the $s$ side of $j_(k+1)$. But $j_(m')$ has sign $s$ and
  its rope is tied to $j_(k+1)$, so $j_(k+1)$ lies on the $s$ side of $j_(m')$.
  This is a contradiction.

  Hence no rope is tied back. Now @eq-balance gives
  $2 tilde(a)_k = tilde(a)_(k-1)$ for $k >= 2$ and $2 tilde(a)_1 = - e_1$, so
  all the signs agree with that of $-e_1$.
]

Under the hypotheses of @lem-chain there are thus two possibilities. If the
pulleys are up-type, the second end of every rope is at the anchor, and the walk
from $j_1$ has $q = 2^(-F)$ and $p = 0$. We call this a _chain of the first
kind_: each pulley hangs in a rope that runs from the anchor to the block of the
next, as in the first classical system. If the pulleys are down-type, every
second end is on the load, and $q = 2^(-F)$, $p = 1 - 2^(-F)$. This is a _chain
of the third kind_: each rope runs from the load over a pulley to the block of
the next, as in the third classical system. In both kinds we require in
addition that $E$ has one end on the first pulley $j_1$ and joins it to the load
or to the anchor in one of the ways (a) to (d) of @tab-cases below. The
hypotheses of @lem-chain also allow both ends of $E$ to be on $j_1$; such rigs
have ratio at most $2^(n-1)$ and play no part in what follows.

== Proof of @thm-unit

#step[The hand is on $E$.] Then the rope of every floating pulley is tied to the
anchor, the load or other floating pulleys, so every $u_k$ lies in $[0, 1]$.
Either the hand rope is tied to a body, and $v = u$, or it passes under a pulley
on the load, and $v = 2 - u$; a redirect next to the hand is excluded
(@sec-model). In both cases the ratio is at most $2 <= 2^(n-1)$.

#step[The hand is on the rope of a floating pulley.] Under the practical rules
$E$ has one of the five forms of @tab-cases.

#figure(
  table(
    columns: 4,
    align: (left + horizon, center + horizon, center + horizon, center + horizon),
    stroke: none,
    inset: (x: 0.8em, y: 0.55em),
    table.hline(stroke: 0.8pt),
    table.header[The rope $E$][equation][$v$][$F$],
    table.hline(stroke: 0.4pt),
    [(a) under a pulley on the load, ends $A$, $B$ above it], [$u_A + u_B = 2$],
    [$display((2 - p_A - p_B) / (q_A + q_B))$], [$n - 1$],
    [(b) over a redirect, ends $A$, $B$ below it], [$u_A + u_B = 0$],
    [$display(-(p_A + p_B) / (q_A + q_B))$], [$n - 1$],
    [(c) from a pulley $A$ up to the anchor], [$u_A = 0$], [$display(-p_A / q_A)$], [$n$],
    [(d) from the load up to a pulley $B$], [$u_B = 1$], [$display((1 - p_B) / q_B)$], [$n$],
    [(e) from a pulley $A$ up to a pulley $B$], [$u_A = u_B$],
    [$display((p_A - p_B) / (q_B - q_A))$], [$n$],
    table.hline(stroke: 0.8pt),
  ),
  caption: [The leftover rope $E$ of a practical unit rig whose hand is on the
    rope of a floating pulley. In (a) an end of $E$ may be at the anchor, and in
    (b) on the load, with $(p, q)$ as defined above; the two ends may also be on
    the same pulley. A rope from the load straight to the anchor is not
    possible, as its tension would be undetermined.],
) <tab-cases>

In every row the denominator of $v$ is different from zero. Otherwise the
equation of $E$ would not determine $v$, against @lem-work.

#step[Cases (a) to (d).] The numerator of $v$ is at most $2$, $2$, $1$, $1$ in
absolute value, and every positive $q$ is at least $2^(-F)$. Suppose that
$|v| > 2^(n-1)$. Then the denominator is less than
$2 dot 2^(-F)$. Each end of $E$ with $q > 0$ contributes at least $2^(-F)$ to
it, so exactly one end of $E$, say $A$, has $q_A > 0$, and
$q_A < 2 dot 2^(-F)$. The shortest route from $A$ to the hand therefore passes
through all $F$ pulleys, as a shorter route would give
$q_A >= 2 dot 2^(-F)$. List the pulleys $j_1 = A, dots, j_F$ along this route.
Only the rope of $j_F$ ends in the hand, no rope is tied to a pulley later in
the list than the next one, and no rope has both ends on the next one: the first
two would give a route through fewer pulleys, and the third would give
$q_A >= 2 dot 2^(-F)$. The other end of $E$ is not on a floating pulley, because
every floating pulley is on the route and has $q > 0$. These are the hypotheses
of @lem-chain.

In cases (a) and (d) the rope $E$ pulls $j_1$ down, so the rig is a chain of the
first kind, and the formulas give $v = 2^n$. In cases (b) and (c) it pulls $j_1$
up, the rig is a chain of the third kind, and $|v| = 2^n - 1$.

#step[Case (e).] Here $E$ pulls $A$ up and $B$ down, and $A$ is below $B$; in
particular $F >= 2$. Fix an assignment of heights consistent with the strands,
and let $Z$ be a highest floating pulley. The rope of a down-type pulley cannot
be tied to $Z$, which would then lie below that pulley. So the ropes tied to $Z$
come from lower up-type pulleys, or from $E$ if $Z = B$, and all of them pull
$Z$ down. At least one rope is tied to $Z$, since the pull of its sheave must be
balanced. Hence $Z$ is up-type, and the ends of its rope are at the anchor or in
the hand. In the same way a lowest pulley $Y$
is down-type, and the ends of its rope are on the load or in the hand. There is
only one hand, so either both ends of the rope of $Z$ are at the anchor, or both
ends of the rope of $Y$ are on the load.

In the first case $Z$ does not move. Remove $Z$ and its rope, and tie to the
anchor every rope end that was tied to $Z$. In the second case $Y$ moves with
the load. Remove $Y$ and its rope, and tie to the load every rope end that was
tied to $Y$. We claim that the result is a valid practical unit rig with $n - 1$
pulleys and the same ratio. The rope ends that are moved all rose to $Z$, so
they may be tied to an overhead anchor; or they all lifted $Y$, so they now lift
the load. The tensions of the remaining ropes still balance every remaining
pulley. They are still unique up to scale, because the tension of the removed
rope occurs only in the equation of the removed pulley, so every solution of the
smaller system extends to exactly one solution of the original one. Finally the
force on the load is unchanged: nothing on the load changes when $Z$ is removed,
and when $Y$ is removed its rope no longer pulls the load with twice its
tension, but the ends that were tied to $Y$ now do, and by equilibrium of $Y$
their tensions add up to the same amount. Heights stay consistent, because
every strand of the new rig between two floating pulleys is a strand of the old
one. The removed rope is not the hand rope, since both its ends are at the
anchor or both on the load. No excluded arrangement appears, since the ropes
that are retied run over no redirect.

By @cor-ceiling a rig with $n - 1$ pulleys has ratio at most $2^(n-1)$, which
completes the proof. #h(1fr) $square$

Each step of this proof was compared with the enumeration, by the script
`scripts/check_unit_rigs.py`. Among the 182,354
practical unit rigs with at most five pulleys, solving the averaging equations
reproduces the ratio in every case; the 370 rigs whose ratio exceeds $2^(n-1)$
for their number of pulleys $n >= 2$ have ratio $2^n$ or $2^n - 1$ and are chains
of the first and third kinds; and each of the 34,120 rigs of case (e) has a
removable pulley and ratio at most $2^(n-1)$. No rig with a rope over two or more sheaves has ratio
greater than $3 dot 2^(n-2)$ for $n <= 5$.

// ---------------------------------------------------------------- 6

= Formalisation <sec-lean>

The model is defined in Lean 4 #cite(<lean4>) in the file
`PulleyNumbers/Model.lean` of #repo. A rig is a list of ropes, and a rope is a
list of tokens for rope ends, sheaves and redirects. A function `certifies`
checks by computation that a rig is well formed and uses at most $n$ pulleys;
that it obeys the direction rules of the chosen variant; that given heights are
consistent with its strands; that given whole-number tensions are positive and
balance every floating pulley; that these tensions are unique up to scale, by a
determinant; and that the rig has a given ratio. The proposition
`Achievable v n num den` states that some rig with at most `n` pulleys in variant
`v` passes this check with ratio `num/den`.

*Certificates.* For each of the 958 entries of our tables with $n >= 1$, that is
for each variant, each $n <= 5$ and each ratio, a theorem of this form is proved
by evaluating `certifies` on an explicit rig inside Lean's kernel. The rigs come
from the enumeration. The tensions and heights are produced by a script that
need not be trusted, since Lean checks them.

*The bound.* @thm-bound is proved in Lean for every rig and every $n$, in the
form used for @cor-ceiling:
#block(inset: (left: 1.2em, y: 0.1em))[
  #set text(size: 9.4pt)
  ```lean
  theorem certifies_strand_quotient (h : certifies v r n ts hs num den = true) :
      ∃ p q : ℕ, 0 < p ∧ p ≤ r.strandProduct ∧ 0 < q ∧ q ≤ r.strandProduct
        ∧ num * q = den * p
  theorem Achievable.quotient (h : Achievable v n num den) :
      ∃ p q : ℕ, 0 < p ∧ p ≤ 2 ^ n ∧ 0 < q ∧ q ≤ 2 ^ n ∧ num * q = den * p
  theorem Achievable.le_two_pow (h : Achievable v n num den) : num ≤ 2 ^ n * den
  theorem Achievable.two_pow_ge (h : Achievable v n num den) : den ≤ 2 ^ n * num
  theorem certifies_le_of_long_rope (h : certifies v r n ts hs num den = true)
      (hl : ∃ rope ∈ r.ropes, 2 ≤ (rope.filter Tok.isMid).length) :
      4 * num ≤ 3 * 2 ^ n * den
  ```
]
Here `r.strandProduct` is $product_r (s_r + 1)$, and the last theorem is part
(iv) of @cor-ceiling, multiplied by $4$ to avoid subtraction. The formal proof follows
@sec-bound with one change: it works with forces throughout and never
introduces velocities. The forces of the ropes on the load and on the floating
pulleys form a square matrix $M$ with one row for each rope. Equilibrium says
that the tensions, as a row vector, send $M$ to $(W, 0, dots, 0)$. Multiplying by
the adjugate of $M$ gives $det M dot t_h = W dot D$, where $D$ is the determinant
that `certifies` requires to be nonzero. The ratio is therefore
$|det M| \/ |D|$, and both determinants are bounded as in @sec-bound: a row is a
sum of strand vectors, the determinant is additive in each row, and a matrix
whose rows are strand vectors has determinant $0$, $1$ or $-1$. The file
`Strands.lean` derives the facts about ropes from the definition of `certifies`
in core Lean, and `Bound.lean` does the linear algebra with the Mathlib library
#cite(<mathlib2020>). Together with the certificates this gives, for
$1 <= n <= 5$, formal proofs that the largest ratio is exactly $2^n$ in both
variants and that the smallest general ratio is exactly $2^(-n)$.

Three further statements about all rigs are proved: the sets of ratios increase
with $n$; a ratio does not depend on how the fraction is written; and every
practical rig is a general rig. All proofs use only the three standard axioms
of Lean.

*What is not formalised.* The sharper bounds with $mu_r$ and $nu_r$,
@cor-trees, the chains that attain $2^n$ and $2^(-n)$ for $n > 5$, and
@thm-gap have proofs only on paper. That no ratio is missing from our lists is
computed, not proved. The Lean definition and the enumeration programs are
separate encodings of @sec-model. They agree on every example, but we have not
proved them equivalent.

// ---------------------------------------------------------------- 7

= Status and open problems <sec-open>

#figure(
  table(
    columns: (auto, auto),
    align: (left, left),
    stroke: none,
    inset: (x: 0.9em, y: 0.42em),
    table.hline(stroke: 0.8pt),
    table.header[Statement][Status],
    table.hline(stroke: 0.4pt),
    [Each listed ratio is attainable], [proved in Lean],
    [The lists are complete, $n <= 4$], [computed; two independent programs agree],
    [The lists are complete, $n = 5$], [computed by one program],
    [Strand-product bound with $product_r (s_r + 1)$; @cor-ceiling as inequalities], [proved in Lean],
    [Strand-product bound with $mu_r$ and $nu_r$], [proved on paper (@thm-bound)],
    [$2^n$ and $2^(-n)$ are attained], [Lean for $n <= 5$; on paper for all $n$],
    [Spanning-tree formula for the ratio], [proved on paper (@cor-trees)],
    [Gap for practical rigs], [proved on paper (@thm-gap)],
    [Observations (iv) and (v), and the whole numbers in (ii) and (iii), for all $n$], [open],
    table.hline(stroke: 0.8pt),
  ),
  caption: [What is proved, what is computed and what is open.],
) <tab-status>

The bound is checked in Lean. The other proofs have not been checked by a proof
assistant, and no proof has been checked by a human reader. The following
problems seem to us the natural next steps.

+ _The sets themselves._ Describe $cal(P)_n$ and $cal(G)_n$. By @cor-ceiling
  their elements are fractions with numerator and denominator at most $2^n$;
  which of these occur?
+ _All rationals._ Is every positive rational number a pulley number of some
  order? If so, the least such order measures the complexity of a rational
  number, in the manner of addition chains for whole numbers, and by
  @cor-ceiling it is at least the logarithm to base $2$ of the larger of its
  numerator and denominator.
+ _The fine structure._ Is every whole number up to $2^n$ in $cal(G)_n$? Is the
  smallest element of $cal(P)_n$ equal to $1 \/ (3 dot 2^(n-2) - 1)$, and which
  whole numbers lie in $cal(P)_n$? Is $cal(P)_n$ ever closed under taking
  reciprocals (Observations (ii) to (v) of @sec-data)?
+ _Growth._ How fast do $|cal(P)_n|$ and $|cal(G)_n|$ grow? @cor-ceiling gives
  $|cal(G)_n| <= 4^n$, and for $2 <= n <= 5$ each count is between $3$ and $4$
  times the one before.
+ _Other models._ How do the sets change if ropes may be tied to other ropes, as
  rope grabs allow in practice? The proof of @thm-bound applies to any
  arrangement whose velocities are determined, with a rope cut into separate
  pieces at each grab, so the bound $2^n$ should survive. The product over whole
  ropes does not: a single rope with a grab can reach ratio $6$ with three sheaves. And
  which rig of a given ratio loses least if each sheave takes a fixed fraction
  of the tension as friction?
+ _Formal proof._ Formalise @thm-gap in Lean, and the chains that attain $2^n$
  and $2^(-n)$ for every $n$.

The equilibrium equations say that tension is a flow from the load to the anchor
and the hand, in which all strands of one rope carry the same amount. Flows with
equality constraints of this kind have been studied in optimisation
#cite(<meyers2009>). We do not know whether that work bears on these problems.

#v(0.8em)
#line(length: 100%, stroke: 0.4pt + muted.lighten(40%))
#text(size: 9.3pt)[
  *Statement on the use of AI.* The model, the enumeration, the conjectures, the
  proofs, the Lean formalisation and the first draft of this note were produced
  with an AI system (Claude, by Anthropic) working under the author's direction.
  The proofs of the bound and of an earlier version of the gap were read
  critically by further instances of the same AI system, whose corrections are
  incorporated. The
  strand-product bound is checked in Lean. The proof of the gap is not, and no
  proof in this note has been checked by a human reader. The author takes responsibility for the contents.

  © 2026 Allen Sarkisyan. This note is licensed under CC BY 4.0.
]

#bibliography("refs.yml", title: "References", style: "apa")
