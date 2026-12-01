# The gap below 2^n

> The gap is now a theorem for all practical rigs, since the strand-product bound
> it depended on has been proved (Section 4 of the paper).
> The current version of this proof is Section 5 of `paper/pulley-numbers.pdf`.
> After an independent read, the paper differs from this note in four ways:
> the theorem for unit rigs is stated with the stronger threshold 2^(*n*−1) in
> place of 3·2^(*n*−2), which also covers *n* = 2; the link between forces and
> velocities is proved as a lemma; the model's direction rules are spelled out;
> and the reduction in the last case is justified step by step.

Everything here is about the **practical** variant: anchors overhead, every rope
lifting. Let *n* ≥ 2 be the number of pulleys.

**Gap statement.** The ratio of a rig is 2^*n*, or 2^*n* − 1, or at most 3·2^(*n*−2).
Nothing lies strictly between 3·2^(*n*−2) and 2^*n* − 1.

## Status

| Part | Status |
|---|---|
| Gap for rigs in which no rope runs over more than one sheave ("unit rigs") | Proved below, on paper. |
| Gap for all other rigs | Follows from the strand-product conjecture (`upper-bound.md`), which is proved only for triangular rigs. |
| Gap for all rigs with *n* ≤ 5 | True by exhaustive enumeration. |
| Lean | None of this is formalised. |

So the gap is **reduced to** the strand-product conjecture; it is not proved outright.

## Step 1. Only unit rigs can be above 3·2^(*n*−2)

Let *s_r* be the number of sheaves on rope *r*; the *s_r* add up to *n*. If every
*s_r* is 0 or 1, the strand product ∏(*s_r* + 1) is 2^*n*. Otherwise some rope has
*s_r* ≥ 2, and the product is largest when one rope has two sheaves and all the
others have one, giving 3·2^(*n*−2). (Two ropes with two sheaves give
9·2^(*n*−4); one rope with three gives 4·2^(*n*−3). Both are smaller.)

So **if** the ratio never exceeds the strand product, every rig with ratio above
3·2^(*n*−2) is a unit rig. This is the only place the conjecture is used.

## Step 2. A unit rig is a system of averages

Move the load at velocity 1 and keep the ceiling at 0. Write *u_X* for the
velocity of body *X*. A rope over one sheave on body *X* with ends on bodies *A*
and *B* keeps its length exactly when

    u_X = (u_A + u_B) / 2 .

A rope with no sheave between *A* and *B* forces *u_A* = *u_B*.

In a unit rig with *F* floating pulleys there are *F* + 1 ropes, and each
floating pulley's sheave is on a different rope. Call the rope over pulley *k*
ρ_*k*. One rope is left over; call it *E*. It has no sheave (then *n* = *F*), or
one sheave on the load or one fixed redirect (then *n* = *F* + 1).

So each floating pulley's velocity is the average of the velocities of the two
bodies its rope is tied to. Read as a random walk: from pulley *k*, step to
either end of ρ_*k* with probability 1/2, stopping at the ceiling, the load or
the hand. If the hand moves at velocity *v*, then

    u_k = p_k + q_k · v ,

where *p_k* and *q_k* are the probabilities that the walk from *k* stops at the
load and at the hand. The rope *E* gives one more equation, which fixes *v*. The
ratio of the rig is |*v*|.

Two facts about *q*: if the hand can be reached from *k* through *d* pulleys
(counting *k*), then *q_k* ≥ 2^(−*d*); and *d* ≤ *F*.

This explains the fractional ratios: denominators such as 3 and 7 come from
walks that can return to where they started.

## Step 3. Directions and tensions in a practical unit rig

Call a floating pulley **up-type** if its rope passes under it (both strands go
up) and **down-type** if its rope passes over it (both strands go down).

- An up-type pulley's rope ends are above it: at the ceiling, on a higher
  pulley, or in a hand pulling up.
- A down-type pulley's rope ends are below it: on the load, on a lower pulley,
  or in a hand pulling down.

Give pulley *k* the signed tension ã_*k*: the tension of ρ_*k*, positive for
up-type and negative for down-type. The sheave pulls the pulley with force 2ã_*k*
(up positive), and ρ_*m* pulls each body it is tied to with force −ã_*m*.
Balance at pulley *k* reads

    2·ã_k = (sum of ã_m over rope ends of ρ_m tied to k) − (upward pull of E on k).      (★)

## Step 4. The chain lemma

**Setting.** A practical unit rig whose floating pulleys can be listed
*j*₁, …, *j_F* so that ρ of *j_k* is tied to *j*_(*k*+1) for *k* < *F*, the rope of
*j_F* ends in the hand, the other end of each ρ is at the ceiling, on the load,
or on an *earlier* pulley of the list, and *E* pulls on no floating pulley
except *j*₁.

**Lemma.** In this setting no rope is tied to an earlier pulley. All pulleys have
the same type: up-type if *E* pulls *j*₁ down, down-type if *E* pulls it up.

*Proof.* Suppose some rope is tied back, and let *m* be the largest index such
that ρ of *j_m* is tied to an earlier pulley *j_i*.

1. No pulley after *j_m* is tied back, so the only rope end on *j_m* is that of
   *j*_(*m*−1), and *E* does not pull on *j_m* because *m* ≥ 2. By (★),
   2ã_*m* = ã_(*m*−1). Let *s* be their common sign.
2. A pulley's rope ends lie above it if its sign is + and below if −. So
   *j_i* lies on the *s* side of *j_m*, while each step *j_k* → *j*_(*k*+1) moves to
   the side given by the sign of ã_*k*. Going from *j_i* to *j_m* therefore moves
   to the −*s* side overall, although the last step moves to the *s* side. Hence
   *i* ≤ *m* − 2 and some *k* with *i* ≤ *k* ≤ *m* − 2 has sign −*s*. Take the
   largest such *k*; then *j*_(*k*+1), …, *j_m* all have sign *s*.
3. By (★) at *j*_(*k*+1), where *E* again does not pull: 2ã_(*k*+1) = ã_*k* +
   (signed tensions of later ropes tied back to *j*_(*k*+1)). The left side has sign *s* and ã_*k* has sign −*s*, so some
   later pulley *j*_(*m′*) with sign *s* is tied back to *j*_(*k*+1). It is not *j_m*,
   whose rope is tied to *j_i*, so *k* + 1 < *m′* < *m*.
4. Every step from *j*_(*k*+1) to *j*_(*m′*) moves to the *s* side, so *j*_(*m′*) is
   on the *s* side of *j*_(*k*+1). But *j*_(*m′*) has sign *s* and is tied to
   *j*_(*k*+1), which must then be on the *s* side of *j*_(*m′*). Contradiction.

So nothing is tied back. Then (★) gives 2ã_*k* = ã_(*k*−1) for *k* ≥ 2, and
2ã_₁ = −(upward pull of *E* on *j*₁), so all signs agree with that of ã_₁. ∎

Consequently, in this setting the rig is one of two classical systems:

- all up-type, every second end at the ceiling: *q* = 2^(−*F*), *p* = 0 at *j*₁
  (the **first system**);
- all down-type, every second end on the load: *q* = 2^(−*F*), *p* = 1 − 2^(−*F*)
  at *j*₁ (the **third system**).

## Step 5. The cases

**Hand on the leftover rope *E*.** Then every floating pulley averages over
ceiling, load and other pulleys only, so all velocities are between 0 and 1. The
hand is tied to a body (*v* = *u*) or its rope passes under a pulley on the load
(*v* = 2 − *u*). The ratio is at most 2 ≤ 3·2^(*n*−2).

**Hand on the rope of a floating pulley.** Then *E* is one of the following, and
in each case "above the threshold" means |*v*| > 3·2^(*n*−2).

| *E* | Equation | Formula for *v* | *F* |
|---|---|---|---|
| under a pulley on the load, ends *A*, *B* above | *u_A* + *u_B* = 2 | (2 − *p_A* − *p_B*) / (*q_A* + *q_B*) | *n* − 1 |
| over a fixed redirect, ends *A*, *B* below | *u_A* + *u_B* = 0 | −(*p_A* + *p_B*) / (*q_A* + *q_B*) | *n* − 1 |
| straight from pulley *A* up to the ceiling | *u_A* = 0 | −*p_A* / *q_A* | *n* |
| straight from the load up to pulley *B* | *u_B* = 1 | (1 − *p_B*) / *q_B* | *n* |
| straight from pulley *A* up to pulley *B* | *u_A* = *u_B* | (*p_A* − *p_B*) / (*q_B* − *q_A*) | *n* |

*First four rows.* The numerator is at most 2, 2, 1, 1 respectively, so above
the threshold the denominator is below (4/3)·2^(−*F*). Each positive *q* is at
least 2^(−*F*), so only one end, say *A*, has *q* > 0, and the shortest route from
*A* to the hand passes through all *F* pulleys (a shorter route would give
*q_A* ≥ 2·2^(−*F*)). List the pulleys along that route. No rope can be tied to a
later pulley or have both ends on the next one, since either would shorten the
route or double *q_A*. The other end of *E* cannot be on a floating pulley,
since every floating pulley is on the route and has *q* > 0. This is exactly
the setting of the chain lemma, which leaves only the first system (rows 1
and 4, *v* = 2^*n*) or the third system (rows 2 and 3, |*v*| = 2^*n* − 1).

*Fifth row.* Here *E* pulls *A* up and *B* down, and *A* is below *B*. Look at the
highest floating pulley *Z*. A down-type pulley's rope cannot be tied to *Z*,
since *Z* would have to be below it. So ropes tied to *Z* come from lower up-type
pulleys or from *E* at *B*, and all of these pull down. Hence *Z* is up-type and its rope ends
are at the ceiling or in the hand. Likewise the lowest pulley *Y* is down-type
with rope ends on the load or in the hand. There is one hand, so either both
ends of *Z*'s rope are at the ceiling or both ends of *Y*'s rope are on the load.

- In the first case *Z* does not move. Remove it and its rope, and tie every
  rope that was tied to *Z* to the ceiling instead.
- In the second case *Y* moves with the load. Remove it and its rope, and tie
  every rope that was tied to *Y* to the load instead.

Either way the result is a valid practical unit rig with *n* − 1 pulleys, the
same tensions and the same ratio. Unit rigs with *m* pulleys have ratio at most
2^*m* (rows 1–4 by the formulas above, row 5 by this reduction and induction on
*m*). So the ratio is at most 2^(*n*−1) ≤ 3·2^(*n*−2). ∎

## Checks against the enumeration

For every practical rig with up to five pulleys (182,354 unit rigs, checked by a
separate script that solves the averaging equations directly):

- no rig with a rope over two or more sheaves is above the threshold;
- the averaging equations reproduce the enumerator's ratio for every unit rig;
- the 367 unit rigs above the threshold for their number of pulleys are exactly
  the first and third systems (one structure each per case, up to renumbering
  the pulleys);
- each of the 34,120 "pulley straight up to pulley" rigs has a removable pulley,
  and the largest ratio among them is 2, 4, 8, 16 for *n* = 2, 3, 4, 5, which is
  2^(*n*−1);
- hand-on-*E* rigs never exceed 2.

## What would finish the proof

Proving the strand-product bound for rigs with a rope over two or more sheaves.
For the gap alone a weaker statement would do: such a rig has ratio at most
3·2^(*n*−2).
