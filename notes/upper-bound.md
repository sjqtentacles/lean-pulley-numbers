# How large can the ratio be?

> Superseded. The strand-product bound is now proved for all rigs, by a
> different argument (determinants expanded over one strand per rope, and total
> unimodularity of incidence matrices). See Section 4 of
> `paper/pulley-numbers.pdf`. What follows is the earlier partial proof for
> triangular rigs and the computer evidence, kept for the record.

Status: a proof on paper for one class of rigs, a conjecture for all rigs, and a
computer check of the conjecture for up to four pulleys. None of this is in Lean.

## Statement

For a rig, let *s_r* be the number of sheaves that rope *r* runs over, counting
floating pulleys, pulleys on the load and fixed redirects alike. A rope with
*s_r* sheaves has *s_r* + 1 straight strands.

**Conjecture (strand-product bound).** Every valid rig satisfies

    ratio  ≤  ∏_r (s_r + 1).

Each pulley's sheave lies on exactly one rope, so ∑ *s_r* = *n*, the number of
pulleys. Since *s* + 1 ≤ 2^*s*, the conjecture implies

    ratio  ≤  2^n,

with equality only when every rope runs over at most one sheave. The classical
"first system" (a chain of single movable pulleys) is such a rig, so 2^*n* is
attained.

### Three stronger statements, also only conjectured

- **Moving-strand product.** Count only the strands of each rope that have an end
  on the load or on a floating pulley; call that *μ_r*. Then
  ratio ≤ ∏ max(1, *μ_r*). A strand from a fixed redirect to the hand, or between
  two fixed points, does not count. This is never larger than the strand product.
- **Two-sided.** ratio ≥ 1 / ∏ (*s_r* + 1). A rig cannot lose more than it could gain.
- **Velocity hull.** With the anchor at velocity 0 and the load at velocity 1, the
  velocities of all floating pulleys lie in an interval containing 0 and 1 of
  length at most the product of (*s_r* + 1) over the ropes other than the hand
  rope. Together with the lemma below this implies the strand-product bound, so
  it is the natural statement to prove by induction.

## Evidence

`enumerator/pulley_bound.c` checks all four statements on every valid rig. It
also checks, for every rig, that the hand speed computed from rope lengths
equals the ratio computed from forces, which is the step the proof below relies
on.

| pulleys ≤ | general rigs | practical rigs | violations of any of the four | speed ≠ force ratio |
|---|---|---|---|---|
| 1 | 16 | 5 | 0 | 0 |
| 2 | 274 | 59 | 0 | 0 |
| 3 | 12,772 | 1,985 | 0 | 0 |
| 4 | 1,144,168 | 144,769 | 0 | 0 |
| 5 | not run | 18,884,194 | 0 | 0 |

At four pulleys 4,676 general rigs meet the bound exactly, and the strand
product and the moving-strand product are met by the same rigs. No rig that the
enumerator's triangularity test fails to recognise meets the bound; the closest
reaches 5/6 of it (11/12 among the five-pulley practical rigs). That test is narrow, so some of those rigs may be triangular
in a wider sense.

## Proof for triangular rigs

Work with velocities instead of forces. Fix the anchor (velocity 0) and move the
load at velocity 1. A rope keeps its length, so if it runs from a point with
velocity *p₀* over sheaves on bodies with velocities *x₁, …, x_k* to a point
with velocity *p_k*, then

    p_i = 2·x_i − p_{i−1}        for i = 1, …, k.

Each sheave reflects the velocity of the rope's running end through the velocity
of the body carrying the sheave. By the principle of virtual work the ratio of
the rig equals the speed of the hand.

Call a rig **triangular** if its floating pulleys can be listed *Y₁, …, Y_F* and
matched with distinct ropes *ρ₁, …, ρ_F*, none of them the hand rope, so that
*ρ_i* has one end tied to *Y_i* and touches nothing else except the anchor, the
load and *Y₁, …, Y_{i−1}*. Put the hand last, matched with the hand rope.

**Lemma.** Let *H* be an interval of length *D* containing *p₀* and all of
*x₁, …, x_k*. Then *p_k* lies within *k·D* of *H*.

*Proof.* Induction on *k*. A reflection keeps distances to its centre:
|*p_i* − *x_i*| = |*p_{i−1}* − *x_i*|. By induction *p_{i−1}* is within
(*i* − 1)·*D* of *H*, and *x_i* is in *H*, so that distance is at most
(*i* − 1)·*D* + *D* = *i·D*. Hence *p_i* is within *i·D* of *x_i*, which is in *H*. ∎

**Theorem.** A triangular rig has ratio at most ∏_r (*s_r* + 1).

*Proof.* Let *H₀* = [0, 1], the hull of the anchor and load velocities, of length
1. Suppose the velocities of the anchor, the load and *Y₁, …, Y_{i−1}* lie in an
interval *H_{i−1}* of length *D_{i−1}*. The velocity of *Y_i* is obtained from the
far end of *ρ_i* by reflecting through its *s_{ρ_i}* sheaves, all of which are in
*H_{i−1}*, so by the lemma it lies within *s_{ρ_i}·D_{i−1}* of *H_{i−1}*. Enlarging
the interval to contain it gives length

    D_i ≤ (s_{ρ_i} + 1)·D_{i−1}.

After all floating pulleys and the hand, the final interval contains 0 and the
hand's velocity and has length at most ∏ (*s_r* + 1). ∎

## What is missing

- **Coupled rigs.** Many rigs are not triangular: two or more floating pulleys
  determine each other through simultaneous equations. These are the rigs that
  produce ratios with denominators such as 5 or 7. The proof above does not
  cover them. At four pulleys the enumerator's (narrow) test recognised 158,452
  of the 1,144,168 general rigs as triangular, so most rigs are outside the
  proof. The bound still held for every one of them.
- **Lean.** The proof uses rope-length bookkeeping, which the Lean model does
  not have yet; it works with forces. Formalising it needs the velocity picture
  and the link between the two (virtual work).

## Possible routes for coupled rigs

- Find an extremal argument: look at the floating pulley with the largest
  velocity and show it cannot exceed the bound.
- Show that any valid rig can be transformed into a triangular one without
  lowering the ratio or raising the strand product.
- Use the height ordering of the practical variant, where every strand has a
  definite direction, to order the pulleys even when the equations are coupled.
