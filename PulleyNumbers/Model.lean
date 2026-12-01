import PulleyNumbers.Basic

/-!
# The full model

`Basic.lean` only looks at forces. This file describes a rig in the same
notation as the data files, including anchors, the hand and fixed redirect
pulleys, and defines when such a rig is valid and what ratio it achieves.

A rope is a list of tokens from one end to the other:

* `anchor`, `hand`, `tie n up` are rope ends;
* `over n up` is the rope running over the sheave of a pulley on node `n`;
* `redirect` is a fixed pulley on the anchor.

`certifies v r n ts hs num den` checks, by computation, that the rig `r`

* is well formed and uses at most `n` pulleys;
* obeys the direction rules of variant `v`;
* has consistent heights, witnessed by the heights `hs` of its floating pulleys;
* is held in equilibrium by the positive tensions `ts`, and by no other
  tensions up to scale;
* lifts `num / den` times the hand force.

`Achievable v n num den` says that some rig and some witnesses pass that check.
-/

namespace PulleyNumbers

/-- One token of a rope, in the notation of the data files. -/
inductive Tok where
  | anchor
  | hand
  | redirect
  | tie (n : Node) (up : Bool)
  | over (n : Node) (up : Bool)
deriving DecidableEq, Repr

/-- A rig in full notation. Rope `0` is the hand rope. -/
structure FullRig where
  floating : Nat
  ropes : List (List Tok)
deriving Repr

/-- `general`: anchor points anywhere, ropes may pull the load down.
`practical`: anchors only overhead, ropes only lift the load. -/
inductive Variant where
  | general
  | practical
deriving DecidableEq, Repr

def Tok.contact? : Tok → Option Contact
  | .tie n up => some ⟨n, false, up⟩
  | .over n up => some ⟨n, true, up⟩
  | _ => none

/-- Forget everything that does not exert force. -/
def FullRig.toRig (r : FullRig) : Rig :=
  { floating := r.floating, ropes := r.ropes.map (fun rope => rope.filterMap Tok.contact?) }

def Tok.isEnd : Tok → Bool
  | .anchor | .hand | .tie _ _ => true
  | _ => false

def Tok.isMid : Tok → Bool
  | .redirect | .over _ _ => true
  | _ => false

/-- A rope is an end, then sheaves and redirects, then an end. -/
def ropeShape : List Tok → Bool
  | [] => false
  | a :: rest => a.isEnd && go rest
where
  go : List Tok → Bool
    | [] => false
    | [z] => z.isEnd
    | m :: rest => m.isMid && go rest

/-- Number of tokens in the whole rig satisfying `p`. -/
def FullRig.count (r : FullRig) (p : Tok → Bool) : Nat :=
  r.ropes.foldl (fun acc rope => acc + (rope.filter p).length) 0

/-- Pulleys used: floating ones, those mounted on the load, and fixed redirects. -/
def FullRig.pulleys (r : FullRig) : Nat :=
  r.floating + r.count (fun t =>
    match t with
    | .over .load _ => true
    | .redirect => true
    | _ => false)

/-- Exactly one rope end is in the hand, and it is the far end of rope `0`. -/
def FullRig.handOK (r : FullRig) : Bool :=
  r.count (fun t => t == .hand) == 1
    && (r.ropes.head?.bind List.getLast?) == some .hand

/-- Every floating pulley `0 .. floating - 1` has exactly one rope over its sheave,
and no other floating pulley is mentioned. -/
def FullRig.sheavesOK (r : FullRig) : Bool :=
  (List.range r.floating).all (fun i =>
      r.count (fun t =>
        match t with
        | .over (.floating j) _ => j == i
        | _ => false) == 1)
    && r.count (fun t =>
        match t with
        | .over (.floating j) _ => decide (r.floating ≤ j)
        | .tie (.floating j) _ => decide (r.floating ≤ j)
        | _ => false) == 0

/-- State while walking along one rope. -/
structure Scan where
  ok : Bool
  /-- no token read yet -/
  first : Bool
  /-- the rope started at an anchor and has not touched anything yet -/
  afterAnchor : Bool
  /-- the last force-bearing contact: node and direction of pull -/
  prev : Option (Node × Bool)
  /-- redirects passed since that contact -/
  flips : Nat
  /-- pairs `(lower, higher)` of floating pulleys forced by the geometry -/
  edges : List (Nat × Nat)

def Scan.init : Scan := ⟨true, true, false, none, 0, []⟩

/-- Read a force-bearing contact on node `n` pulling in direction `up`. -/
def Scan.contact (v : Variant) (s : Scan) (n : Node) (up : Bool) : Scan :=
  let pr : Bool := v == .practical
  let okLoad : Bool := !(pr && n == .load && !up)
  match s.prev with
  | none =>
    { s with
      ok := s.ok && okLoad && !(pr && s.afterAnchor && !up) && !(pr && s.flips != 0)
      first := false
      prev := some (n, up)
      flips := 0 }
  | some (m, upm) =>
    -- directions alternate; each redirect in between undoes one alternation
    let okDir : Bool := if s.flips % 2 == 0 then upm != up else upm == up
    -- overhead anchors only: at most one redirect, and only between two upward pulls
    let okPr : Bool := !(pr && (decide (1 < s.flips) || (s.flips == 1 && !up)))
    let geo : Bool × List (Nat × Nat) :=
      if s.flips == 0 then
        match m, n with
        | .floating i, .floating j =>
          if i == j then (false, s.edges)
          else (true, (if upm then (i, j) else (j, i)) :: s.edges)
        | _, _ => (true, s.edges)
      else (true, s.edges)
    { s with
      ok := s.ok && okLoad && okDir && okPr && geo.1
      first := false
      prev := some (n, up)
      flips := 0
      edges := geo.2 }

/-- Read one token. -/
def Scan.step (v : Variant) (s : Scan) : Tok → Scan
  | .anchor =>
    if s.first then { s with first := false, afterAnchor := true }
    else
      let pr : Bool := v == .practical
      let lastDown : Bool :=
        match s.prev with
        | some (_, up) => !up
        | none => false
      { s with ok := s.ok && !(pr && (s.flips != 0 || lastDown)), flips := 0 }
  | .hand =>
    let pr : Bool := v == .practical
    { s with first := false, ok := s.ok && !(pr && s.flips != 0), flips := 0 }
  | .redirect => { s with first := false, flips := s.flips + 1 }
  | .tie n up => s.contact v n up
  | .over n up => s.contact v n up

/-- Determinant of the top-left `n × n` block of `M`, by expansion along row `0`. -/
def detAux : (n : Nat) → (Nat → Nat → Int) → Int
  | 0, _ => 1
  | n + 1, M =>
    (List.range (n + 1)).foldl
      (fun acc c =>
        acc + (if c % 2 == 0 then 1 else -1) * M 0 c *
          detAux n (fun i j => M (i + 1) (if j < c then j else j + 1)))
      0

/-- Walk along one rope from its first token to its last. -/
def scan (v : Variant) (rope : List Tok) : Scan :=
  rope.foldl (Scan.step v) Scan.init

/-- Shape, hand, sheaves, direction rules and heights. Tensions play no part. -/
def structureOK (v : Variant) (r : FullRig) (hs : List Nat) : Bool :=
  let edges := r.ropes.foldl (fun acc rope => (scan v rope).edges ++ acc) []
  r.ropes.length == r.floating + 1
    && r.ropes.all ropeShape
    && r.handOK
    && r.sheavesOK
    && r.ropes.all (fun rope => (scan v rope).ok)
    && hs.length == r.floating
    && edges.all (fun e => decide (hs.getD e.1 0 < hs.getD e.2 0))

/-- The tensions `ts` are positive, balance every floating pulley, and are the only
tensions that do so up to scale: the equilibrium equations of the floating
pulleys, with the hand rope's column removed, are non-singular. -/
def forcesOK (r : FullRig) (ts : List Int) : Bool :=
  let rig := r.toRig
  balanced rig ts
    && detAux r.floating
        (fun i k => ropeForce (rig.ropes.getD (k + 1) []) 1 (.floating i)) != 0

/-- The load force is `num / den` times the hand tension. In the practical
variant the ropes must lift the load. -/
def ratioOK (v : Variant) (r : FullRig) (ts : List Int) (num den : Nat) : Bool :=
  let W := netForce r.toRig ts .load
  decide (0 < num)
    && decide (0 < den)
    && W.natAbs * den == num * (ts.headD 0).natAbs
    && (v == .general || decide (0 < W))

/-- The complete check described in the module documentation. -/
def certifies (v : Variant) (r : FullRig) (n : Nat) (ts : List Int) (hs : List Nat)
    (num den : Nat) : Bool :=
  decide (r.pulleys ≤ n) && structureOK v r hs && forcesOK r ts && ratioOK v r ts num den

/-- Some valid rig with at most `n` pulleys lifts `num / den` times the hand force. -/
def Achievable (v : Variant) (n num den : Nat) : Prop :=
  ∃ (r : FullRig) (ts : List Int) (hs : List Nat), certifies v r n ts hs num den = true

/-! Short names used by the generated data files. -/
namespace Notation

abbrev A : Tok := .anchor
abbrev H : Tok := .hand
abbrev R : Tok := .redirect
/-- rope end tied to the load -/
abbrev tl (up : Bool) : Tok := .tie .load up
/-- rope over a pulley on the load -/
abbrev ol (up : Bool) : Tok := .over .load up
/-- rope end tied to floating pulley `i` -/
abbrev tp (i : Nat) (up : Bool) : Tok := .tie (.floating i) up
/-- rope over the sheave of floating pulley `i` -/
abbrev op (i : Nat) (up : Bool) : Tok := .over (.floating i) up

end Notation

end PulleyNumbers
