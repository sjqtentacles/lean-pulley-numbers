/-!
# Pulley rigs: force balance

A first, deliberately small formalization. A rig is reduced to the data that
determines its forces: for every rope, the list of places where it pulls on the
load or on a floating pulley.

What is modelled here:
* ideal pulleys and ropes, all forces vertical;
* a rope with tension `T` pulls with `T` where its end is tied and with `2 * T`
  where it runs over a sheave;
* equilibrium of every floating pulley, with all tensions strictly positive.

What is **not** modelled yet (see `README.md`):
* how many pulleys a rig uses (fixed redirect pulleys do not appear in this data);
* consistency of heights;
* uniqueness of the tensions.

Tensions are integers, so a ratio `num / den` is stated without division:
`load force * den = num * hand tension`.
-/

namespace PulleyNumbers

/-- A body that rope forces act on: the load, or floating pulley number `i`. -/
inductive Node where
  | load
  | floating (i : Nat)
deriving DecidableEq, Repr

/-- One place where a rope pulls on a node.
`sheave = true`: the rope runs over this pulley's sheave (force `2 * T`).
`sheave = false`: a rope end is tied here (force `T`).
`up = true`: the pull is upward. -/
structure Contact where
  node : Node
  sheave : Bool
  up : Bool
deriving Repr

/-- Signed force per unit of tension that a contact exerts on its node. -/
def Contact.coeff (c : Contact) : Int :=
  (if c.sheave then 2 else 1) * (if c.up then 1 else -1)

/-- A rope, as the list of its force-bearing contacts. -/
abbrev Rope := List Contact

/-- A rig: `floating` floating pulleys numbered `0 .. floating - 1`, and its ropes.
Rope `0` is the one whose free end is in the hand. -/
structure Rig where
  floating : Nat
  ropes : List Rope
deriving Repr

/-- Force that one rope with tension `t` exerts on node `n` (upward positive). -/
def ropeForce (r : Rope) (t : Int) (n : Node) : Int :=
  r.foldl (fun acc c => if c.node = n then acc + c.coeff * t else acc) 0

/-- Net rope force on node `n` when rope `i` has tension `ts[i]`. -/
def netForce (rig : Rig) (ts : List Int) (n : Node) : Int :=
  (rig.ropes.zip ts).foldl (fun acc p => acc + ropeForce p.1 p.2 n) 0

/-- The tensions `ts` are all positive and hold every floating pulley in equilibrium. -/
def balanced (rig : Rig) (ts : List Int) : Bool :=
  ts.length == rig.ropes.length
    && ts.all (fun t => decide (0 < t))
    && (List.range rig.floating).all (fun i => netForce rig ts (Node.floating i) == 0)

/-- With tensions `ts`, the rig is in equilibrium and lifts `num / den` times the hand force. -/
def hasRatio (rig : Rig) (ts : List Int) (num den : Int) : Bool :=
  balanced rig ts && (netForce rig ts Node.load * den == num * ts.headD 0)

end PulleyNumbers
