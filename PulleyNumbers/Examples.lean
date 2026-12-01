import PulleyNumbers.Basic

/-!
# Checked rigs

Each rig below is one line of the enumerator's output (`data/*.txt`), re-entered
by hand and checked by Lean. The data line is quoted in the comment. In the data
files floating pulleys are numbered from 1 (`P1`, `P2`); here they are numbered
from 0.

Notation of the data lines: `A` anchor, `H` hand, `L` load, `Pk` floating pulley,
`(X+)` rope over the sheave of `X` pulling it up, `X+` rope end tied to `X`
pulling it up, `^` a fixed redirect pulley, `|` separates ropes.
-/

namespace PulleyNumbers

/-- Rope end tied to the load. -/
def tieLoad (up : Bool) : Contact := ⟨Node.load, false, up⟩
/-- Rope over a pulley mounted on the load. -/
def overLoad (up : Bool) : Contact := ⟨Node.load, true, up⟩
/-- Rope end tied to the block of floating pulley `i`. -/
def tie (i : Nat) (up : Bool) : Contact := ⟨Node.floating i, false, up⟩
/-- Rope over the sheave of floating pulley `i`. -/
def over (i : Nat) (up : Bool) : Contact := ⟨Node.floating i, true, up⟩

/-- `A (L+) H` : one pulley on the load, 2 : 1. -/
def single : Rig := { floating := 0, ropes := [[overLoad true]] }
example : hasRatio single [1] 2 1 = true := by decide

/-- `L+ ^ (L+) H` : the Z-rig, two pulleys, 3 : 1. -/
def zRig : Rig := { floating := 0, ropes := [[tieLoad true, overLoad true]] }
example : hasRatio zRig [1] 3 1 = true := by decide

/-- `A (P1+) H | P1- (L+) A` : compound rig, two pulleys, 4 : 1. -/
def compound : Rig :=
  { floating := 1, ropes := [[over 0 true], [tie 0 false, overLoad true]] }
example : hasRatio compound [1, 2] 4 1 = true := by decide

/-- `P1+ H | L+ (P1-) (L+) A` : two pulleys, 3 : 2. -/
def threeHalves : Rig :=
  { floating := 1, ropes := [[tie 0 true], [tieLoad true, over 0 false, overLoad true]] }
example : hasRatio threeHalves [2, 1] 3 2 = true := by decide

/-- `L+ (P1-) (L+) H | L+ ^ P1+` : three pulleys, 5 : 1. -/
def five : Rig :=
  { floating := 1,
    ropes := [[tieLoad true, over 0 false, overLoad true], [tieLoad true, tie 0 true]] }
example : hasRatio five [1, 2] 5 1 = true := by decide

/-- `L+ (P1-) H | L+ (P2-) P1+ | L+ ^ P2+` : three pulleys, 7 : 1. -/
def seven : Rig :=
  { floating := 2,
    ropes := [[tieLoad true, over 0 false],
              [tieLoad true, over 1 false, tie 0 true],
              [tieLoad true, tie 1 true]] }
example : hasRatio seven [1, 2, 4] 7 1 = true := by decide

/-- `A (P1+) H | P1- (P2+) A | P2- (L+) A` : chain of three, 8 : 1. -/
def eight : Rig :=
  { floating := 2,
    ropes := [[over 0 true], [tie 0 false, over 1 true], [tie 1 false, overLoad true]] }
example : hasRatio eight [1, 2, 4] 8 1 = true := by decide

/-- A wrong claim is rejected: the Z-rig is not 4 : 1. -/
example : hasRatio zRig [1] 4 1 = false := by decide

end PulleyNumbers
