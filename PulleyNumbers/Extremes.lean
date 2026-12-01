import PulleyNumbers.Bound
import PulleyNumbers.Theorems
import PulleyNumbers.Data.General
import PulleyNumbers.Data.Practical

/-!
# The largest and the smallest ratio

For `n = 1, …, 5` the bound of `Bound.lean` is attained: the tables contain a rig
of ratio `2 ^ n` and, in the general variant, one of ratio `2 ^ (-n)`. So for
these `n` the largest ratio is exactly `2 ^ n` and the smallest general ratio is
exactly `2 ^ (-n)`.

For larger `n` the bound is proved here, but that it is attained is proved only
on paper.
-/

namespace PulleyNumbers

open Data

/-- With `1 ≤ n ≤ 5` pulleys, overhead anchors suffice to reach ratio `2 ^ n`. -/
theorem achievable_two_pow {n : ℕ} (h1 : 1 ≤ n) (h5 : n ≤ 5) :
    Achievable .practical n (2 ^ n) 1 := by
  interval_cases n
  · exact practical_1_2_1
  · exact practical_2_4_1
  · exact practical_3_8_1
  · exact practical_4_16_1
  · exact practical_5_32_1

/-- With `1 ≤ n ≤ 5` pulleys, the general variant reaches ratio `2 ^ (-n)`. -/
theorem achievable_two_pow_inv {n : ℕ} (h1 : 1 ≤ n) (h5 : n ≤ 5) :
    Achievable .general n 1 (2 ^ n) := by
  interval_cases n
  · exact general_1_1_2
  · exact general_2_1_4
  · exact general_3_1_8
  · exact general_4_1_16
  · exact general_5_1_32

/-- **For `1 ≤ n ≤ 5` the largest ratio with at most `n` pulleys is exactly
`2 ^ n`, in both variants.** -/
theorem max_ratio (v : Variant) {n : ℕ} (h1 : 1 ≤ n) (h5 : n ≤ 5) :
    Achievable v n (2 ^ n) 1 ∧ ∀ num den, Achievable v n num den → num ≤ 2 ^ n * den := by
  refine ⟨?_, fun _ _ h => h.le_two_pow⟩
  cases v with
  | practical => exact achievable_two_pow h1 h5
  | general => exact Achievable.general_of_practical (achievable_two_pow h1 h5)

/-- **For `1 ≤ n ≤ 5` the smallest ratio with at most `n` pulleys in the general
variant is exactly `2 ^ (-n)`.** -/
theorem min_ratio_general {n : ℕ} (h1 : 1 ≤ n) (h5 : n ≤ 5) :
    Achievable .general n 1 (2 ^ n)
      ∧ ∀ num den, Achievable .general n num den → den ≤ 2 ^ n * num :=
  ⟨achievable_two_pow_inv h1 h5, fun _ _ h => h.two_pow_ge⟩

end PulleyNumbers
