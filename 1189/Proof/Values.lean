import Low
import UpperMore

/-! Numerals for the true minima, including a strict drop at size nine. -/

namespace E1189

theorem m7 : leastModulus 7 = 36 :=
  le_antisymm upper7 (lower36 (by decide) (by decide) (by decide) (exact_minimum 7 (by decide)).1)

theorem m8 : leastModulus 8 = 36 :=
  le_antisymm upper8 (lower36 (by decide) (by decide) (by decide) (exact_minimum 8 (by decide)).1)

theorem m9 : leastModulus 9 = 30 :=
  le_antisymm upper9 (lower30 (by decide) (exact_minimum 9 (by decide)).1)

theorem m10 : leastModulus 10 = 30 :=
  le_antisymm upper10 (lower30 (by decide) (exact_minimum 10 (by decide)).1)

theorem m11 : leastModulus 11 = 36 :=
  le_antisymm upper11 (lower36 (by decide) (by decide) (by decide) (exact_minimum 11 (by decide)).1)

theorem m12 : leastModulus 12 = 36 :=
  le_antisymm upper12 (lower36 (by decide) (by decide) (by decide) (exact_minimum 12 (by decide)).1)

theorem m13 : leastModulus 13 = 36 :=
  le_antisymm upper13 (lower36 (by decide) (by decide) (by decide) (exact_minimum 13 (by decide)).1)

theorem m14 : leastModulus 14 = 36 :=
  le_antisymm upper14 (lower36 (by decide) (by decide) (by decide) (exact_minimum 14 (by decide)).1)

theorem drop_at_nine : leastModulus 9 < leastModulus 8 := by
  rw [m9,m8]
  decide

theorem not_monotone : ¬ Monotone leastModulus :=
  fun h => (not_le_of_gt drop_at_nine) (h (by decide : 8 ≤ 9))

#print axioms drop_at_nine
#print axioms m14
end E1189
