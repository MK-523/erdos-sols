import Erdos1189
import MoreValues
import Value17
import FiveValues
import Value24
import Value25
import SmallCounts

/-! # Numerical values as theorems of the integer formulation

The table does not call the search. Each entry below is joined to a
separately verified proof that its value is attained and optimal.
-/
namespace E1189

def smallMinimum (k : ℕ) : ℕ :=
  if k = 5 then 12 else
  if k = 6 then 24 else
  if k = 9 ∨ k = 10 then 30 else
  if k ≤ 14 then 36 else
  if k = 15 then 45 else
  if k = 16 then 48 else
  if k ≤ 23 then 56 else 60

theorem table_eq (k : ℕ) (lo : 5 ≤ k) (hi : k ≤ 25) :
    leastModulus k = smallMinimum k := by
  have splitK : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 := by omega
  rcases splitK with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact m5
  · exact m6
  · exact m7
  · exact m8
  · exact m9
  · exact m10
  · exact m11
  · exact m12
  · exact m13
  · exact m14
  · exact m15
  · exact m16
  · exact m17
  · exact m18
  · exact m19
  · exact m20
  · exact m21
  · exact m22
  · exact m23
  · exact m24
  · exact m25

theorem table (k : ℕ) (lo : 5 ≤ k) (hi : k ≤ 25) :
    IsLeast (Largest k) (smallMinimum k) := by
  rw [← table_eq k lo hi]
  exact exact_minimum k lo

#print axioms table
end E1189

