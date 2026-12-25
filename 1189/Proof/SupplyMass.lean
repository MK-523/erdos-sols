import Supply

/-!
# Finite summation by parts for the reciprocal estimate

The transform uses the values of a lower bound for the divisor-count
function at positive integers, and is monotone without any regularity
assumption on those lower bounds.
-/

namespace E1189.Chain.Digits
open Finset

variable (e : ℕ → ℕ) (ns : List ℕ)

/-- All factors on divisor counts in the summation-by-parts formula
are nonnegative. -/
def transfer (f : ℕ → ℚ) (z : ℕ) : ℚ :=
  f z * (1 / ((z:ℚ)+1)) +
  ∑ j ∈ range z, f (j+1) * (1 / ((j:ℚ)+1) - 1 / ((j:ℚ)+2))

theorem transfer_mono {f g : ℕ → ℚ} {z : ℕ} (h : ∀ j ≤ z, f j ≤ g j) :
    transfer f z ≤ transfer g z := by
  unfold transfer
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (h z le_rfl)
      (div_nonneg zero_le_one (add_nonneg (Nat.cast_nonneg _) zero_le_one))
  · apply sum_le_sum
    intro j hj
    have jle : j + 1 ≤ z := mem_range.mp hj
    apply mul_le_mul_of_nonneg_right (h _ jle)
    apply sub_nonneg.mpr
    exact div_le_div_of_nonneg_left zero_le_one
      (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
      (add_le_add_right (by decide : (1:ℚ) ≤ 2) _)

theorem transfer_step (f : ℕ → ℚ) (z : ℕ) :
    transfer f (z+1) = transfer f z +
      (f (z+1) - f z) * (1 / ((z:ℚ)+1)) := by
  rw [transfer,transfer,sum_range_succ,Nat.cast_succ,
    show (z:ℚ)+1+1 = (z:ℚ)+2 by ring]
  ring

def tally (z : ℕ) : ℚ := (available e ns z).card

theorem available_step (z : ℕ) :
    available e ns (z+1) =
      if z+1 ∣ D e ns then insert (z+1) (available e ns z) else available e ns z := by
  ext d
  by_cases h : z+1 ∣ D e ns
  · rw [if_pos h,mem_insert,mem_available,mem_available]
    constructor
    · rintro ⟨a,b,c⟩
      by_cases eq : d = z+1
      · exact Or.inl eq
      · exact Or.inr ⟨a,by omega,c⟩
    · rintro (rfl | ⟨a,b,c⟩)
      · exact ⟨by omega,le_rfl,h⟩
      · exact ⟨a,by omega,c⟩
  · rw [if_neg h,mem_available,mem_available]
    constructor
    · rintro ⟨a,b,c⟩
      have ne : d ≠ z+1 := fun eq => h (eq ▸ c)
      exact ⟨a,by omega,c⟩
    · rintro ⟨a,b,c⟩
      exact ⟨a,by omega,c⟩

theorem transfer_eq (z : ℕ) :
    transfer (tally e ns) z = reciprocal (available e ns z) := by
  induction z with
  | zero => simp [transfer,tally,available,reciprocal]
  | succ z ih =>
    rw [transfer_step,ih,tally,tally,available_step]
    by_cases h : z+1 ∣ D e ns
    · have ne : z+1 ∉ available e ns z := fun h => by
        have := (mem_available.mp h).2.1
        omega
      rw [if_pos h,card_insert_of_notMem ne,reciprocal,reciprocal,sum_insert ne]
      push_cast
      ring
    · rw [if_neg h,sub_self,zero_mul,add_zero]

/-- Every lower bound on all prefix counts gives a lower bound
for the reciprocal sum over permitted divisors. -/
theorem mass_bound {z : ℕ} {f : ℕ → ℚ}
    (h : ∀ j ≤ z, f j ≤ ((available e ns j).card:ℚ)) :
    transfer f z ≤ reciprocal (available e ns z) := by
  rw [← transfer_eq]
  exact transfer_mono h

/-- Explicit finite version of equation (7), with the lower density
computed from excluded factors at each cutoff. -/
theorem mass_from_bad (z : ℕ) :
    transfer (fun j => (j:ℚ) * density e ns j) z ≤ reciprocal (available e ns z) :=
  mass_bound e ns fun j _ => supply_bound e ns j

theorem mass_from_split (z : ℕ) :
    transfer (fun j => (j:ℚ) * (1 -
      (reciprocal (omitted ns j) + reciprocal (excessive e ns j)))) z ≤
      reciprocal (available e ns z) :=
  mass_bound e ns fun j _ => split_bound e ns j

/-- The chosen multiplier row need only contain the prefix of
acceptable multipliers through z. Extra multipliers can only help. -/
theorem mass_of_row {z : ℕ} {row : Finset ℕ}
    (contains : available e ns z ⊆ row) :
    transfer (fun j => (j:ℚ) * density e ns j) z ≤ reciprocal row :=
  (mass_from_bad e ns z).trans
    (sum_le_sum_of_subset_of_nonneg contains
      (fun _ _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _)))

#print axioms transfer_eq
#print axioms mass_bound
#print axioms mass_from_bad
#print axioms mass_from_split
#print axioms mass_of_row
end E1189.Chain.Digits

