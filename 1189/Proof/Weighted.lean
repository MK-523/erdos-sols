import SimpleInstance
import Certificate
noncomputable section
namespace E1189.Simple
open Finset Construct Construct.Data Chain
open scoped Classical
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {u r w k : ℕ}


theorem band_transfer {s : Finset ℕ} {y r : ℕ} {H : ℚ} {W : ℕ → ℚ}
    (hy : 0 < y) (hh : 0 ≤ H) (pos : ∀ p ∈ s, 0 < p)
    (mass : 4 * y ≤ 5 * r * ∑ p ∈ s, y/p)
    (val : ∀ p ∈ s, (95/100:ℚ) * (99/100 * r * H) ≤ W p) :
    (3/4:ℚ) * H ≤ ∑ p ∈ s, W p / (p:ℚ) := by
  have fp (p : ℕ) (hp : p ∈ s) : ((y/p : ℕ):ℚ) ≤ (y:ℚ) * (1/(p:ℚ)) := by
    rw [← mul_div_assoc, mul_one]
    apply (le_div_iff₀ (Nat.cast_pos.mpr (pos p hp))).mpr
    exact_mod_cast Nat.div_mul_le_self y p
  have mv : 4 * (y:ℚ) ≤ 5 * (r:ℚ) * ∑ p ∈ s, ((y/p : ℕ):ℚ) := by
    exact_mod_cast mass
  have mv' := mv.trans (mul_le_mul_of_nonneg_left (sum_le_sum fp)
    (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
  rw [← mul_sum] at mv'
  have w : 4 ≤ 5 * (r:ℚ) * ∑ p ∈ s, 1/(p:ℚ) := by
    apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hy : (0:ℚ) < y)
    rw [mul_assoc (5 * (r:ℚ)), mul_comm (∑ p ∈ s, 1/(p:ℚ))]
    exact mv'
  have f := mul_le_mul_of_nonneg_right w hh
  calc
    _ ≤ (95/100 * (99/100 * (r:ℚ) * H)) * ∑ p ∈ s, 1/(p:ℚ) := by
      linarith only [f,hh]
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro p hp
      rw [← mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_right (val p hp) (Nat.cast_nonneg _)

#print axioms band_transfer
end E1189.Simple
