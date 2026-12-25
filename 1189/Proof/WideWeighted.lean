import WideInstance
import Certificate
noncomputable section
namespace E1189.Wide
open Finset Construct Construct.Data Chain
open scoped Classical
set_option exponentiation.threshold 3500
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {u r w k : ℕ}


theorem band_transfer {s : Finset ℕ} {y r : ℕ} {H : ℚ} {W : ℕ → ℚ}
    (hy : 0 < y) (hh : 0 ≤ H) (pos : ∀ p ∈ s, 0 < p)
    (mass : 983 * y ≤ 1000 * r * ∑ p ∈ s, y/p)
    (val : ∀ p ∈ s, (995/1000:ℚ) * (999/1000 * r * H) ≤ W p) :
    (975/1000:ℚ) * H ≤ ∑ p ∈ s, W p / (p:ℚ) := by
  have fp (p : ℕ) (hp : p ∈ s) : ((y/p : ℕ):ℚ) ≤ (y:ℚ) * (1/(p:ℚ)) := by
    rw [← mul_div_assoc, mul_one]
    apply (le_div_iff₀ (Nat.cast_pos.mpr (pos p hp))).mpr
    exact_mod_cast Nat.div_mul_le_self y p
  have mv : 983 * (y:ℚ) ≤ 1000 * (r:ℚ) * ∑ p ∈ s, ((y/p : ℕ):ℚ) := by
    exact_mod_cast mass
  have mv' := mv.trans (mul_le_mul_of_nonneg_left (sum_le_sum fp)
    (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
  rw [← mul_sum] at mv'
  have w : 983 ≤ 1000 * (r:ℚ) * ∑ p ∈ s, 1/(p:ℚ) := by
    apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hy : (0:ℚ) < y)
    rw [mul_assoc (1000 * (r:ℚ)), mul_comm (∑ p ∈ s, 1/(p:ℚ))]
    exact mv'
  have f := mul_le_mul_of_nonneg_right w hh
  calc
    _ ≤ (995/1000 * (999/1000 * (r:ℚ) * H)) * ∑ p ∈ s, 1/(p:ℚ) := by
      linarith only [f,hh]
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro p hp
      rw [← mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_right (val p hp) (Nat.cast_nonneg _)

#print axioms band_transfer
end E1189.Wide
