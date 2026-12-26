import Moment
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Echo357
open Finset
open scoped ComplexConjugate
set_option maxHeartbeats 1200000
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

lemma norm_neg_freq (A : Finset G) (r : G) :
    ‖coeff A (-r)‖ = ‖coeff A r‖ := by
  have e : coeff A (-r) = conj (coeff A r) := by
    simp only [coeff, map_sum, flip, neg_mul]
  rw [e]
  simp

/-- A bound on the normalized Fourier weight of X restricted to
frequencies at which A has a large coefficient. -/
theorem small_total {A X : Finset G} (hA : Thin A) (hX : Thin X)
    {n y : ℝ} (hn : 0 < n) (hy : 0 < y)
    (an : (A.card:ℝ) ≤ n) (xn : (X.card:ℝ) ≤ n)
    {S : Finset G} (cut : ∀ r ∈ S, y*n ≤ ‖coeff A r‖) :
    (∑ r ∈ S, ‖coeff X r‖^2/n^2) ≤ 2*((N:ℝ)/n^2)/y^2 := by
  have _ := hX
  rw [← sum_div]
  apply (div_le_iff₀ (sq_pos_of_pos hn)).mpr
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos (mul_pos hy hn))).mp
  calc
    (y*n)^2 * (∑ r ∈ S, ‖coeff X r‖^2) ≤ ∑ r ∈ S, ‖cross A X r‖^2 := by
      rw [mul_sum]
      refine sum_le_sum ?_
      intro r hr
      rw [abs_cross, mul_pow ‖coeff A r‖ ‖coeff X r‖]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (mul_pos hy hn).le (cut r hr) 2) (sq_nonneg _)
    _ ≤ ∑ r : G, ‖cross A X r‖^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ (N:ℝ)*X.card*(A.card+(X.card:ℝ)) := mixed hA X
    _ ≤ (N:ℝ)*n*(n+n) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left xn (Nat.cast_nonneg _))
        (add_le_add an xn) (by positivity) (by positivity)
    _ = (y*n)^2 * (2*((N:ℝ)/n^2)/y^2*n^2) := by
      field_simp
      ring

#print axioms Echo357.small_total
#print axioms Echo357.norm_neg_freq
end Echo357
