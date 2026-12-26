import Zero

noncomputable section
namespace Echo357
open Finset
open scoped ComplexConjugate
set_option maxHeartbeats 2400000
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

private lemma auto_predict (C P : Finset G) (x : ℝ) (t : G) :
    predict C P C P x t =
      ∑ r ∈ high C x, ‖coeff C r‖^2 * ‖coeff P r‖^2 * (ZMod.stdAddChar (r*t)).re := by
  simp only [predict, omitted, signal, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    zero_mul, sub_zero, abs_cross, mul_pow]

/-- On every shift in the indicated phase neighborhood the full prediction
retains its zero mode. The window predictions cost at most their total
squared cardinality times the Fourier mass of the selected frequencies. -/
theorem bohr_gain (C P : Finset G) {ι : Type} [DecidableEq ι]
    (B : Finset ι) (b : G → ι) {x : ℝ} (hC : Thin C)
    (sz : 1024^(high C x).card*C.card ≤ N) (lo : x < C.card) (t : G)
    (ph : ∀ r ∈ high C x, 0 ≤ (ZMod.stdAddChar (r*t)).re) :
    (C.card:ℝ)^2*(P.card:ℝ)^2 - 8*N*(∑ i ∈ B, ((windows P b i).card:ℝ)^2) ≤
      predict C P C P x t - ∑ i ∈ B, predict C (windows P b i) C (windows P b i) x t := by
  apply sub_le_sub
  · have zero : (0:G) ∈ high C x := mem_filter.mpr ⟨mem_univ _,by simpa [coeff] using lo⟩
    rw [auto_predict]
    apply le_trans _ (single_le_sum
      (f:=fun r => ‖coeff C r‖^2 * ‖coeff P r‖^2 * (ZMod.stdAddChar (r*t)).re)
      (fun r hr => mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (ph r hr)) zero)
    simp [coeff]
  · rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [auto_predict]
    apply le_trans _ (mul_le_mul_of_nonneg_right (cell_energy C _ hC sz) (sq_nonneg _))
    rw [sum_mul]
    refine sum_le_sum fun r _ => ?_
    have cap : (ZMod.stdAddChar (r*t)).re ≤ 1 :=
      (Complex.re_le_norm _).trans (unit_phase _).le
    apply (mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (sq_nonneg _)) cap).trans
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (coeff_bound _ r) 2)
      (sq_nonneg _)

#print axioms bohr_gain
end Echo357

