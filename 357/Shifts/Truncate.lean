import Zero

noncomputable section
namespace Echo357
open Finset
open scoped ComplexConjugate
set_option maxHeartbeats 2400000
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

/-- Reducing the threshold at A perturbs the prediction by little if the
additional frequencies are sparse enough for the B and C energy bounds. -/
lemma truncate {A B C D : Finset G} (b : Thin B) (c : Thin C) {x y : ℝ}
    (hy : 0 ≤ y) (xy : y ≤ x) (sb : 1024^(high A y).card*B.card ≤ N)
    (sc : 1024^(high A y).card*C.card ≤ N) (t : G) :
    |predict A B C D y t - predict A B C D x t| ≤ 8*N*x*D.card := by
  have sub : high A x ⊆ high A y :=
    fun _ hr => mem_filter.mpr ⟨mem_univ _, xy.trans_lt (mem_filter.mp hr).2⟩
  let R := high A y \ high A x
  have below : R ⊆ high A y := sdiff_subset
  have small (r : G) (hr : r ∈ R) : ‖coeff A r‖ ≤ x :=
    le_of_not_gt fun h => (mem_sdiff.mp hr).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
  have massBC : ∑ r ∈ R, ‖coeff B r‖ * ‖coeff C r‖ ≤ 8*(N:ℝ) := by
    have f : ∑ r ∈ R, ‖coeff B r‖ * ‖coeff C r‖ ≤
        ∑ r ∈ high A y, ‖coeff B r‖ * ‖coeff C r‖ :=
      sum_le_sum_of_subset_of_nonneg below
        (fun _ _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have g : ∑ r ∈ high A y, ‖coeff B r‖ * ‖coeff C r‖ ≤
        ∑ r ∈ high A y, (‖coeff B r‖^2 + ‖coeff C r‖^2)/2 := by
      refine sum_le_sum fun r _ => ?_
      nlinarith only [sq_nonneg (‖coeff B r‖ - ‖coeff C r‖)]
    rw [←sum_div, sum_add_distrib] at g
    linarith only [f,g,cell_energy B _ b sb,cell_energy C _ c sc]
  have hx := hy.trans xy
  unfold predict omitted
  rw [←sum_sdiff sub, Complex.add_re, add_sub_cancel_right]
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ x * D.card * ∑ r ∈ R, ‖coeff B r‖ * ‖coeff C r‖ := by
      rw [mul_sum]
      refine sum_le_sum fun r hr => ?_
      simp only [signal, norm_mul, abs_cross, RCLike.norm_conj, unit_phase, mul_one]
      calc
        _ = ‖coeff A r‖ * ‖coeff D r‖ * (‖coeff B r‖ * ‖coeff C r‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul (small r hr) (coeff_bound D r) (norm_nonneg _) hx)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ x * D.card * (8*(N:ℝ)) := mul_le_mul_of_nonneg_left massBC
      (mul_nonneg hx (Nat.cast_nonneg _))
    _ = _ := by ring

/-- Thresholds exceeding the average squared energy bound leave at most L modes. -/
lemma few {A : Finset G} (a : Thin A) {y : ℝ} (hy : 0 ≤ y) {L : ℕ}
    (sz : 1024^L*A.card ≤ N) (rate : 8*(N:ℝ) < L*y^2) :
    (high A y).card ≤ L := by
  by_contra! big
  obtain ⟨R,sub,rs⟩ := exists_subset_card_eq big.le
  have cap := cell_energy A R a (by rw [rs]; exact sz)
  have rise : ∑ _r ∈ R, y^2 ≤ ∑ r ∈ R, ‖coeff A r‖^2 :=
    sum_le_sum fun _ hr => pow_le_pow_left₀ hy (mem_filter.mp (sub hr)).2.le 2
  rw [sum_const,nsmul_eq_mul,rs] at rise
  exact (not_le_of_gt rate) (rise.trans cap)

#print axioms truncate
#print axioms few
end Echo357

