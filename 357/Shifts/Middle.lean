import Truncate

noncomputable section
namespace Echo357
open Finset
open scoped ComplexConjugate
set_option maxHeartbeats 2400000
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

def bigSet (B C D : Finset G) (n e : ℝ) : Finset G :=
  high B (e*n/16) ∪ high C (e*n/16) ∪ high D (e*n/16)

def midSet (A B C D : Finset G) (n e y : ℝ) : Finset G :=
  (high A (y*n) \ high A (e*n/16)) \ bigSet B C D n e

private lemma product_bound (a b c d : ℝ) :
    a*b*(c*d) ≤ (a^4 + b^4 + c^4 + d^4)/4 := by
  linarith only [sq_nonneg (a^2-b^2),sq_nonneg (c^2-d^2),sq_nonneg (a*b-c*d)]

private lemma mid_bound {A B C D M : Finset G} {n e : ℝ} (np : 0 < n)
    (bands : ∀ X ∈ [A,B,C,D], (∑ r ∈ M, (‖coeff X r‖^2/n^2)^2) ≤
      e*((N:ℝ)/n^2)/4) :
    (∑ r ∈ M, ‖coeff A r‖*‖coeff B r‖*(‖coeff C r‖*‖coeff D r‖)) ≤
      e*N*n^2/4 := by
  have bound (X : Finset G) (hx : X ∈ [A,B,C,D]) :
      ∑ r ∈ M, ‖coeff X r‖^4 ≤ e*N*n^2/4 := by
    have t := bands X hx
    simp only [div_pow, ←pow_mul, ←sum_div, show 2*2 = 4 by decide] at t
    apply ((div_le_iff₀ (show 0 < n^4 by positivity)).mp t).trans
    rw [show n^4=n^2*n^2 by ring,
      show e*((N:ℝ)/n^2)/4*(n^2*n^2) = e*((N:ℝ)/n^2*n^2)*n^2/4 by ring,
      div_mul_cancel₀ _ (by positivity : n^2 ≠ 0)]
  calc
    _ ≤ ∑ r ∈ M, (‖coeff A r‖^4 + ‖coeff B r‖^4 + ‖coeff C r‖^4 + ‖coeff D r‖^4)/4 :=
      sum_le_sum fun _ _ => product_bound _ _ _ _
    _ ≤ _ := by
      simp only [←sum_div, sum_add_distrib]
      linarith only [bound A (by simp), bound B (by simp), bound C (by simp), bound D (by simp)]

private lemma big_bound {A B C D T R : Finset G} {n e : ℝ}
    (np : 0<n) (ep : 0<e) (hB : Thin B) (hC : Thin C) (dn : (D.card:ℝ) ≤ n)
    (sb : 1024^R.card*B.card ≤ N) (sc : 1024^R.card*C.card ≤ N) (sub : T ⊆ R)
    (small : ∀ r ∈ T, ‖coeff A r‖ ≤ e*n/16) :
    (∑ r ∈ T, ‖coeff A r‖*‖coeff B r‖*(‖coeff C r‖*‖coeff D r‖)) ≤
      e*N*n^2/2 := by
  have massBC : ∑ r ∈ T, ‖coeff B r‖ * ‖coeff C r‖ ≤ 8*(N:ℝ) := by
    have f : ∑ r ∈ T, ‖coeff B r‖ * ‖coeff C r‖ ≤
        ∑ r ∈ R, ‖coeff B r‖ * ‖coeff C r‖ :=
      sum_le_sum_of_subset_of_nonneg sub
        (fun _ _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have g : ∑ r ∈ R, ‖coeff B r‖ * ‖coeff C r‖ ≤
        ∑ r ∈ R, (‖coeff B r‖^2 + ‖coeff C r‖^2)/2 := by
      refine sum_le_sum fun r _ => ?_
      linarith only [sq_nonneg (‖coeff B r‖ - ‖coeff C r‖)]
    rw [←sum_div, sum_add_distrib] at g
    linarith only [f,g,cell_energy B _ hB sb,cell_energy C _ hC sc]
  calc
    _ ≤ e*n/16*n * ∑ r ∈ T, ‖coeff B r‖ * ‖coeff C r‖ := by
      rw [mul_sum]
      refine sum_le_sum fun r hr => ?_
      calc
        _ = ‖coeff A r‖ * ‖coeff D r‖ * (‖coeff B r‖ * ‖coeff C r‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul (small r hr) ((coeff_bound D r).trans dn) (norm_nonneg _) (by positivity))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ e*n/16*n*(8*(N:ℝ)) := mul_le_mul_of_nonneg_left massBC (by positivity)
    _ = _ := by ring

/-- Predict at a small threshold by the large-frequency prediction. The error
is bounded separately where another window has a large coefficient, and where
all four coefficients satisfy the middle-range fourth moment estimates. -/
lemma mid_predict {A B C D : Finset G} {n e y : ℝ}
    (np : 0<n) (ep : 0<e) (hB : Thin B) (hC : Thin C) (dn : (D.card:ℝ) ≤ n)
    (sb : 1024^(bigSet B C D n e).card*B.card ≤ N)
    (sc : 1024^(bigSet B C D n e).card*C.card ≤ N)
    (xy : y*n ≤ e*n/16)
    (bands : ∀ X ∈ [A,B,C,D],
      (∑ r ∈ midSet A B C D n e y, (‖coeff X r‖^2/n^2)^2) ≤ e*((N:ℝ)/n^2)/4)
    (t : G) :
    |predict A B C D (y*n) t - predict A B C D (e*n/16) t| ≤ 3*e*N*n^2/4 := by
  have sub : high A (e*n/16) ⊆ high A (y*n) :=
    fun _ hr => mem_filter.mpr ⟨mem_univ _, xy.trans_lt (mem_filter.mp hr).2⟩
  let R := high A (y*n) \ high A (e*n/16)
  let M := midSet A B C D n e y
  have small : ∀ r ∈ R \ M, ‖coeff A r‖ ≤ e*n/16 :=
    fun _ hr => le_of_not_gt fun h =>
      (mem_sdiff.mp (mem_sdiff.mp hr).1).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
  have inc : R \ M ⊆ bigSet B C D n e := by
    intro r hr
    obtain ⟨u,v⟩ := mem_sdiff.mp hr
    by_contra ne
    exact v (mem_sdiff.mpr ⟨u, ne⟩)
  have finc : M ⊆ R := sdiff_subset
  have top := big_bound np ep hB hC dn sb sc inc small
  have other := mid_bound np bands
  unfold predict omitted
  rw [←sum_sdiff sub, Complex.add_re, add_sub_cancel_right]
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_sum_le _ _).trans
  simp only [signal, norm_mul, abs_cross, RCLike.norm_conj, unit_phase, mul_one]
  rw [←sum_sdiff finc]
  apply (add_le_add top other).trans
  exact le_of_eq (by ring)

#print axioms mid_predict

end Echo357
