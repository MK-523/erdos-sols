import Band
import Approx

open Finset
noncomputable section
namespace Echo357
set_option maxHeartbeats 4400000
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

/-- The low-amplitude estimate, including an explicit exceptional count. -/
lemma low_power {A B C D : Finset G} {n e y : ℝ}
    (hB : Thin B) (hD : Thin D) (np : 0 < n) (ep : 0 < e) (yp : 0 < y)
    (bn : B.card ≤ n) (cn : C.card ≤ n) (dn : D.card ≤ n)
    (ml : n^2 ≤ (N:ℝ)) (ms : (N:ℝ) ≤ 5*n^2) (tiny : 320*y^2 ≤ e^2) :
    ∃ E : Finset G, e^2*E.card ≤ 640*n*y^2 ∧
      ∀ t ∉ E, |(N:ℝ)*hits A B C D t - predict A B C D (y*n) t| ≤ e*N*n^2/4 := by
  let L := 9/y^2
  have lp : 0 < L := by unfold L; positivity
  have ll : L*y^2 = 9 := div_mul_cancel₀ _ (by positivity)
  have cut : L*(y*n)^2 ≤ 9*(N:ℝ) := by rw [mul_pow,← mul_assoc,ll]; linarith
  have budget : 720 ≤ (e/2)^2*L := by
    linarith only [ll,mul_le_mul_of_nonneg_left tiny lp.le]
  obtain ⟨E,card,hE⟩ := two_tail (A:=A) hB hD np (half_pos ep) (by positivity) lp
    bn cn dn ms cut budget
  refine ⟨E,?_,fun t ht => ?_⟩
  · have ex := mul_le_mul_of_nonneg_right card (sq_nonneg y)
    linarith only [ex,congrArg (fun z => z*e^2*(E.card:ℝ)) ll]
  · exact (hE t ht).trans (by apply le_of_eq; ring)

/-- Thinness of four arbitrary sets implies the power saving. Here K is
exactly N/n². The diagonal condition is explicit in the cutoff y. -/
theorem power_predictor {A B C D : Finset G} {n K e y : ℝ} {k : ℕ}
    (hA : Thin A) (hB : Thin B) (hC : Thin C) (hD : Thin D)
    (np : 0 < n) (ep : 0 < e) (es : e ≤ 1) (yp : 0 < y)
    (an : A.card ≤ n) (bn : B.card ≤ n) (cn : C.card ≤ n) (dn : D.card ≤ n)
    (ml : n^2 ≤ (N:ℝ)) (ms : (N:ℝ) ≤ 5*n^2) (eq : K = (N:ℝ)/n^2)
    (l : 128*K ≤ k*e) (u : (k:ℝ)*e ≤ 129*K)
    (tiny : 320*y^2 ≤ e^2) (diag : (k:ℝ)*(2*K/y^2+2*K)^(2*k) ≤ n)
    (sb : 1024^(bigSet B C D n e).card*B.card ≤ N)
    (sc : 1024^(bigSet B C D n e).card*C.card ≤ N) :
    ∃ E : Finset G, e^2*E.card ≤ 640*n*y^2 ∧
      ∀ t ∉ E, |(N:ℝ)*hits A B C D t - predict A B C D (e*n/16) t| ≤ e*N*n^2 := by
  have kp : 1 ≤ K := by rw [eq,le_div_iff₀ (by positivity),one_mul]; exact ml
  have xy : y*n ≤ e*n/16 := by
    rw [mul_comm e n,mul_div_assoc, mul_comm y n]
    apply mul_le_mul_of_nonneg_left _ np.le
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [tiny,sq_nonneg y]
  have sets (X : Finset G) (hx : X ∈ [A,B,C,D]) : Thin X ∧ (X.card:ℝ) ≤ n := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> exact ⟨by assumption,by assumption⟩
  have bands (X : Finset G) (hx : X ∈ [A,B,C,D]) :
      (∑ r ∈ midSet A B C D n e y, (‖coeff X r‖^2/n^2)^2) ≤ e*((N:ℝ)/n^2)/4 := by
    obtain ⟨tx,xn⟩ := sets X hx
    rw [← eq]
    apply power_band hA tx np yp an xn eq kp ep es l u diag (mid_sym _ _ _ _ _ _ _)
    · intro r hr
      exact (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp hr).1).1).2.le
    · exact mid_lim hx
  obtain ⟨E,c,h⟩ := low_power (A:=A) hB hD np ep yp bn cn dn ml ms tiny
  refine ⟨E,c,fun t ht => ?_⟩
  apply (abs_sub_le _ (predict A B C D (y*n) t) _).trans
  exact (add_le_add (h t ht) (mid_predict np ep hB hC dn sb sc xy bands t)).trans
    (by apply le_of_eq; ring)

#print axioms power_predictor
end Echo357
