import TailBounds
import DualAverage

/-! Bounds on the centered moments in the finite optimization. -/
noncomputable section
namespace E1189.Second
open Finset
set_option maxHeartbeats 1000000
variable {g u : ℕ → ℝ} {L : ℝ → ℝ} {B : ℝ}

theorem moment_input (h : Gains g (fun j => L (g j)) u B) (n : ℕ) {d : ℝ}
    (ht : tailConstant g (fun j => L (g j)) B/u (n+1) ≤ d^2) :
    Dual.momentConditions g L n (tau g) (beta g (fun j => L (g j))) d ((B/u 0)/tau g) := by
  refine ⟨?_,(h.shifted _).trans ht,h.cubic _⟩
  have hp := h.tau_pos
  rw [← sum_div]
  have e : (∑ j ∈ range (n+1), (g j)^2)/tau g - 1 =
      ((∑ j ∈ range (n+1), (g j)^2) - tau g)/tau g := by
    rw [sub_div,div_self hp.ne']
  rw [e,abs_div,abs_of_pos hp]
  apply le_trans (div_le_div_of_nonneg_right (h.tau_error _) hp.le)
  refine le_trans ?_ ht
  have v : 0 ≤ u (n+1) := zero_le_one.trans (h.one _)
  rw [div_right_comm]
  apply div_le_div_of_nonneg_right _ v
  unfold tailConstant
  apply div_le_div_of_nonneg_right _ hp.le
  exact le_mul_of_one_le_left h.nn (le_add_of_nonneg_right (abs_nonneg _))

theorem truncation {u T C v x : ℝ} (hv : 0 < v) (hx : 0 ≤ x) (hu : x ≤ u)
    (hC : 0 ≤ T) (hxv : v^3 ≤ x*C) (hT : C*T ≤ v) :
    T/u ≤ (1/v)^2 := by
  have up : 0 < u := by
    by_contra! h
    have e : x = 0 := by linarith
    rw [e,zero_mul] at hxv
    linarith only [hxv,show 0 < v^3 by positivity]
  rw [div_pow,one_pow,div_le_div_iff₀ up (by positivity)]
  apply le_of_mul_le_mul_right _ hv
  linarith only [mul_le_mul_of_nonneg_left hxv hC,
    mul_le_mul_of_nonneg_left hT hx,mul_le_mul_of_nonneg_right hu hv.le]

end E1189.Second
