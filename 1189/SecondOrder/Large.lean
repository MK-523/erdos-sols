import SecondAlgebra
import TailBridge

/-! Explicit conditions for absorbing the combinatorial error and for restricting
the prime sum to p ≤ n+1. -/
noncomputable section
namespace E1189.Second
open Finset
set_option maxHeartbeats 1600000

theorem large_scale {v z u A T C : ℝ} (hv : 24 ≤ v)
    (hz : 0 ≤ z) (hz' : z^2 = v)
    (hu : 0 ≤ u) (hA : 0 ≤ A) (hT : 0 < T)
    (he : u*z = T) (hc : v^6 ≤ A*C)
    (hv' : C*(28+T)/T ≤ v) :
    28*v^2 + u*(6+v) ≤ u*A*(1/v)^2 ∧ 3*A ≤ u*A^2 := by
  have vp : 0 < v := by linarith
  have z1 : 1 ≤ z := by nlinarith
  have h : u ≤ T := by linarith [mul_le_mul_of_nonneg_left z1 hu]
  have m : (28+u)*v^5 ≤ T*A := by
    apply le_of_mul_le_mul_right _ vp
    have m₁ := mul_le_mul_of_nonneg_left hc (show 0 ≤ 28+T by linarith)
    have m₂ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hT).mp hv') hA
    linarith only [m₁,m₂,mul_le_mul_of_nonneg_right h (pow_nonneg vp.le 6)]
  have hm := absorb hv hz hz' hu hA he m
  have h1 : 1/v ≤ 1 := (div_le_iff₀ vp).mpr (by linarith)
  have h2 : (1/v)^2 ≤ 1 := by nlinarith [show 0 ≤ 1/v by positivity]
  have ub : 3 ≤ u*A := by
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hu hA)
    linarith only [h3,hm,hv,sq_nonneg (v-1),mul_nonneg hu (show 0 ≤ 6+v by linarith)]
  exact ⟨hm, by linarith only [mul_le_mul_of_nonneg_left ub hA]⟩

theorem log_gap {x y v : ℝ} (hv : 0 < v) (hy : 0 < y) (h : x*(1/v)^2 ≤ y) :
    x/y ≤ v^2 := by
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)] at h
  rw [div_le_iff₀ hy]
  linarith only [h]

theorem scaled_coef {b t z v w : ℝ} :
    1 + coef (3-2*b/t+z) v w/2+(1/v)/3 =
    1+(-(1/2)*w+(1/2)*z+11/6-b/t)/v := by
  unfold coef
  ring

theorem log_slow {v w C : ℝ} (hw : w ≤ v*C) (hv : 0 ≤ v)
    (hh : 16*C ≤ v) : 16*w ≤ v^2 := by
  linarith only [hw,mul_le_mul_of_nonneg_left hh hv]

end E1189.Second
