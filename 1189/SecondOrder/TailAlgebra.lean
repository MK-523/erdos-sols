import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A summable majorant for the moments of the prime-power gains. -/
noncomputable section
namespace E1189.Second
open Finset
set_option maxHeartbeats 1200000

theorem reciprocal_step {u v : ℝ} (hu : 1 ≤ u) (hv : 0 ≤ v) (e : v^2=u^2+1) :
    1/(u^3) ≤ 6*(1/u-1/v) := by
  have up : 0 < u := by linarith
  have vp : 0 < v := by nlinarith
  have vu : v ≤ 2*u := by nlinarith
  have u2 : 0 < v+u := by positivity
  have s := mul_le_mul vu (show v+u ≤ 3*u by linarith) u2.le (by positivity)
  have h : 1/u-1/v = 1/(u*v*(v+u)) := by
    field_simp
    linarith only [e]
  rw [h, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right s up.le]

theorem point_moment {u k y g B : ℝ} (hu : 1 ≤ u) (hk : 0 ≤ k)
    (hy : 0 ≤ y) (hg : 0 < g) (hB : 0 ≤ B)
    (hg' : g*u^2 ≤ 1) (hy' : y^2*g = 1) (hb : k^3 ≤ y*B) :
    g^2*(1+k^3) ≤ (1+B)*(1/u^3) := by
  have up : 0 < u := by linarith
  have h1 : g * u ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left (show u ≤ u^2 by nlinarith) hg.le]
  have h2 : g*u*y ≤ 1 := by
    have e : (g*u*y)^2 = g*u^2 := by
      linarith only [congrArg (fun t => t*(g*u^2)) hy']
    nlinarith
  have h3 : g^2*u^3 ≤ 1 := by
    linarith only [mul_le_mul h1 hg' (by positivity) (by norm_num)]
  have h4 : g^2*u^3*y ≤ 1 := by
    linarith only [mul_le_mul h2 hg' (by positivity) (by norm_num)]
  rw [← mul_div_assoc, mul_one,le_div_iff₀ (by positivity)]
  linarith only [h3,mul_le_mul_of_nonneg_right h4 hB,
    mul_le_mul_of_nonneg_left hb (show 0 ≤ g^2*u^3 by positivity)]

theorem sum_tail (f u : ℕ → ℝ) {B : ℝ} (hb : 0 ≤ B)
    (hu : ∀ j, 1 ≤ u j)
    (hf : ∀ j, f j ≤ B*(1/u j-1/u (j+1))) (m n : ℕ) :
    (∑ j ∈ range n, f (m+j)) ≤ B / u m := by
  have H := sum_le_sum (s:=range n) fun j _ => hf (m+j)
  simp only [Nat.add_assoc,← mul_sum,sum_range_sub'] at H
  rw [Nat.add_zero] at H
  have hn : 0 ≤ 1 / u (m+n) := by have := hu (m+n); exact one_div_nonneg.mpr (by linarith)
  rw [div_eq_mul_one_div B]
  linarith only [H,mul_nonneg hb hn]

theorem linear_moment {x : ℝ} (hx : 0 ≤ x) : x ≤ 1+x^3 := by
  by_cases h : x ≤ 1
  · linarith [pow_nonneg hx 3]
  · have m : 1 ≤ x^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left m hx]

end E1189.Second
