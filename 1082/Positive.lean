import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Additional local inequality of Positive.md, in raw sums. -/
namespace Erdos1082
open Finset
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

private theorem scalar_sign (x r w h z : R) (hx : -x ≤ x^2)
    (hw : 0 ≤ w) (hw' : w < 1) (hh : 0 < h) (hz : 0 ≤ z) :
    2*(1-w)*h*z*(x*r) ≤
      (1-w)*h^2*(x^2+w*x) + z^2*(r^2-w*(max r 0)^2) := by
  have hb : 0 < 1-w := by linarith
  by_cases hr : 0 ≤ r
  · rw [max_eq_left hr]
    by_cases hxp : 0 ≤ x
    · have e := mul_nonneg hb.le (sq_nonneg (h*x-z*r))
      have f : 0 ≤ (1-w)*h^2*w*x := mul_nonneg (mul_nonneg (mul_nonneg hb.le (sq_nonneg h)) hw) hxp
      linarith only [e, f]
    · have hf : 0 ≤ x^2+w*x := by
        have e := mul_nonneg hb.le (neg_nonneg.mpr (le_of_not_ge hxp))
        linarith
      have e := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hxp) hr
      have g := mul_nonpos_of_nonneg_of_nonpos
        (show 0 ≤ 2*(1-w)*h*z by exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hb.le) hh.le) hz) e
      have q : 0 ≤ (1-w)*h^2*(x^2+w*x) := mul_nonneg (mul_nonneg hb.le (sq_nonneg h)) hf
      have p : 0 ≤ z^2*(1-w)*r^2 := mul_nonneg (mul_nonneg (sq_nonneg z) hb.le) (sq_nonneg r)
      linarith only [g,q,p]
  · rw [max_eq_right (le_of_not_ge hr)]
    have e := sq_nonneg ((1-w)*h*x-z*r)
    have hv : 0 ≤ x^2+x := by linarith
    have f : 0 ≤ (1-w)*w*h^2*(x^2+x) := mul_nonneg (mul_nonneg (mul_nonneg hb.le hw) (sq_nonneg h)) hv
    linarith only [e, f]

/-- For X equal to degree minus three, hx follows from degree_gap in Moment.lean.
h can be taken to be (1 - w*l) times the sum of r² for any lower bound
l on the positive share of that second moment. -/
theorem positive_variance {ι : Type*} (S : Finset ι) (X r : ι → R) (w h : R)
    (hx : ∀ i ∈ S, -(X i) ≤ (X i)^2)
    (hw : 0 ≤ w) (hw' : w < 1) (hh : 0 < h)
    (hr : ∑ i ∈ S, ((r i)^2-w*(max (r i) 0)^2) ≤ h) :
    (1-w)*(max (∑ i ∈ S, X i*r i) 0)^2 ≤
      h*(∑ i ∈ S, ((X i)^2+w*X i)) := by
  let v := ∑ i ∈ S, X i*r i
  have hb : 0 < 1-w := by linarith
  let z := (1-w)*max v 0
  have hz : 0 ≤ z := mul_nonneg hb.le (le_max_right _ _)
  have hsum := sum_le_sum (s := S) (fun i hi =>
      scalar_sign (X i) (r i) w h z (hx i hi) hw hw' hh hz)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at hsum
  have he := mul_le_mul_of_nonneg_left hr (sq_nonneg z)
  have hp : max v 0 * v = (max v 0)^2 := by
    rcases le_total v 0 with hv|hv
    · rw [max_eq_right hv]; ring
    · rw [max_eq_left hv]; ring
  apply le_of_mul_le_mul_left _ (mul_pos hb hh)
  have hf := congrArg (fun q => 2*(1-w)^2*h*q) hp
  dsimp only [z,v] at hsum he hf
  linarith only [hsum, he, hf]

end Erdos1082
