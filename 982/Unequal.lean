import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The unequal-arm estimate for Erdős 982

This module checks the square completions in (8) of Uniform4155.md and the
two alternatives used by its rectangle test. It assumes the preceding
inequalities from the geometric count. All variables are in unscaled units.
-/

namespace Erdos982.Unequal

/-- The error at the exclusive block after a one-arm cut. -/
noncomputable def error (a b d z : ℝ) : ℝ :=
  -5*a*z/2 + 5*(max (a+b) 0)^2/4 + (b-d-z)^2/4

/-- The extra suffix charge on the opposite two lists. -/
noncomputable def extra (a b d : ℝ) : ℝ :=
  max 0 (d*(a/2 - b/2 - d/4))

/-- Equation (8). The notation b,d represents the nonnegative e₁,e₂.
No upper bounds on those errors or on the imbalance z are needed here. -/
theorem unequal_arms {a b d z V R : ℝ}
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hz : 0 ≤ z)
    (hV : V + error a b d z ≤ 0) (hR : R ≤ -extra a b d) :
    V ≤ z^2 ∧ V + 3*R ≤ (z-(b+d))^2 + 5*(b+d)^2/28 := by
  unfold error at hV
  unfold extra at hR
  by_cases h : 0 ≤ a+b
  · rw [max_eq_left h] at hV
    have hr : R ≤ -(d*(a/2 - b/2 - d/4)) :=
      hR.trans (neg_le_neg (le_max_right _ _))
    constructor
    · linarith only [hV, mul_nonneg hb hz, mul_nonneg hd hz,
        sq_nonneg (b-d), sq_nonneg (a+b-z)]
    · linarith only [hV, hr, sq_nonneg (a+b-z+3*d/5), sq_nonneg (5*b-2*d)]
  · have ha : a ≤ 0 := by linarith only [h, hb]
    have hr : R ≤ 0 := by
      exact hR.trans (neg_nonpos.mpr (le_max_left _ _))
    have hv : V ≤ 0 := by
      linarith only [hV, mul_nonpos_of_nonpos_of_nonneg ha hz,
        sq_nonneg (max (a+b) 0), sq_nonneg (b-d-z)]
    constructor
    · exact hv.trans (sq_nonneg z)
    · linarith only [hv, hr, sq_nonneg (z-(b+d)), sq_nonneg (b+d)]

/-- The two real alternatives checked on each rectangle, after the
monotone replacements in the note. V, L and e here mean V₀, L₀ and e₀. -/
theorem alternatives {V L e z t : ℝ} (he : 0 ≤ e) (hz : 0 ≤ z) (ht : z ≤ t)
    (hL : L ≤ -z^2/4) (hV : V ≤ z^2)
    (hT : V ≤ (z-e)^2 + 5*e^2/28) :
    V ≤ (33/56 : ℝ)^2 * e^2 ∨
      (e ≤ t ∧ V - 5*e^2/28 ≤ (t-e)^2 ∧
        (V - 5*e^2/28)*t^2 ≤ -4*L*(t-e)^2) := by
  rcases le_total z e with h | h
  · left
    rcases le_total z (33*e/56) with h' | h'
    · have hp := mul_nonneg (sub_nonneg.mpr h') (add_nonneg (hz.trans h') hz)
      linarith only [hp, hV]
    · have hp := mul_nonneg (sub_nonneg.mpr h')
        (add_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (h'.trans h)))
      linarith only [hp, hT]
  · right
    have hez := sub_nonneg.mpr h
    have ht' : 0 ≤ t := hz.trans ht
    have hT' : V - 5*e^2/28 ≤ (z-e)^2 := by linarith only [hT]
    refine ⟨h.trans ht, hT'.trans ?_, ?_⟩
    · exact pow_le_pow_left₀ hez (sub_le_sub_right ht _) 2
    · have hp : (z-e)*t ≤ z*(t-e) := by
        linarith only [mul_nonneg he (sub_nonneg.mpr ht)]
      calc
        _ ≤ (z-e)^2*t^2 := mul_le_mul_of_nonneg_right hT' (sq_nonneg _)
        _ = ((z-e)*t)^2 := by ring
        _ ≤ (z*(t-e))^2 := pow_le_pow_left₀ (mul_nonneg hez ht') hp 2
        _ = z^2*(t-e)^2 := by ring
        _ ≤ -4*L*(t-e)^2 := mul_le_mul_of_nonneg_right (by linarith only [hL]) (sq_nonneg _)

#print axioms unequal_arms
#print axioms alternatives

end Erdos982.Unequal
