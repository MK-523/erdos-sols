import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two quadratic bounds for the coefficient 831/2000

The first bound excludes u ≤ 0.2305. The second excludes the case in which
both ends are short, on the full interval from 0.355 to 0.417037.
All variables are real. The two branches in each proof correspond to the
two possible choices of the minimum in the second tangent term.
-/

noncomputable section

namespace Erdos982.Simple

def c : ℝ := 831 / 2000
def g : ℝ := 1/2 - c
def x : ℝ := 417037 / 1000000
def lo : ℝ := 461 / 2000
def hi : ℝ := 24241 / 100000

def D (H : ℝ) : ℝ := (1-c-H/2)^2 + 4*g^2 - (1-H)^2/2
def tangent (v p : ℝ) : ℝ := 2*p*v - p^2

def R (u H b : ℝ) : ℝ := 1-x-u-3*H/4-b/4
def S (u H b : ℝ) : ℝ := 1-x-u+g-H-b/2

def initialScore (u H b : ℝ) : ℝ :=
  D H + 5*b^2/4 + (R u H b)^2 + 2*tangent (min (R u H b) (S u H b)) (7/200)

/-- Complete both squares in each branch. No restriction on H or b is needed. -/
theorem initial_positive (H b : ℝ) : 0 < initialScore lo H b := by
  unfold initialScore
  rcases le_total (R lo H b) (S lo H b) with h | h
  · rw [min_eq_left h]
    unfold D tangent R lo x g c
    linarith only [sq_nonneg (H + 3*b/5 - 436389/1250000),
      sq_nonneg (b - 66929/2000000)]
  · rw [min_eq_right h]
    unfold D tangent R S lo x g c
    linarith only [sq_nonneg (H + 3*b/5 - 506389/1250000),
      sq_nonneg (b - 235787/6000000)]

/-- On the parameter range in the count the score at u ≤ lo can only increase. -/
theorem initial_lower {u H b : ℝ} (hH : H ≤ x) (hb : b ≤ 12/100)
    (hscore : initialScore u H b ≤ 0) : lo < u := by
  by_contra! hu
  have hR0 : 0 ≤ R lo H b := by
    unfold R lo x
    unfold x at hH
    linarith only [hH, hb]
  have hR : R lo H b ≤ R u H b := by unfold R; linarith only [hu]
  have hS : S lo H b ≤ S u H b := by unfold S; linarith only [hu]
  have hmin := min_le_min hR hS
  have hsq : (R lo H b)^2 ≤ (R u H b)^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hR) (add_nonneg hR0 (hR0.trans hR))]
  have hpos := initial_positive H b
  unfold initialScore tangent at hpos hscore
  linarith only [hpos, hscore, hmin, hsq]

def shortR (H b : ℝ) : ℝ := 1-hi-7*H/4-b/4
def shortS (H b : ℝ) : ℝ := 1-hi+g-2*H-b/2

def bothScore (H b : ℝ) : ℝ :=
  D H + 3*b^2/4 + tangent (shortR H b) (1/25) +
    2*tangent (min (shortR H b) (shortS H b)) (3/250)

/-- Complete the square in b, then bound the concave quadratic in H
from below by the line joining the two endpoint values. -/
theorem both_positive {H : ℝ} (b : ℝ) (hlo : 355/1000 ≤ H) (hhi : H ≤ x) :
    0 < bothScore H b := by
  have hprod := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
  unfold x at hhi hprod
  unfold bothScore
  rcases le_total (shortR H b) (shortS H b) with h | h
  · rw [min_eq_left h]
    unfold D tangent shortR hi g c
    linarith only [sq_nonneg (b - 8/375), hprod, hlo, hhi]
  · rw [min_eq_right h]
    unfold D tangent shortR shortS hi g c
    linarith only [sq_nonneg (b - 11/375), hprod, hlo, hhi]

#print axioms initial_positive
#print axioms initial_lower
#print axioms both_positive

end Erdos982.Simple
