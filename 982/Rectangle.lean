import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Real interval transfers in the long case of Erdős problem 982

This file gives the algebraic implications used to bound each rectangle
from (6)–(8). The numerical subdivision and tests of the individual leaves
are separate. All variables here are unscaled reals. The integer program
scales V by 4N² and L by 16N².
-/

noncomputable section

namespace Erdos982.Rectangle

/-- Transfer from a rejected endpoint in the interval calculation to a strict
lower bound on u. The difference in (6) decreases on the restricted interval
m ≤ u ≤ W when 2m ≤ 2c - x. -/
theorem rejected_endpoint {c x m u w U W : ℝ}
    (hderiv : 2*m ≤ 2*c - x) (hmu : m ≤ u) (huw : u ≤ w)
    (hwW : w ≤ W) (hW : W ≤ 2*m) (hU : U ≤ W)
    (hsix : (2*u-w)^2 ≤ (4*c - 2*x)*(u-m) + 3*(u-m)^2)
    (hreject : (4*c - 2*x)*(U-m) + 3*(U-m)^2 < (2*U-W)^2) :
    U < u := by
  by_contra! h
  have h₁ : 0 ≤ 4*u-w-W := by linarith only [hmu,hW,hwW]
  have h₂ : 0 ≤ 4*c - 2*x - 6*m + 4*W - U - u := by
    linarith only [hderiv,hmu,huw,hwW,hU]
  linarith only [hsix,hreject,
    mul_nonneg (sub_nonneg.mpr hwW) h₁, mul_nonneg (sub_nonneg.mpr h) h₂]

#print axioms rejected_endpoint


/-- The unscaled polynomial from the exclusive block. -/
def V (A B c u w ℓ : ℝ) : ℝ :=
  A + B*u + (c-3*u)*(w-u) - (w-u)^2/4 + (c-w/2)*ℓ - ℓ^2/4

/-- The lower bound for V on a rectangle after the transfer from (6). -/
theorem V_lower {A B c u w ℓ U W L : ℝ}
    (hU : U ≤ u) (hu : u ≤ w) (hw : w ≤ W) (hL : 0 ≤ L) (hl : L ≤ ℓ)
    (hc : w+ℓ ≤ 2*c) (hs : c ≤ 3*U) (hd : 0 ≤ 2*(B-c) - 5*W + 11*U) :
    V A B c U W L ≤ V A B c u w ℓ := by
  have h₁ : 0 ≤ c-w/2-(ℓ+L)/4 := by linarith only [hc,hl]
  have h₂ : 0 ≤ B-c-5*w/2+11*(u+U)/4 := by linarith only [hd,hw,hU]
  have h₃ : 0 ≤ 3*U-c+(W+w-2*U)/4+L/2 := by linarith only [hs,hU,hu,hw,hL]
  unfold V
  linarith only [mul_nonneg (sub_nonneg.mpr hl) h₁, mul_nonneg (sub_nonneg.mpr hU) h₂,
    mul_nonneg (sub_nonneg.mpr hw) h₃]

/-- Twice the minimizer of the quadratic in ℓ, clipped to the interval. -/
def clipped (c w lo hi : ℝ) : ℝ := min (2*hi) (max (2*lo) (3*w-c))

theorem clipped_lower {ℓ lo hi c w : ℝ} (hlo : lo ≤ ℓ) (hhi : ℓ ≤ hi) :
    (c-3*w)*(clipped c w lo hi/2) + (clipped c w lo hi/2)^2 ≤ (c-3*w)*ℓ + ℓ^2 := by
  unfold clipped
  rcases le_total (3*w-c) (2*lo) with h|h
  · rw [max_eq_left h, min_eq_right (show 2*lo ≤ 2*hi by linarith)]
    have hs : 0 ≤ c-3*w+ℓ+lo := by linarith
    linarith only [mul_nonneg (sub_nonneg.mpr hlo) hs]
  rw [max_eq_right h]
  rcases le_total (2*hi) (3*w-c) with h'|h'
  · rw [min_eq_left h']
    have hs : 0 ≤ 3*w-c-ℓ-hi := by linarith
    linarith only [mul_nonneg (sub_nonneg.mpr hhi) hs]
  rw [min_eq_right h']
  linarith only [sq_nonneg (ℓ-(3*w-c)/2)]

/-- The radius-block polynomial with the full truncated loss allowed. -/
def L (A B c w ℓ : ℝ) : ℝ :=
  A+B*w+(c-3*w)*ℓ+ℓ^2-5*(max 0 (3*ℓ-2*w))^2/16

/-- Transfer the bound for L to a rectangle using the clipped minimum.
The factor of 16 is the same as in the integer calculation. -/
theorem L_lower {A B c w ℓ w₀ lo hi : ℝ}
    (hw : w₀ ≤ w) (hlo : lo ≤ ℓ) (hhi : ℓ ≤ hi) (hB : 3*ℓ ≤ B) :
    16*(A+B*w₀) + 8*(c-3*w₀)*clipped c w₀ lo hi + 4*(clipped c w₀ lo hi)^2
      - 5*(max 0 (3*hi-2*w₀))^2 ≤ 16*L A B c w ℓ := by
  have hm : max 0 (3*ℓ-2*w) ≤ max 0 (3*hi-2*w₀) :=
    max_le_max (le_refl _) (by linarith only [hw,hhi])
  have hs : 0 ≤ max 0 (3*hi-2*w₀) + max 0 (3*ℓ-2*w) :=
    add_nonneg (le_max_left _ _) (le_max_left _ _)
  unfold L
  linarith only [clipped_lower (c := c) (w := w₀) hlo hhi,
    mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hB),
    mul_nonneg (sub_nonneg.mpr hm) hs]

#print axioms V_lower
#print axioms L_lower

/-- Residual in (6), with m kept as an independent parameter. -/
def R (c x m u w : ℝ) : ℝ :=
  (2*u-w)^2/4 - (c-x/2)*(u-m) - 3*(u-m)^2/4

/-- Endpoint transfer for the second, coupled inequality of (8).
The signs required below follow from the global bounds on u,w,ℓ,z.
In particular U is the last rejected value at width W. -/
theorem coupled_V_lower {A B c x m u w ℓ U W lo z : ℝ}
    (hU : U ≤ u) (hu : u ≤ w) (hw : w ≤ W) (hl : lo ≤ ℓ)
    (hc : W+ℓ ≤ 2*c) (hs : c - 9*U/2 + 2*z - ℓ/2 ≤ 0)
    (hd : 0 ≤ B-c+3*U/2-22*(W-U)/7-3*(c-x/2)+9*m/2-2*z)
    (hR : 0 ≤ R c x m U W)
    (hpoly : V A B c u w ℓ + 3*R c x m u w ≤ (z-(w-u))^2 + 5*(w-u)^2/28) :
    V A B c U W lo ≤ (z-(W-U))^2 + 5*(W-U)^2/28 := by
  have h₁ : 0 ≤ c-W/2-(ℓ+lo)/4 := by linarith only [hc,hl]
  have h₂ : 0 ≤ 9*u/2-c+19*((w+W)/2-u)/14-2*z+ℓ/2 := by
    linarith only [hU,hu,hw,hs]
  have h₃ : 0 ≤ B-c+3*(U+u)/4-22*(W-(U+u)/2)/7-3*(c-x/2)+9*m/2-2*z := by
    linarith only [hU,hd]
  unfold V R at hpoly
  unfold R at hR
  unfold V
  linarith only [hpoly, hR, mul_nonneg (sub_nonneg.mpr hl) h₁,
    mul_nonneg (sub_nonneg.mpr hw) h₂, mul_nonneg (sub_nonneg.mpr hU) h₃]

#print axioms coupled_V_lower

end Erdos982.Rectangle

end
