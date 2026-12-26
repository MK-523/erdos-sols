import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A coupled estimate for the two outside lists

This file proves inequality (6) in the accompanying note from the geometric
charging hypotheses. The hypotheses are stated for individual rows of each
list and for the assigned chords between two suffixes. All constants are
parameters. In particular, no coefficient is hardcoded into the argument.

The indices below run from the *end* of each exclusive arm, starting at zero.
Each count has been multiplied by ν = 1/n. A row contributes its normalized
gain times ν to the normalized total.
-/

noncomputable section

namespace Erdos982.Coupled

/-- The polynomial in the basic count at one support. -/
def D (c H : ℝ) : ℝ :=
  (1 - c - H / 2)^2 + 4 * (1 / 2 - c)^2 - (1 - H)^2 / 2

/-- Part of the suffix contribution before the penalty. -/
def rowPoly (A s : ℝ) : ℝ := s * (A - s)

/-- Passing from integer suffix lengths to real ones. On each grid interval,
one endpoint, with the discrete correction, suffices. -/
theorem real_suffix {ν A s B : ℝ} {N : ℕ}
    (hν : 0 < ν) (hs : 0 ≤ s) (hsN : s ≤ N * ν)
    (hgrid : ∀ k : ℕ, k ≤ N → rowPoly (A + ν) (k * ν) ≤ B) :
    rowPoly A s ≤ B := by
  induction N with
  | zero =>
    have h0 := hgrid 0 (le_refl _)
    simp only [Nat.cast_zero, zero_mul] at hsN h0
    rw [le_antisymm hsN hs]
    simpa only [rowPoly, zero_mul] using h0
  | succ N ih =>
    by_cases low : s ≤ N * ν
    · exact ih low (fun k hk => hgrid k (Nat.le_succ_of_le hk))
    have ha := hgrid N (Nat.le_succ _)
    have hb := hgrid (N + 1) (le_refl _)
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hb hsN
    have hn : 0 ≤ (N : ℝ) * ν := mul_nonneg (Nat.cast_nonneg _) hν.le
    unfold rowPoly at ha hb ⊢
    by_cases mid : A ≤ s + N * ν
    · linarith only [ha, mul_nonneg hn hν.le,
        mul_nonneg (sub_nonneg.mpr (le_of_not_ge low)) (sub_nonneg.mpr mid)]
    · have h : 0 ≤ A - s - N * ν := by linarith only [mid]
      have h' : 0 ≤ ν - (s - N * ν) := by linarith only [hsN]
      linarith only [hb, mul_nonneg h h', mul_nonneg hν.le hs]

/-- The continuous two-arm objective. -/
def score (v₁ v₂ w₁ w₂ s₁ s₂ : ℝ) : ℝ :=
  rowPoly (2*v₁ - w₁) s₁ + rowPoly (2*v₂ - w₂) s₂ + s₁*s₂

theorem two_real_suffixes {ν v₁ v₂ w₁ w₂ B s₁ s₂ : ℝ} {N₁ N₂ : ℕ}
    (hν : 0 < ν) (hn₁ : v₁ = N₁ * ν) (hn₂ : v₂ = N₂ * ν)
    (h₁ : 0 ≤ s₁) (h₁' : s₁ ≤ v₁) (h₂ : 0 ≤ s₂) (h₂' : s₂ ≤ v₂)
    (hgrid : ∀ i : ℕ, i ≤ N₁ → ∀ j : ℕ, j ≤ N₂ →
      rowPoly (2*v₁ - w₁ + ν) (i * ν) +
      rowPoly (2*v₂ - w₂ + ν) (j * ν) + (i * ν) * (j * ν) ≤ B) :
    score v₁ v₂ w₁ w₂ s₁ s₂ ≤ B := by
  have hfirst (j : ℕ) (hj : j ≤ N₂) :
      rowPoly (2*v₁ - w₁ + j * ν) s₁ ≤ B - rowPoly (2*v₂ - w₂ + ν) (j * ν) := by
    apply real_suffix hν h₁ (h₁'.trans hn₁.le)
    intro i hi
    have h := hgrid i hi j hj
    unfold rowPoly at h ⊢
    linarith only [h]
  have hsecond : rowPoly (2*v₂ - w₂ + s₁) s₂ ≤ B - rowPoly (2*v₁ - w₁) s₁ := by
    apply real_suffix hν h₂ (h₂'.trans hn₂.le)
    intro j hj
    have h := hfirst j hj
    unfold rowPoly at h ⊢
    linarith only [h]
  unfold score
  unfold rowPoly at hsecond ⊢
  linarith only [hsecond]

/-- Choose suffixes of the two arms, allowing arbitrary imbalance in their sizes. -/
theorem choose_suffixes {v₁ v₂ w₁ w₂ : ℝ}
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (hw₁ : v₁ ≤ w₁) (hw₂ : v₂ ≤ w₂)
    (hsize : w₁ + w₂ ≤ 2*(v₁ + v₂)) :
    ∃ s₁ s₂ : ℝ, 0 ≤ s₁ ∧ s₁ ≤ v₁ ∧ 0 ≤ s₂ ∧ s₂ ≤ v₂ ∧
      (2*(v₁ + v₂) - (w₁ + w₂))^2 / 4 ≤ score v₁ v₂ w₁ w₂ s₁ s₂ := by
  let h := (2*(v₁ + v₂) - (w₁ + w₂)) / 2
  have hh : 0 ≤ h := by unfold h; linarith
  by_cases h₂ : v₂ < h
  · refine ⟨h + (w₂-v₂)/2, v₂, by linarith, ?_, hv₂, le_refl _, ?_⟩
    · unfold h at *; linarith
    · have sign := mul_nonneg (sub_nonneg.mpr hw₂) (sub_nonneg.mpr h₂.le)
      unfold score rowPoly
      unfold h at sign ⊢
      linarith only [sign, sq_nonneg (w₂ - v₂)]
  by_cases h₁ : v₁ < h
  · refine ⟨v₁, h + (w₁-v₁)/2, hv₁, le_refl _, by linarith, ?_, ?_⟩
    · unfold h at *; linarith
    · have sign := mul_nonneg (sub_nonneg.mpr hw₁) (sub_nonneg.mpr h₁.le)
      unfold score rowPoly
      unfold h at sign ⊢
      linarith only [sign, sq_nonneg (w₁ - v₁)]
  refine ⟨h, h, hh, le_of_not_gt h₁, hh, le_of_not_gt h₂, ?_⟩
  apply le_of_eq
  unfold score rowPoly h
  ring

/-- Extra contribution available if arm 1 is sufficiently long. -/
def bonus (v₁ v₂ w₁ w₂ : ℝ) : ℝ :=
  max 0 ((w₂-v₂) * ((v₁-v₂)/2 - (w₁-v₁)/2 - (w₂-v₂)/4))

/-- The stronger asymmetric suffix choice. Because the labels were arbitrary,
one can select the orientation of the two arms before applying this lemma. -/
theorem choose_bonus {v₁ v₂ w₁ w₂ : ℝ}
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (hw₁ : v₁ ≤ w₁) (hw₂ : v₂ ≤ w₂)
    (hsize : w₁ + w₂ ≤ 2*(v₁ + v₂)) :
    ∃ s₁ s₂ : ℝ, 0 ≤ s₁ ∧ s₁ ≤ v₁ ∧ 0 ≤ s₂ ∧ s₂ ≤ v₂ ∧
      (2*(v₁ + v₂) - (w₁ + w₂))^2 / 4 + bonus v₁ v₂ w₁ w₂ ≤
        score v₁ v₂ w₁ w₂ s₁ s₂ := by
  unfold bonus
  by_cases h : (w₂-v₂) * ((v₁-v₂)/2 - (w₁-v₁)/2 - (w₂-v₂)/4) ≤ 0
  · rw [max_eq_left h, add_zero]
    exact choose_suffixes hv₁ hv₂ hw₁ hw₂ hsize
  rw [max_eq_right (le_of_not_ge h)]
  have hd : v₂ ≤ v₁ := by
    by_contra! hv
    apply h
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hw₂) (by linarith)
  refine ⟨(v₁+v₂-(w₁-v₁))/2, v₂, by linarith, by linarith, hv₂, le_refl _, ?_⟩
  apply le_of_eq
  unfold score rowPoly
  ring

/-- A one-step version of the midpoint estimate, telescoping over a suffix. -/
theorem midpoint {ν a : ℝ} (hν : 0 ≤ ν) :
    ν * max (a - ν/2) 0 + (max (a - ν) 0)^2/2 ≤ (max a 0)^2/2 := by
  rcases le_total a 0 with h|h
  · rw [max_eq_right h, max_eq_right (show a - ν / 2 ≤ 0 by linarith),
        max_eq_right (show a - ν ≤ 0 by linarith)]
    simp
  rw [max_eq_left h]
  rcases le_total ν a with ha|ha
  · rw [max_eq_left (show 0 ≤ a - ν/2 by linarith), max_eq_left (sub_nonneg.mpr ha)]
    apply le_of_eq
    ring
  rw [max_eq_right (sub_nonpos.mpr ha)]
  rcases le_total (a - ν/2) 0 with hb|hb
  · rw [max_eq_right hb]
    linarith only [sq_nonneg a]
  rw [max_eq_left hb]
  linarith only [sq_nonneg (a - ν)]


/-- The charge at row i from the end. Here k is the normalized threshold
from the outside list and C is the count of extra assigned cross-arm chords.
The old lower bound is subtracted before multiplying by ν. -/
def rowGain (ν v w k C i : ℝ) : ℝ :=
  ν * (max (k + (v - i * ν) + C - w) 0 - max (k - (v - i * ν)) 0)

/-- One reversed-index row contributes the cross chords, a linear term,
and a penalty bounded by the difference of two adjacent squares. -/
theorem one_row {ν v w k C a i : ℝ} (hν : 0 ≤ ν) (hk : v - a + ν/2 ≤ k) :
    ν * (2*(v - i*ν) - w) + ν*C + (max (a - (i+1)*ν) 0)^2/2 ≤
      rowGain ν v w k C i + (max (a - i*ν) 0)^2/2 := by
  have hw : max (k - (v - i*ν)) 0 ≤ k - (v - i*ν) + max (a - i*ν - ν/2) 0 := by
    apply max_le
    · linarith only [le_max_right (a - i*ν - ν/2) (0:ℝ)]
    · linarith only [hk, le_max_left (a - i*ν - ν/2) (0:ℝ)]
  have hnew := le_max_left (k + (v - i*ν) + C - w) (0:ℝ)
  have hm := midpoint (a := a - i*ν) hν
  rw [show a - (i+1)*ν = a - i*ν - ν by ring]
  unfold rowGain
  linarith only [hm, mul_le_mul_of_nonneg_left hw hν, mul_le_mul_of_nonneg_left hnew hν]

/-- The normalized cross contribution of the last r rows. -/
def crossTotal (ν : ℝ) (C : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ i ∈ Finset.range r, ν * C i

def gainTotal (ν v w k : ℝ) (C : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ i ∈ Finset.range r, rowGain ν v w k (C i) i

/-- Sum the row estimate, retaining the unspent penalty in the induction. -/
theorem suffix_charge {ν v w k a : ℝ} (C : ℕ → ℝ)
    (hν : 0 ≤ ν) (hk : v - a + ν/2 ≤ k) (r : ℕ) :
    rowPoly (2*v - w + ν) (r*ν) + crossTotal ν C r - a^2/2 +
      (max (a - r*ν) 0)^2/2 ≤ gainTotal ν v w k C r := by
  induction r with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, sub_zero, rowPoly, crossTotal,
      gainTotal, Finset.range_zero, Finset.sum_empty]
    rcases le_total a 0 with ha|ha
    · rw [max_eq_right ha]
      linarith only [sq_nonneg a]
    · rw [max_eq_left ha]
      linarith
  | succ r ih =>
    have h := one_row (i := r) (C := C r) (w := w) hν hk
    unfold rowPoly crossTotal gainTotal at ih ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_succ]
    linarith only [ih, h]

/-- The support count allowing the two kinds of row charge used in Case 1.
For each suffix we assume the basic geometric inequality with the explicit
extra lower bound on later-target repetitions. -/
def Charged (ν c H v w k : ℝ) (C : ℕ → ℝ) (N : ℕ) : Prop :=
  ∀ i : ℕ, i ≤ N → D c H + (1-H)*ν/2 + gainTotal ν v w k C i ≤ 0

/-- Every chord joining these two suffixes is assigned to one of its endpoints. -/
def Covers (ν : ℝ) (C₁ C₂ : ℕ → ℝ) (N₁ N₂ : ℕ) : Prop :=
  ∀ i : ℕ, i ≤ N₁ → ∀ j : ℕ, j ≤ N₂ →
    (i*ν)*(j*ν) ≤ crossTotal ν C₁ i + crossTotal ν C₂ j

theorem joint_charge {ν c H T v₁ v₂ w₁ w₂ k₁ k₂ a₁ a₂ : ℝ}
    {N₁ N₂ : ℕ} {C₁ C₂ : ℕ → ℝ}
    (hν : 0 < ν) (hn₁ : v₁ = N₁ * ν) (hn₂ : v₂ = N₂ * ν)
    (hw₁ : v₁ ≤ w₁) (hw₂ : v₂ ≤ w₂) (hsize : w₁ + w₂ ≤ 2*(v₁ + v₂))
    (hk₁ : v₁ - a₁ + ν/2 ≤ k₁) (hk₂ : v₂ - a₂ + ν/2 ≤ k₂)
    (h₁ : Charged ν c H v₁ w₁ k₁ C₁ N₁)
    (h₂ : Charged ν c T v₂ w₂ k₂ C₂ N₂)
    (hcross : Covers ν C₁ C₂ N₁ N₂) :
    (2*(v₁ + v₂) - (w₁ + w₂))^2 / 4 + bonus v₁ v₂ w₁ w₂ ≤
      -D c H - D c T - (2-H-T)*ν/2 + (a₁^2 + a₂^2)/2 := by
  have hv₁ : 0 ≤ v₁ := by rw [hn₁]; exact mul_nonneg (Nat.cast_nonneg _) hν.le
  have hv₂ : 0 ≤ v₂ := by rw [hn₂]; exact mul_nonneg (Nat.cast_nonneg _) hν.le
  obtain ⟨s₁,s₂,h1l,h1u,h2l,h2u,good⟩ := choose_bonus hv₁ hv₂ hw₁ hw₂ hsize
  apply good.trans
  apply two_real_suffixes hν hn₁ hn₂ h1l h1u h2l h2u
  intro i hi j hj
  have t₁ := suffix_charge (w := w₁) C₁ hν.le hk₁ i
  have t₂ := suffix_charge (w := w₂) C₂ hν.le hk₂ j
  linarith only [h₁ i hi, h₂ j hj, hcross i hi j hj, t₁, t₂,
    sq_nonneg (max (a₁ - i*ν) 0), sq_nonneg (max (a₂ - j*ν) 0)]


/-- Joint control of the penalties. The product term is the saving from
using the mass balance between the two supports. -/
theorem joint_penalty {q δ₁ δ₂ t : ℝ} (h₁ : 0 ≤ δ₁) (h₂ : 0 ≤ δ₂)
    (ht : 0 ≤ t) (hs : δ₁ + δ₂ + t = q) :
    ((q - δ₁)^2 + (q - δ₂)^2) / 2 ≤ (q^2 + q*t) / 2 := by
  rw [← hs]
  linarith only [mul_nonneg h₁ h₂, mul_nonneg (add_nonneg h₁ h₂) ht]

/-- The quadratic change in D from the cutoff x. -/
def F (c x d : ℝ) : ℝ := (c - x/2)*d + d^2/4

theorem deficit_bound {c x H T ν q ρ : ℝ}
    (hH : H ≤ x) (hT : T ≤ x) (hρ : 0 ≤ ρ)
    (hbal : (x-H) + (x-T) + ρ = q + ν) :
    D c x - D c H + (D c x - D c T) ≤
      F c x q + (c - x/2 + q/2 + ν/4)*ν - (c - x/2)*ρ := by
  have heq : q + ν - ρ = x - H + (x - T) := by linarith only [hbal]
  calc
    _ ≤ F c x (q + ν - ρ) := by
      rw [heq]
      unfold D F
      linarith only [mul_nonneg (sub_nonneg.mpr hH) (sub_nonneg.mpr hT)]
    _ ≤ _ := by
      have h : 0 ≤ 2*(q + ν) - ρ := by linarith only [hbal,hH,hT,hρ]
      unfold F
      linarith only [mul_nonneg hρ h]

/-- The algebra behind (6). The two a priori error terms are coupled
by the identity involving ρ. The weak inequalities at the endpoints
are sufficient. -/
theorem absorb_penalty {c x H T ν q ρ z E : ℝ}
    (hν : 0 ≤ ν) (hρ : 0 ≤ ρ) (hD : 0 ≤ D c x)
    (hH : H + ν ≤ x) (hT : T + ν ≤ x)
    (hbal : (x-H) + (x-T) + ρ = q + ν)
    (hq : q/2 ≤ c - x/2) (hroom : c - x/2 + q + ν/4 ≤ 1-x)
    (hcharge : z^2 / 4 + E ≤ -D c H - D c T - (2-H-T)*ν/2 +
      ((q - (x-H-ν))^2 + (q - (x-T-ν))^2)/2) :
    z^2/4 - (c-x/2)*q - 3*q^2/4 ≤ -E := by
  have h₁ : 0 ≤ x-H-ν := by linarith only [hH]
  have h₂ : 0 ≤ x-T-ν := by linarith only [hT]
  have h₃ : H ≤ x := by linarith only [hH,hν]
  have h₄ : T ≤ x := by linarith only [hT,hν]
  have hs : (x-H-ν)+(x-T-ν)+(ρ+ν) = q := by linarith only [hbal]
  have hp := joint_penalty h₁ h₂ (add_nonneg hρ hν) hs
  have hf := deficit_bound (c := c) h₃ h₄ hρ hbal
  unfold F at hf
  linarith only [hcharge, hp, hf, hD,
    mul_le_mul_of_nonneg_right hroom hν, mul_le_mul_of_nonneg_right hq hρ,
    mul_le_mul_of_nonneg_right h₃ hν, mul_le_mul_of_nonneg_right h₄ hν]

/-- Inequality (6) for two charged lists. Here H and T are the near fractions
at Y and Z, respectively, K is the maximum number of distances divided by n,
u is the exclusive fraction at X without X, and q = u - (1 - 2x).
The suffix on arm 1 is charged at T, and that on arm 2 at H. -/
theorem coupled_six
    {ν c x H T ρ u w q K v₁ v₂ w₁ w₂ : ℝ}
    {N₁ N₂ : ℕ} {C₁ C₂ : ℕ → ℝ}
    (hν : 0 < ν) (hc : c ≤ x) (hK : K ≤ c - ν/2)
    (hD : 0 ≤ D c x) (hH : H + ν ≤ x) (hT : T + ν ≤ x) (hρ : 0 ≤ ρ)
    (hcover : u + ν = 1 - H - T + ρ) (hqdef : q = u - (1 - 2*x))
    (hu : u = v₁ + v₂) (hw : w = w₁ + w₂)
    (hn₁ : v₁ = N₁ * ν) (hn₂ : v₂ = N₂ * ν)
    (hw₁ : v₁ ≤ w₁) (hw₂ : v₂ ≤ w₂) (hsize : w ≤ 2*u)
    (hq : q/2 ≤ c - x/2) (hroom : c - x/2 + q + ν/4 ≤ 1-x)
    (h₁ : Charged ν c T v₁ w₁ (1 - T - K - v₂ - ν) C₁ N₁)
    (h₂ : Charged ν c H v₂ w₂ (1 - H - K - v₁ - ν) C₂ N₂)
    (hcross : Covers ν C₁ C₂ N₁ N₂) :
    (2*u-w)^2/4 - (c-x/2)*q - 3*q^2/4 ≤ -bonus v₁ v₂ w₁ w₂ := by
  have hk₁ : v₁ - (q - (x-T-ν)) + ν/2 ≤ 1 - T - K - v₂ - ν := by
    linarith only [hc,hK,hqdef,hu]
  have hk₂ : v₂ - (q - (x-H-ν)) + ν/2 ≤ 1 - H - K - v₁ - ν := by
    linarith only [hc,hK,hqdef,hu]
  rw [hu,hw] at hsize ⊢
  have h := joint_charge hν hn₁ hn₂ hw₁ hw₂ hsize hk₁ hk₂ h₁ h₂ hcross
  exact absorb_penalty hν.le hρ hD hT hH (by linarith only [hcover,hqdef]) hq hroom h

/-- Dropping the additional term gives the symmetric form of (6). -/
theorem drop_bonus {u w c x q v₁ v₂ w₁ w₂ : ℝ}
    (h : (2*u-w)^2/4 - (c-x/2)*q - 3*q^2/4 ≤ -bonus v₁ v₂ w₁ w₂) :
    (2*u-w)^2 ≤ (4*c - 2*x)*q + 3*q^2 := by
  have he : 0 ≤ bonus v₁ v₂ w₁ w₂ := le_max_left _ _
  linarith only [h,he]

#print axioms coupled_six
#print axioms drop_bonus

end Erdos982.Coupled

end
