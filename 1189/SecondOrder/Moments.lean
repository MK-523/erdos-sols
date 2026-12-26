import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Discrete summation at a fixed logarithmic scale. Only the elementary
logarithm bounds between consecutive integers enter the telescoping step. -/
noncomputable section
namespace E1189.Moments
open Finset
set_option maxHeartbeats 900000

structure Data (s l : ℕ → ℝ) : Prop where
  nn : ∀ r, 0 ≤ s r
  sq : ∀ r, s r ^ 2 = r
  sign : ∀ r, 0 ≤ l r
  mono : Monotone l
  upper : ∀ r, r * (l (r+1) - l r) ≤ 1
  lower : ∀ r : ℕ, 1 ≤ r → 1 ≤ ((r:ℝ)+1) * (l (r+1) - l r)

variable {s l : ℕ → ℝ}

theorem delta {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x^2 = y^2 + 1) :
    y ≤ x ∧ x ≤ y+1 ∧ 0 ≤ 3*x - 2*(x^3-y^3) ∧ 3*x - 2*(x^3-y^3) ≤ 3 := by
  have hxy : y ≤ x := by nlinarith
  have hxy' : x ≤ y+1 := by nlinarith
  have a := mul_nonneg (sq_nonneg (x-y)) (show 0 ≤ x+2*y by linarith)
  have b := mul_nonneg (sq_nonneg (x-y)) (show 0 ≤ 2*x+y by linarith)
  have p := congrArg (fun t => x*t) h
  have q := congrArg (fun t => y*t) h
  exact ⟨hxy,hxy',by linarith only [a,p],by linarith only [b,q,hxy']⟩

theorem log_step (h : Data s l) (r : ℕ) :
    s r - 1 ≤ (s r)^3 * (l (r+1) - l r) ∧ (s r)^3 * (l (r+1) - l r) ≤ s r := by
  have hs := h.nn r
  have hu := h.upper r
  rw [← h.sq r] at hu
  refine ⟨?_,by linarith only [mul_le_mul_of_nonneg_left hu hs]⟩
  by_cases hz : r = 0
  · subst r
    have hy := h.sq 0
    rw [Nat.cast_zero] at hy
    have e : s 0 = 0 := by nlinarith
    simp [e]
  have hp : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hz
  have hh := h.lower r hp
  rw [← h.sq r] at hh
  have hv : (1:ℝ) ≤ r := by exact_mod_cast hp
  have hv' : 1 ≤ s r := by nlinarith [h.sq r]
  have hl : 0 ≤ l (r+1) - l r := sub_nonneg.mpr (h.mono r.le_succ)
  have ht := mul_le_mul_of_nonneg_right (show s r ≤ s r ^ 2 by nlinarith) hl
  linarith only [mul_le_mul_of_nonneg_left hh hs,ht,hu]

def primitive (s l : ℕ → ℝ) (b d L : ℝ) (r : ℕ) : ℝ :=
  (2/3)*(s r)^3 * (2+b+d*(L-l r)+2*d/3)

def row (s l : ℕ → ℝ) (b d L : ℝ) (r : ℕ) : ℝ :=
  s r * (2+b+d*(L-l r))

theorem increment (h : Data s l) {b d : ℝ} (hb : -1 ≤ b) (hb' : b ≤ 1)
    (hd : 0 ≤ d) (hd' : d ≤ 1) {r n : ℕ} (hr : r < n) :
    |row s l b d (l n) (r+1) -
      (primitive s l b d (l n) (r+1) - primitive s l b d (l n) r)| ≤ 6 + l n := by
  have hxy : s (r+1)^2 = s r^2+1 := by rw [h.sq, h.sq, Nat.cast_succ]
  obtain ⟨h1,h2,h3,h4⟩ := delta (h.nn _) (h.nn _) hxy
  have hw : 0 ≤ l n - l (r+1) := sub_nonneg.mpr (h.mono hr)
  have hw' : d*(l n-l (r+1)) ≤ l n := by
    linarith only [mul_le_mul_of_nonneg_right hd' hw,h.sign (r+1)]
  let c := 2+b+d*(l n-l (r+1))+2*d/3
  have hc : 0 ≤ c := by unfold c; linarith only [hb,hd,mul_nonneg hd hw]
  have hc' : c ≤ 4+l n := by unfold c; linarith only [hb',hd',hw']
  have u := mul_le_mul_of_nonneg_right h4 hc
  have v := mul_nonneg h3 hc
  have p := log_step h r
  have y : 0 ≤ s (r+1) - s r^3*(l (r+1)-l r) := by linarith only [h1,p.2]
  have z : s (r+1) - s r^3*(l (r+1)-l r) ≤ 2 := by linarith only [h2,p.1]
  have a := mul_nonneg hd y
  have a' := mul_le_mul_of_nonneg_left z hd
  unfold c at u v hc'
  unfold primitive row
  apply abs_le.mpr
  constructor
  · linarith only [v,a',hd',h.sign n]
  · linarith only [u,hc',a]

theorem sum_bound (h : Data s l) {b d : ℝ} (hb : -1 ≤ b) (hb' : b ≤ 1)
    (hd : 0 ≤ d) (hd' : d ≤ 1) (n : ℕ) :
    |(∑ i ∈ range n, row s l b d (l n) (i+1)) -
      (2/3)*(s n)^3*(2+b+2*d/3)| ≤ n*(6+l n) := by
  have H := sum_le_sum (s:=range n) (fun i hi => increment h hb hb' hd hd' (mem_range.mp hi))
  have aux := (abs_sum_le_sum_abs _ _).trans H
  rw [sum_sub_distrib,sum_range_sub,sum_const,card_range,nsmul_eq_mul] at aux
  have sz : s 0 = 0 := by
    have q := h.sq 0
    rw [Nat.cast_zero] at q
    nlinarith
  simpa [primitive, sz] using aux

end E1189.Moments
