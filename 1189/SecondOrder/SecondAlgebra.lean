import Summation
import Mathlib.Tactic.FieldSimp

/-! From local row estimates to a second-order estimate with an explicit remainder. -/
noncomputable section
namespace E1189.Second
open Finset Moments
set_option maxHeartbeats 1000000

/-- Relative error scale with v = log n and w = log v. -/
def err (v w : ℝ) : ℝ := (w/v)^2

def coef (c v w : ℝ) : ℝ := (c-w)/v

structure Regular (c v w : ℝ) : Prop where
  large : 24 ≤ v
  positive : 1 ≤ w
  slow : 16*w ≤ v
  bound : |c| ≤ w

theorem parameters {c v w : ℝ} (h : Regular c v w) :
    -1 ≤ coef c v w ∧ coef c v w ≤ 1 ∧ 0 ≤ 1/v ∧ 1/v ≤ 1/24 ∧ (1/v)*v = 1 ∧
    0 ≤ (1/v)^2 ∧ (1/v)^2 ≤ 1 ∧ (1/v)^2 ≤ err v w := by
  obtain ⟨hv,hw,hs,hc⟩ := h
  obtain ⟨hc1,hc2⟩ := abs_le.mp hc
  have vp : 0 < v := by linarith
  have dp : 0 ≤ 1/v := by positivity
  have du : 1/v ≤ 1/24 := by rw [div_le_div_iff₀ vp (by norm_num : (0:ℝ)<24)]; linarith
  have hq := div_le_div_of_nonneg_right hw vp.le
  refine ⟨?_,?_,dp,du,one_div_mul_cancel vp.ne',sq_nonneg _,?_,?_⟩
  · rw [coef, le_div_iff₀ vp]; linarith
  · rw [coef, div_le_iff₀ vp]; linarith
  · nlinarith
  · exact pow_le_pow_left₀ dp hq _

theorem shift {c v w x : ℝ} (h : Regular c v w) (hx : 0 ≤ x) (hx' : x ≤ 2*w) :
    -(1/4) ≤ coef c v w + 1/v*x ∧ coef c v w + 1/v*x ≤ 1 ∧
      (coef c v w + 1/v*x-2*(1/v))^2 ≤ 36*err v w := by
  obtain ⟨hv,hw,hs,hc⟩ := h
  obtain ⟨hc1,hc2⟩ := abs_le.mp hc
  have vp : 0 < v := by linarith
  rw [coef,div_mul_eq_mul_div,one_mul,← add_div]
  refine ⟨(le_div_iff₀ vp).mpr (by linarith),(div_le_iff₀ vp).mpr (by linarith),?_⟩
  rw [← mul_div_assoc,mul_one,← sub_div,div_pow,err,div_pow,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have a : -(6*w) ≤ c-w+x-2 := by linarith
  have b : c-w+x-2 ≤ 6*w := by linarith
  nlinarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]

variable {n : ℕ} {s l F : ℕ → ℝ} {a c w C : ℝ}

/-- The second term of the row, before the discrete summation. -/
def RowBound (s l F : ℕ → ℝ) (n : ℕ) (a c w C : ℝ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → r ≤ n → (n:ℝ)*(1/l n)^2 ≤ (r:ℝ) →
    let x := l n-l r
    let u := coef c (l n) w + 1/l n*x
    (-(1/4)) ≤ u → u ≤ 1 →
    |F r - a*s r*(2+u)| ≤ a*s r*(C*err (l n) w + (u-2*(1/l n))^2)

theorem fits (h : Data s l) (hp : Regular c (l n) w) (ha : 0 ≤ a)
    (hlog : ∀ r : ℕ, 1 ≤ r → (n:ℝ)*(1/l n)^2 ≤ (r:ℝ) → l n - l r ≤ 2*w)
    (hf : RowBound s l F n a c w C) :
    Fits s l F n a (coef c (l n) w) (1/l n) ((1/l n)^2) ((C+36)*err (l n) w) := by
  intro r hr hrn he
  obtain ⟨hl,hu,hb⟩ := shift hp (sub_nonneg.mpr (h.mono hrn)) (hlog r hr he)
  have h0 := hf r hr hrn he hl hu
  dsimp only [row]
  rw [← mul_assoc,add_assoc]
  refine h0.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg ha (h.nn r)))
  linarith only [hb]

/-- Summation adds 1/3 to the correction inside the normalized bracket. -/
theorem assemble (h : Data s l) (hp : Regular c (l n) w) (ha : 0 ≤ a)
    (hC : 0 ≤ C) (hn : 1 ≤ n) (hm : Monotone F) (hnn : ∀ r, 0 ≤ F r)
    (hlog : ∀ r : ℕ, 1 ≤ r → (n:ℝ)*(1/l n)^2 ≤ (r:ℝ) → l n - l r ≤ 2*w)
    (hf : RowBound s l F n a c w C) {X : ℝ}
    (hx : |X - ∑ i ∈ range n, F (i+1)| ≤ 28*n*(l n)^2)
    (hsmall : 28*(l n)^2 + a*(6+l n) ≤ a*s n*(1/l n)^2) :
    |X - (4/3)*a*n*s n*(1+coef c (l n) w/2+(1/l n)/3)| ≤
      (C+41)*(n*a*s n)*err (l n) w := by
  obtain ⟨hb,hb',hd,hd',hdl,ht,ht',hte⟩ := parameters hp
  have he : 0 ≤ (C+36)*err (l n) w := mul_nonneg (by linarith) (sq_nonneg _)
  have hh := sum_estimate h hm hnn hb hb' hd (by linarith only [hd'])
    hdl.le ha ht ht' he hn (fits h hp ha hlog hf)
  refine (abs_sub_le X _ _).trans ((add_le_add hx hh).trans ?_)
  have hh' := mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg (α:=ℝ) n)
  have q := mul_le_mul_of_nonneg_left hte
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (mul_nonneg ha (h.nn n)))
  linarith only [hh',q]

theorem absorb {v z u A T : ℝ} (hv : 24 ≤ v) (hz : 0 ≤ z) (hz' : z^2 = v)
    (hu : 0 ≤ u) (hA : 0 ≤ A)
    (he : u*z = T) (hm : (28+u)*v^5 ≤ T*A) :
    28*v^2 + u*(6+v) ≤ u*A*(1/v)^2 := by
  have vp : 0 < v := by linarith
  have zl : z ≤ v := by nlinarith
  have e := mul_le_mul_of_nonneg_left (show 6+v ≤ v^2 by nlinarith) hu
  have e' : (28+u)*v^5 ≤ u*A*v := by
    rw [← he] at hm
    linarith only [hm,mul_le_mul_of_nonneg_left zl (mul_nonneg hu hA)]
  have e'' : (28+u)*v^4 ≤ u*A := by
    apply le_of_mul_le_mul_right _ vp
    linarith only [e']
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (sq_pos_of_pos vp)]
  linarith only [e'',mul_le_mul_of_nonneg_right e (sq_nonneg v)]

end E1189.Second
