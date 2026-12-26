import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A quantitative estimate for the dual price

The normalization is q = z a, where a is the dual price per unit of budget.
If r is the budget and W(a) is total surplus, set S(q) = (z/r) W(q/z).
The price normalized by r/z is q + S(q). We need an expansion of S only
near q = 1. The inequalities below also cover q = 0 and all remote prices.
-/

noncomputable section
namespace E1189.Dual

def Expansion (S L : ℝ → ℝ) (c d e : ℝ) : Prop :=
  ∀ y : ℝ, 1/3 ≤ y → y ≤ 3 → |S y⁻¹ - y*(1+c-d*L y)| ≤ e

/-- The positive quadratic of the leading term absorbs the linear error
from shifting the approximate optimizer. -/
theorem complete {q y c d l : ℝ}
    (hq : 1/3 ≤ q) (hy : 0 ≤ y) (hu : q*y = 1)
    (hd : 0 ≤ d) (hd' : d ≤ 1/12) (hl : l ≤ y-1) :
    2+c - (c-d)^2 ≤ q + y*(1+c-d*l) := by
  have h₁ : y*d*l ≤ y*d*(y-1) :=
    mul_le_mul_of_nonneg_left hl (mul_nonneg hy hd)
  have h₂ : 0 ≤ (q-d-1/4)*(y-1)^2 :=
    mul_nonneg (by linarith only [hq,hd']) (sq_nonneg _)
  have h₃ : 0 ≤ ((y-1)/2+(c-d))^2 := sq_nonneg _
  have h₄ : q*y*y = y := by rw [hu,one_mul]
  linarith only [h₁,h₂,h₃,hu,h₄]

variable {S L : ℝ → ℝ} {c d e : ℝ}

/-- A bound for every dual price, including prices with zero linear term. -/
theorem lower
    (hs : ∀ q : ℝ, 0 ≤ q → 0 ≤ S q)
    (hm : Antitone S) (hl : ∀ y : ℝ, 0 < y → L y ≤ y-1)
    (hc : -(1/4) ≤ c) (hc' : c ≤ 1)
    (hd : 0 ≤ d) (hd' : d ≤ 1/12) (he : Expansion S L c d e)
    {q : ℝ} (hq : 0 ≤ q) :
    2+c - (e+(c-d)^2) ≤ q + S q := by
  rcases le_total q (1/3) with h | h
  · have h₁ : S ((3:ℝ)⁻¹) ≤ S q := hm (by rw [← one_div]; exact h)
    have h₂ := (abs_le.mp (he 3 (by norm_num) le_rfl)).1
    have h₃ := mul_le_mul_of_nonneg_left (hl 3 (by norm_num)) hd
    linarith only [h₁,h₂,h₃,hq,hc,hd',sq_nonneg (c-d)]
  rcases le_total 3 q with h' | h'
  · have he₀ := (abs_nonneg _).trans (he 1 (by norm_num) (by norm_num))
    linarith only [hs q hq,h',hc',he₀,sq_nonneg (c-d)]
  have qp : 0 < q := by linarith only [h]
  have hy : 1/3 ≤ q⁻¹ := by
    rw [← one_div,le_div_iff₀ qp]
    linarith only [h']
  have hy' : q⁻¹ ≤ 3 := by
    rw [← one_div,div_le_iff₀ qp]
    linarith only [h]
  have hx := (abs_le.mp (he q⁻¹ hy hy')).1
  rw [inv_inv] at hx
  have hy₀ := inv_pos.mpr qp
  have ha := complete (c:=c) h hy₀.le (mul_inv_cancel₀ qp.ne') hd hd' (hl _ hy₀)
  linarith only [hx,ha]

theorem upper (hl : L 1 = 0) (he : Expansion S L c d e) :
    1 + S 1 ≤ 2+c+e := by
  have ha := (abs_le.mp (he 1 (by norm_num) (by norm_num))).2
  rw [inv_one,hl] at ha
  linarith only [ha]

/-- A certificate for the infimum, expressed without assuming attainment. -/
theorem sandwich_glb
    (hs : ∀ q : ℝ, 0 ≤ q → 0 ≤ S q)
    (hm : Antitone S) (hl : ∀ y : ℝ, 0 < y → L y ≤ y-1) (hl₁ : L 1 = 0)
    (hc : -(1/4) ≤ c) (hc' : c ≤ 1)
    (hd : 0 ≤ d) (hd' : d ≤ 1/12) (he : Expansion S L c d e)
    {v : ℝ} (hv : IsGLB (Set.range (fun q : {q : ℝ // 0 ≤ q} => q.val + S q.val)) v) :
    |v - (2+c)| ≤ e+(c-d)^2 := by
  have a : 2+c - (e+(c-d)^2) ≤ v := by
    apply hv.2
    rintro _ ⟨q, rfl⟩
    exact lower hs hm hl hc hc' hd hd' he q.property
  have b : v ≤ 1 + S 1 := hv.1 ⟨⟨1,zero_le_one⟩,rfl⟩
  exact abs_le.mpr ⟨by linarith only [a],
    by linarith only [b,upper hl₁ he,sq_nonneg (c-d)]⟩

def optimum (r : ℝ) (W : ℝ → ℝ) : ℝ :=
  ⨅ a : {a : ℝ // 0 ≤ a}, a.val*r + W a.val

theorem optimum_glb {W : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hs : ∀ q : ℝ, 0 ≤ q → 0 ≤ W q) :
    IsGLB (Set.range (fun a : {a : ℝ // 0 ≤ a} => a.val*r + W a.val)) (optimum r W) := by
  have : Nonempty {q : ℝ // 0 ≤ q} := ⟨⟨0, le_rfl⟩⟩
  refine isGLB_ciInf ⟨0,?_⟩
  rintro _ ⟨a,rfl⟩
  exact add_nonneg (mul_nonneg a.property hr) (hs _ a.property)

theorem sandwich
    (hs : ∀ q : ℝ, 0 ≤ q → 0 ≤ S q)
    (hm : Antitone S) (hl : ∀ y : ℝ, 0 < y → L y ≤ y-1) (hl₁ : L 1 = 0)
    (hc : -(1/4) ≤ c) (hc' : c ≤ 1)
    (hd : 0 ≤ d) (hd' : d ≤ 1/12) (he : Expansion S L c d e) :
    |(⨅ q : {q : ℝ // 0 ≤ q}, q.val + S q.val) - (2+c)| ≤ e+(c-d)^2 := by
  apply sandwich_glb hs hm hl hl₁ hc hc' hd hd' he
  simpa only [optimum,mul_one] using optimum_glb zero_le_one hs

def normalized (r z : ℝ) (W : ℝ → ℝ) (q : ℝ) : ℝ := z/r * W (q/z)

variable {W : ℝ → ℝ} {r z : ℝ}

theorem normalize_price (hr : 0 < r) (hz : 0 < z) (W : ℝ → ℝ) (a : ℝ) :
    z/r * (a*r + W a) = a*z + normalized r z W (a*z) := by
  rw [normalized,mul_div_cancel_right₀ _ hz.ne',mul_add]
  congr 1
  field_simp

theorem normalized_nonneg (hr : 0 < r) (hz : 0 < z)
    (hs : ∀ q : ℝ, 0 ≤ q → 0 ≤ W q) :
    ∀ q : ℝ, 0 ≤ q → 0 ≤ normalized r z W q :=
  fun _q hq => mul_nonneg (div_nonneg hz.le hr.le) (hs _ (div_nonneg hq hz.le))

theorem normalized_anti (hr : 0 < r) (hz : 0 < z) (hm : Antitone W) :
    Antitone (normalized r z W) := by
  intro a b h
  exact mul_le_mul_of_nonneg_left (hm (div_le_div_of_nonneg_right h hz.le))
    (div_nonneg hz.le hr.le)

theorem normalize_optimum (hr : 0 < r) (hz : 0 < z)
    (hs : ∀ q : ℝ, 0 ≤ q → 0 ≤ W q) :
    IsGLB (Set.range (fun q : {q : ℝ // 0 ≤ q} => q.val + normalized r z W q.val))
      (z/r * optimum r W) := by
  have hv := optimum_glb hr.le hs
  have hp := div_pos hz hr
  constructor
  · rintro _ ⟨q,rfl⟩
    change z/r * _ ≤ q.val + normalized r z W q.val
    have h : optimum r W ≤ q.val/z * r + W (q.val/z) :=
      hv.1 ⟨⟨q.val/z, div_nonneg q.property hz.le⟩,rfl⟩
    have hx := mul_le_mul_of_nonneg_left h hp.le
    rw [normalize_price hr hz,div_mul_cancel₀ _ hz.ne'] at hx
    exact hx
  · intro b hb
    rw [← div_le_iff₀' hp]
    apply hv.2
    rintro _ ⟨a,rfl⟩
    change b / (z/r) ≤ a.val*r + W a.val
    rw [div_le_iff₀' hp,normalize_price hr hz]
    exact hb ⟨⟨a.val*z,mul_nonneg a.property hz.le⟩,rfl⟩

/-- Unscaled prices.  The error is quadratic in the first correction. -/
theorem price_sandwich (hr : 0 < r) (hz : 0 < z)
    (hs : ∀ q : ℝ, 0 ≤ q → 0 ≤ W q)
    (hm : Antitone W) (hl : ∀ y : ℝ, 0 < y → L y ≤ y-1) (hl₁ : L 1 = 0)
    (hc : -(1/4) ≤ c) (hc' : c ≤ 1)
    (hd : 0 ≤ d) (hd' : d ≤ 1/12) (he : Expansion (normalized r z W) L c d e) :
    |z/r * optimum r W - (2+c)| ≤ e+(c-d)^2 :=
  sandwich_glb (normalized_nonneg hr hz hs) (normalized_anti hr hz hm) hl hl₁ hc hc' hd hd'
    he (normalize_optimum hr hz hs)


/-- Recover an estimate at the original budget. Here s² = r and z = s/a,
so the normalizing factor z/r is the reciprocal of a*s. -/
theorem scaled_price_sandwich {s a : ℝ} (hp : 0 < s) (hsp : s*s = r) (ha : 0 < a)
    (hs : ∀ q : ℝ, 0 ≤ q → 0 ≤ W q)
    (hm : Antitone W) (hl : ∀ y : ℝ, 0 < y → L y ≤ y-1) (hl₁ : L 1 = 0)
    (hc : -(1/4) ≤ c) (hc' : c ≤ 1)
    (hd : 0 ≤ d) (hd' : d ≤ 1/24)
    (he : Expansion (normalized r (s/a) W) L c (2*d) e) :
    |optimum r W - a*s*(2+c)| ≤ a*s*(e+(c-2*d)^2) := by
  have hr : 0 < r := hsp ▸ mul_pos hp hp
  have h := price_sandwich hr (div_pos hp ha) hs hm hl hl₁ hc hc'
    (by linarith only [hd] : 0 ≤ 2*d) (by linarith only [hd']) he
  have h₁ : a*s * (s/a/r) = 1 := by rw [← hsp]; field_simp
  have h₂ := mul_le_mul_of_nonneg_left h (mul_pos ha hp).le
  rw [← abs_of_pos (mul_pos ha hp), ← abs_mul, abs_of_pos (mul_pos ha hp),
    mul_sub, ← mul_assoc, h₁, one_mul] at h₂
  exact h₂

/-- Explicit big-O constant for dual errors uniform in the budget. -/
theorem combine_error {c d e t K M : ℝ}
    (he : e ≤ K*t^2) (hc : |c-2*d| ≤ M*t) :
    e+(c-2*d)^2 ≤ (K+M^2)*t^2 := by
  have h := mul_self_le_mul_self (abs_nonneg _) hc
  rw [← sq,sq_abs,← sq,mul_pow] at h
  rw [add_mul]
  exact add_le_add he h


#print axioms scaled_price_sandwich
end E1189.Dual

