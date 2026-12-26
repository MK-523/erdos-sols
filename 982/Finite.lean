import Coupled

/-!
# Finite terms for the 831 n / 2000 − 1/3 bound

The two counting estimates from the geometry are inputs. We check the
polynomial expansions, the support cutoff, the ranges where the block
estimate absorbs its rounding loss, and the additive form of (6) from the
individual suffix charges and the crossing-chord assignment.
-/

noncomputable section

namespace Erdos982.Finite

open Erdos982.Coupled

set_option maxHeartbeats 1200000

def c : ℝ := 831 / 2000
def x : ℝ := 417037 / 1000000
def m : ℝ := 1 - 2*x
def hi : ℝ := 24241 / 100000
def δ : ℝ := 1/6
def η : ℝ := 1/3
def A : ℝ := c^2 - 2*c + 1/2
def B : ℝ := 2 - 3*c

def gamma (H : ℝ) : ℝ := (1-H)/2 - (6-10*c-H)*δ + 1-2*c-2*δ/25

/-- The balanced support count, with K/n replaced by c − η ν.
The last positive summand is the extra second-level charge at the support. -/
def support (H ν : ℝ) : ℝ :=
  let b := 1-H
  let K := c-η*ν
  let a := (H-ν)/2
  (b-K+a)^2 + (b-2*K+2*a)^2 + ν*(b-2*K+2*a) - b*(b-ν)/2

theorem support_expansion (H ν : ℝ) :
    support H ν =
      D c H + ((1-H)/2 - (6-10*c-H)*δ + 1-2*c)*ν + (5*δ^2-2*δ)*ν^2 := by
  unfold support D η δ
  ring

theorem support_lower {ν : ℝ} (H : ℝ) (hν : 0 ≤ ν) (hmax : ν ≤ 1/25) :
    D c H + gamma H * ν ≤ support H ν := by
  rw [support_expansion]
  unfold gamma δ
  linarith only [mul_nonneg hν (sub_nonneg.mpr hmax), sq_nonneg ν]

theorem D_cutoff : 0 < D c x := by
  unfold D c x
  linarith

/-- The support bound forces a gap of at least one vertex below x. -/
theorem near_upper {H ν : ℝ} (hν : 0 ≤ ν) (hmax : ν ≤ 1/25)
    (hH : H ≤ 845/1000) (hcount : support H ν ≤ 0) : H < x - ν := by
  have hz := (support_lower H hν hmax).trans hcount
  by_contra! hbad
  have hd := D_cutoff
  rcases le_total H x with h | h
  · have h₁ : 0 ≤ (x-H)*(H+ν-x) :=
      mul_nonneg (sub_nonneg.mpr h) (by linarith only [hbad])
    have h₂ : 0 ≤ (x-H)*ν := mul_nonneg (sub_nonneg.mpr h) hν
    unfold D gamma δ c at hz
    unfold D c x at hd
    unfold x at hbad h₁ h₂
    linarith only [hz, hd, h₁, h₂, hbad, hν]
  · have h₁ : 0 ≤ (H-x)*(c-(H+x)/4) := by
      apply mul_nonneg (sub_nonneg.mpr h)
      unfold c x
      linarith only [hH]
    have h₂ : 0 ≤ gamma H := by
      unfold gamma δ c
      linarith only [hH]
    unfold D at hz hd
    linarith only [hz, hd, h₁, mul_nonneg h₂ hν]

/-- Block count before expanding. U bounds the outside distance count.
The term using 1 − x − c comes from the two actual endpoint counts. -/
def block (s d r G ν : ℝ) : ℝ :=
  let S := s+ν
  let H := S+d
  let b := 1-H
  let K := c-η*ν
  let U := S*K - (S^2 + ν*H - ν*S - ν^2)/2 - G
  let ties := 2*S*b - 3*U
  let reversals := (S-ν)*(b+ν) - 2*U + ν*(1-x-c+(2+η)*ν)
  let nearRows := d*(b-K) + (d^2+r^2)/4 - d*ν/2
  let outsideRows := (b-K)*(b-K-ν)
  ties + reversals + nearRows + outsideRows - b*(b-ν)/2

def coeff (s d : ℝ) : ℝ :=
  B + 4*s - 1/2 - 5*d + 1-x-c - δ*(2-2*c+3*s-d)

theorem block_expansion (s d r G ν : ℝ) :
    block s d r G ν =
      A + B*s + (c-3*s)*d - d^2/4 + r^2/4 + 5*G +
      (coeff s d + 5*d)*ν + (9/4+η+δ^2-3*δ)*ν^2 := by
  unfold block coeff A B η δ
  ring

theorem coeff_nonneg {s d : ℝ}
    (hs : (215/1000 ≤ s ∧ s+d ≤ x) ∨ (211/1000 ≤ s ∧ d ≤ 19/100)) :
    0 ≤ coeff s d := by
  unfold coeff B c x δ
  rcases hs with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · unfold x at h₂
    linarith only [h₁,h₂]
  · linarith only [h₁,h₂]

/-- Additive version of (4), on exactly the two ranges used in the cover. -/
theorem cut_block {s d r G J ν : ℝ} (hν : 0 ≤ ν)
    (hs : (215/1000 ≤ s ∧ s+d ≤ x) ∨ (211/1000 ≤ s ∧ d ≤ 19/100))
    (hcount : block s d r G ν ≤ 0) (hG : d^2/4 - d*ν - J ≤ G) :
    A + B*s + (c-3*s)*d + d^2 + r^2/4 - 5*J ≤ 0 := by
  rw [block_expansion] at hcount
  unfold η δ at hcount
  linarith only [hcount, hG, sq_nonneg ν, mul_nonneg (coeff_nonneg hs) hν]

/-- The smaller block permits the different linear rounding loss 5 h ν / 2. -/
theorem small_block {s d r G G₀ h ν : ℝ} (hν : 0 ≤ ν) (hs : m ≤ s)
    (hd : 0 ≤ d) (hh : h ≤ hi) (hcount : block s d r G ν ≤ 0)
    (hG : G₀ - h*ν/2 ≤ G) :
    A + B*s + (c-3*s)*d - d^2/4 + r^2/4 + 5*G₀ ≤ 0 := by
  have hroom : 0 ≤ coeff s d + 5*d - 5*h/2 := by
    unfold coeff B c δ x
    unfold m x at hs
    unfold hi at hh
    linarith only [hs,hd,hh]
  rw [block_expansion] at hcount
  unfold η δ at hcount
  linarith only [hcount, hG, sq_nonneg ν, mul_nonneg hroom hν]

/-- The long case penalty at each support. -/
def penalty (H q ν : ℝ) : ℝ := q + δ*ν - (x-H-ν)

theorem absorb {H T ν q ρ z E : ℝ} (hν : 0 ≤ ν) (hmax : ν ≤ 1/25)
    (hρ : 0 ≤ ρ) (hH : H+ν ≤ x) (hT : T+ν ≤ x)
    (hbal : (x-H)+(x-T)+ρ = q+ν) (hq : q ≤ hi-m)
    (hcharge : z^2/4 + E ≤ -support H ν - support T ν +
      ((penalty H q ν)^2 + (penalty T q ν)^2)/2) :
    z^2/4 - (c-x/2)*q - 3*q^2/4 ≤ -E := by
  have h₁ : 0 ≤ x-H-ν := by linarith only [hH]
  have h₂ : 0 ≤ x-T-ν := by linarith only [hT]
  have h₃ : 0 ≤ ρ+(1+δ)*ν := by unfold δ; linarith only [hρ,hν]
  have hs : (x-H-ν)+(x-T-ν)+(ρ+(1+δ)*ν) = q+δ*ν := by
    linarith only [hbal]
  have hp := joint_penalty h₁ h₂ h₃ hs
  have hHx : H ≤ x := by linarith only [hH,hν]
  have hTx : T ≤ x := by linarith only [hT,hν]
  have hf := deficit_bound (c := c) hHx hTx hρ hbal
  have hgH : gamma x ≤ gamma H := by unfold gamma δ; linarith only [hHx]
  have hgT : gamma x ≤ gamma T := by unfold gamma δ; linarith only [hTx]
  have hroom : c-x/2+(1+3*δ/2)*q + (1/4+δ*(1+2*δ)/2)*ν ≤ 2*gamma x := by
    unfold hi m x at hq
    unfold gamma δ x c
    linarith only [hmax,hq]
  have hρroom : (q+δ*ν)/2 ≤ c-x/2 := by
    unfold hi m x at hq
    unfold δ x c
    linarith only [hmax,hq]
  unfold penalty at hcharge
  unfold F at hf
  linarith only [hcharge, hp, hf, D_cutoff, support_lower H hν hmax, support_lower T hν hmax,
    mul_le_mul_of_nonneg_right hgH hν, mul_le_mul_of_nonneg_right hgT hν,
    mul_le_mul_of_nonneg_right hroom hν, mul_le_mul_of_nonneg_right hρroom hρ]

/-- The geometric input at one of the two supports, for each integer suffix. -/
def ChargedAt (ν H v w k : ℝ) (C : ℕ → ℝ) (N : ℕ) : Prop :=
  ∀ i : ℕ, i ≤ N → support H ν + gainTotal ν v w k C i ≤ 0

/-- Inequality (6), including the asymmetric gain, with K ≤ 831/2000 − ν/3.
Here K denotes the normalized maximum number of distances. -/
theorem coupled_additive
    {ν H T ρ u w q K v₁ v₂ w₁ w₂ : ℝ}
    {N₁ N₂ : ℕ} {C₁ C₂ : ℕ → ℝ}
    (hν : 0 < ν) (hmax : ν ≤ 1/25) (hK : K ≤ c - η*ν)
    (hH : H + ν ≤ x) (hT : T + ν ≤ x) (hρ : 0 ≤ ρ)
    (hcover : u + ν = 1 - H - T + ρ) (hqdef : q = u - m) (hq : q ≤ hi-m)
    (hu : u = v₁ + v₂) (hw : w = w₁ + w₂)
    (hn₁ : v₁ = N₁ * ν) (hn₂ : v₂ = N₂ * ν)
    (hw₁ : v₁ ≤ w₁) (hw₂ : v₂ ≤ w₂) (hsize : w ≤ 2*u)
    (h₁ : ChargedAt ν T v₁ w₁ (1 - T - K - v₂ - ν) C₁ N₁)
    (h₂ : ChargedAt ν H v₂ w₂ (1 - H - K - v₁ - ν) C₂ N₂)
    (hcross : Covers ν C₁ C₂ N₁ N₂) :
    (2*u-w)^2/4 - (c-x/2)*q - 3*q^2/4 ≤ -bonus v₁ v₂ w₁ w₂ := by
  unfold m at hqdef
  apply absorb hν.le hmax hρ hT hH (by linarith only [hcover,hqdef]) hq
  unfold η c at hK
  unfold x at hqdef
  have hk₁ : v₁ - penalty T q ν + ν/2 ≤ 1 - T - K - v₂ - ν := by
    unfold penalty δ x
    linarith only [hK,hqdef,hu]
  have hk₂ : v₂ - penalty H q ν + ν/2 ≤ 1 - H - K - v₁ - ν := by
    unfold penalty δ x
    linarith only [hK,hqdef,hu]
  rw [hu,hw] at hsize ⊢
  have hv₁ : 0 ≤ v₁ := by rw [hn₁]; exact mul_nonneg (Nat.cast_nonneg _) hν.le
  have hv₂ : 0 ≤ v₂ := by rw [hn₂]; exact mul_nonneg (Nat.cast_nonneg _) hν.le
  obtain ⟨s₁,s₂,h1l,h1u,h2l,h2u,good⟩ := choose_bonus hv₁ hv₂ hw₁ hw₂ hsize
  apply good.trans
  apply two_real_suffixes hν hn₁ hn₂ h1l h1u h2l h2u
  intro i hi' j hj
  have t₁ := suffix_charge (w := w₁) C₁ hν.le hk₁ i
  have t₂ := suffix_charge (w := w₂) C₂ hν.le hk₂ j
  linarith only [h₁ i hi', h₂ j hj, hcross i hi' j hj, t₁, t₂,
    sq_nonneg (max (penalty T q ν - i*ν) 0), sq_nonneg (max (penalty H q ν - j*ν) 0)]

#print axioms support_expansion
#print axioms near_upper
#print axioms block_expansion
#print axioms cut_block
#print axioms small_block
#print axioms coupled_additive

end Erdos982.Finite

end
