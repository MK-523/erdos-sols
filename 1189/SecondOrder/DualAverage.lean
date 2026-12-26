import DualEstimate

/-!
# Sum the shifted prime estimate with gain-squared weights

The moments are taken before the row index r is chosen. The prime kernel
enters only through an absolute remainder K. This keeps the same constant
for all rows in the retained interval.
-/
noncomputable section
namespace E1189.Dual
open Finset
set_option maxHeartbeats 1600000

def momentConditions (g : ℕ → ℝ) (L : ℝ → ℝ) (n : ℕ) (τ β d M : ℝ) : Prop :=
  |(∑ j ∈ range (n+1), (g j)^2 / τ) - 1| ≤ d^2 ∧
  |∑ j ∈ range (n+1), (g j)^2 / τ * (L (g j) - β/τ)| ≤ d^2 ∧
  (∑ j ∈ range (n+1), (g j)^2 / τ * (1+|L (g j)|^3)) ≤ M

theorem weighted {J : Finset ℕ} {w f l : ℕ → ℝ} {A d B E M : ℝ}
    (hw : ∀ j ∈ J, 0 ≤ w j)
    (hd : 0 ≤ d) (hd' : d ≤ 1/24) (hA : |A| ≤ 3) (hE : 0 ≤ E)
    (h₁ : |(∑ j ∈ J, w j) - 1| ≤ d^2)
    (h₂ : |∑ j ∈ J, w j * (l j - B)| ≤ d^2)
    (h₃ : (∑ j ∈ J, w j * (1+|l j|^3)) ≤ M)
    (h : ∀ j ∈ J, |f j - (A-2*d*(l j-B))| ≤ E*(1+|l j|^3)) :
    |(∑ j ∈ J, w j * f j) - A| ≤ E*M + 4*d^2 := by
  let R := ∑ j ∈ J, w j * (f j - (A-2*d*(l j-B)))
  have hr : |R| ≤ E*M := by
    apply (abs_sum_le_sum_abs _ J).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left h₃ hE)
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    rw [abs_mul,abs_of_nonneg (hw j hj),mul_left_comm E]
    exact mul_le_mul_of_nonneg_left (h j hj) (hw j hj)
  have h₄ : |A*((∑ j ∈ J, w j)-1)| ≤ 3*d^2 := by
    rw [abs_mul]
    exact mul_le_mul hA h₁ (abs_nonneg _) (by norm_num)
  have h₅ : |2*d*(∑ j ∈ J, w j*(l j-B))| ≤ d^2 := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ 2*d by linarith only [hd])]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hd'])).trans h₂
  have heq : (∑ j ∈ J, w j * f j) - A =
      R + A*((∑ j ∈ J, w j)-1) - 2*d*(∑ j ∈ J, w j*(l j-B)) := by
    unfold R
    simp only [mul_sub,sum_sub_distrib,mul_one,mul_sum]
    have hv : ∑ j ∈ J, w j * (2*d*(l j-B)) = ∑ j ∈ J, 2*d*(w j*(l j-B)) :=
      sum_congr rfl (fun j _ => by ring)
    have hu : ∑ j ∈ J, w j*A = ∑ j ∈ J, A*w j := sum_congr rfl (fun j _ => mul_comm _ _)
    simp only [mul_sub,sum_sub_distrib] at hv
    rw [hv,hu]
    ring
  rw [heq]
  apply (abs_sub _ _).trans
  apply le_trans (add_le_add (abs_add_le _ _) h₅)
  linarith only [h₄,hr]


def integrated (L : ℝ → ℝ) (K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ u : ℝ, 1 ≤ L u → 0 < u →
    |(2*L u)^3 * PrimeKernel.P u - (2*L u)^2 - 3*(2*L u)| ≤ K

def rowConstant (K M : ℝ) : ℝ := 12*(errorFactor K*M + 1)

theorem rowConstant_nn {K M : ℝ} (hk : 0 ≤ K) (hM : 0 ≤ M) :
    0 ≤ rowConstant K M := by
  have h : 0 ≤ errorFactor K := by unfold errorFactor; linarith only [hk]
  unfold rowConstant
  linarith only [mul_nonneg h hM]

variable {g : ℕ → ℝ} {L : ℝ → ℝ} {n : ℕ}
    {τ β s a d w K M A D y v : ℝ}

theorem point_shift
    (hP : integrated L K) (hd : 0 < d) (hd' : d ≤ 1/24) (hv : d*v = 1)
    (hw : 1 ≤ w) (hw' : d*(2*w) ≤ 1/8)
    (hA : A = 1 + 3*d - 2*d*(D + β/τ))
    (hD : |D| ≤ 2*w)
    {u l : ℝ} (hu : 0 < u) (hl : L u = v/2 + D + l) :
    |PrimeKernel.P u / d - (A - 2*d*(l-β/τ))| ≤
      errorFactor K * (d*(2*w))^2 * (1+|l|^3) := by
  have hu' := P_bounds hu
  have ht : 2*d*L u = 1+2*d*(D+l) := by rw [hl]; linarith only [hv]
  have ht' : |D+l-l| ≤ 2*w := by rwa [add_sub_cancel_right]
  rw [show A - 2*d*(l-β/τ) = 1+3*d-2*d*(D+l) by rw [hA]; ring]
  exact uniform hP.1 hd hd' hu'.1 hu'.2 (fun hx => hP.2 u hx hu) ht ht'
    (by linarith only [hw]) hw'

theorem average
    (hP : integrated L K) (hg : ∀ j, 0 < g j)
    (hτ : 0 < τ) (hd : 0 < d) (hd' : d ≤ 1/24) (hv : d*v = 1)
    (hw : 1 ≤ w) (hw' : d*(2*w) ≤ 1/8)
    (hA : A = 1 + 3*d - 2*d*(D + β/τ)) (hA' : |A| ≤ 3)
    (hD : |D| ≤ 2*w)
    (hm : momentConditions g L n τ β d M)
    (hs : 0 < s) (ha : 0 < a) (ha' : a^2 = τ*d)
    (hy : 0 < y) (hy' : y ≤ 3)
    (hl : ∀ j, L (y*(s/a)*g j) = v/2 + D + L (g j)) :
    |y * (∑ j ∈ range (n+1), (g j)^2 / a^2 * PrimeKernel.P (y*(s/a)*g j)) - y*A| ≤
      rowConstant K M * (w*d)^2 := by
  have hE : 0 ≤ errorFactor K := by unfold errorFactor; linarith only [hP.1]
  let f (j : ℕ) := PrimeKernel.P (y*(s/a)*g j) / d
  have hk := weighted (w := fun j => (g j)^2 / τ) (l := fun j => L (g j))
    (f := f) (J := range (n+1)) (fun j _ => div_nonneg (sq_nonneg _) hτ.le)
    hd.le hd' hA' (mul_nonneg hE (sq_nonneg (d*(2*w)))) hm.1 hm.2.1 hm.2.2
    (fun j _ => point_shift hP hd hd' hv hw hw' hA hD
      (mul_pos (mul_pos hy (div_pos hs ha)) (hg j)) (hl j))
  have heq : (∑ j ∈ range (n+1), (g j)^2 / a^2 * PrimeKernel.P (y*(s/a)*g j)) =
      ∑ j ∈ range (n+1), (g j)^2 / τ * f j := by
    apply sum_congr rfl
    intro j _
    rw [ha']
    unfold f
    field_simp
  rw [heq,← mul_sub,abs_mul,abs_of_pos hy]
  apply (mul_le_mul_of_nonneg_right hy' (abs_nonneg _)).trans
  have h₁ := mul_le_mul_of_nonneg_left hk (by norm_num : (0:ℝ) ≤ 3)
  have h₂ := pow_le_pow_left₀ hd.le (le_mul_of_one_le_left hd.le hw) 2
  unfold rowConstant
  linarith only [h₁,h₂]

#print axioms average
end E1189.Dual

