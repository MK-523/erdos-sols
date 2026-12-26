import DualAverage
import SecondAlgebra

/-! The fixed logarithmic scale across all retained rows. -/
noncomputable section
namespace E1189.Dual
open Finset
set_option maxHeartbeats 1200000

theorem shift_size {y v r w τ : ℝ} (hy : |y| ≤ 2)
    (hx : 0 ≤ v-r) (hx' : v-r ≤ 2*w)
    (hw : 2 ≤ w) (hτ : |τ| ≤ w) :
    |y + (r-v+w-τ)/2| ≤ 2*w := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hy
  obtain ⟨h₃,h₄⟩ := abs_le.mp hτ
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄,hx,hx',hw]

theorem main_size {y d c : ℝ} (hy : |y| ≤ 2)
    (hd : 0 ≤ d) (hd' : d ≤ 1/24) (hc : -(1/4) ≤ c) (hc' : c ≤ 1) :
    |1+c-2*d*y| ≤ 3 := by
  have h := mul_le_mul_of_nonneg_left (abs_le.mp hy).1 hd
  have h' := mul_le_mul_of_nonneg_left (abs_le.mp hy).2 hd
  rw [abs_le]
  constructor <;> linarith only [hd',hc,hc',h,h']

theorem convert_correction (v w y r τ β h : ℝ) :
    1+(Second.coef (3-2*β/τ+h) v w + 1/v*(v-r))-2*(1/v)*y =
      1+3*(1/v)-2*(1/v)*(y+(r-v+w-h)/2+β/τ) := by
  unfold Second.coef
  ring

theorem expansion
    {L : ℝ → ℝ} {g : ℕ → ℝ} {K s v w t a τ β M : ℝ} {n : ℕ}
    (hP : integrated L K) (hg : ∀ j, 0 < g j) (hg' : ∀ j, g j ≤ 1)
    (hτ : 0 < τ) (hsp : 0 < s) (ha : 0 < a)
    (ha' : a^2 = τ*(1/v)) (hsz : 3 * (s/a) ≤ n)
    (hv : 24 ≤ v) (hw : 2 ≤ w) (hs : 16*w ≤ v)
    (hcτ : |L τ| ≤ w) (hx₀ : 0 ≤ v-t) (hx : v-t ≤ 2*w)
    (hy : ∀ y : ℝ, 1/3 ≤ y → y ≤ 3 → |L y| ≤ 2)
    (hl : ∀ y : ℝ, 0 < y → ∀ j,
      L (y*(s/a)*g j) = v/2 + (L y + (t-v+w-L τ)/2) + L (g j))
    (hm : momentConditions g L n τ β (1/v) M)
    (hc : -(1/4) ≤ Second.coef (3-2*β/τ+L τ) v w + 1/v*(v-t))
    (hc' : Second.coef (3-2*β/τ+L τ) v w + 1/v*(v-t) ≤ 1) :
    Expansion (normalized (s*s) (s/a) (bank ((range (n+1+1)).filter Nat.Prime) (n+1) g))
      L (Second.coef (3-2*β/τ+L τ) v w + 1/v*(v-t))
      (2*(1/v)) (rowConstant K M * Second.err v w) := by
  intro y hy₁ hy₂
  have hyp : 0 < y := by linarith only [hy₁]
  have vp : 0 < v := by linarith only [hv]
  have dp := div_pos zero_lt_one vp
  have du : 1/v ≤ 1/24 :=
    (div_le_div_iff₀ vp (show (0:ℝ) < 24 by norm_num)).mpr (by linarith only [hv])
  have hw' : 1/v * (2*w) ≤ 1/8 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ vp]
    linarith only [hs]
  have hsz' : y * (s/a) ≤ n :=
    (mul_le_mul_of_nonneg_right hy₂ (div_pos hsp ha).le).trans hsz
  have hyt := hy y hy₁ hy₂
  rw [kernel_prime hsp ha hyp n hg hg' hsz',Second.err,div_eq_mul_one_div w v]
  exact average hP hg hτ dp du (one_div_mul_cancel vp.ne')
    (by linarith only [hw] : 1 ≤ w) hw'
    (convert_correction v w (L y) t τ β (L τ))
    (main_size hyt dp.le du hc hc') (shift_size hyt hx₀ hx hw hcτ)
    hm hsp ha ha' hyp hy₂ (hl y hyp)

#print axioms expansion
end E1189.Dual

