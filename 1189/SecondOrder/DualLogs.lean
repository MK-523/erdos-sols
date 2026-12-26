import DualScale
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Evaluate the row estimates with natural logarithms. -/
noncomputable section
namespace E1189.Dual
open Finset Real
set_option maxHeartbeats 1500000

theorem log_shift {r v τ a p y : ℝ}
    (hr : 0 < r) (hv : 0 < v) (hτ : 0 < τ)
    (ha : 0 < a) (ha' : a^2 = τ*(1/v)) (hp : 0 < p) (hy : 0 < y) :
    log (y*(√r/a)*p) =
      v/2 + (log y + (log r - v + log v - log τ)/2) + log p := by
  have hs := Real.sqrt_pos.mpr hr
  have hq := div_pos hs ha
  have h := congrArg Real.log ha'
  rw [Real.log_pow,Real.log_mul hτ.ne' (div_pos zero_lt_one hv).ne',
    Real.log_div one_ne_zero hv.ne',Real.log_one,Nat.cast_ofNat] at h
  rw [Real.log_mul (mul_pos hy hq).ne' hp.ne',Real.log_mul hy.ne' hq.ne',
    Real.log_div hs.ne' ha.ne',Real.log_sqrt hr.le]
  linarith only [h]

theorem log_local (y : ℝ) (hy : 1/3 ≤ y) (hy' : y ≤ 3) : |log y| ≤ 2 := by
  have h : 0 < y := by linarith only [hy]
  have b : y⁻¹ ≤ 3 := by
    rw [← one_div,div_le_iff₀ h]
    linarith only [hy]
  have a := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at a
  rw [abs_le]
  exact ⟨by linarith only [a,b],by linarith only [Real.log_le_sub_one_of_pos h,hy']⟩

theorem logExpansion {g : ℕ → ℝ} {n r : ℕ} {τ β a M K : ℝ}
    (hP : integrated Real.log K) (hg : ∀ j, 0 < g j) (hg' : ∀ j, g j ≤ 1)
    (hτ : 0 < τ) (hr : 0 < r) (hrn : r ≤ n)
    (ha : 0 < a) (ha' : a^2 = τ*(1/log n)) (hsz : 3*√(n:ℝ) ≤ a*n)
    (hv : 24 ≤ log n) (hw : 2 ≤ log (log n)) (hs : 16*log (log n) ≤ log n)
    (hcτ : |log τ| ≤ log (log n)) (hx : log n - log r ≤ 2*log (log n))
    (hm : momentConditions g Real.log n τ β (1/log n) M)
    (hc : -(1/4) ≤ Second.coef (3-2*β/τ+log τ) (log n) (log (log n)) +
        1/log n*(log n-log r))
    (hc' : Second.coef (3-2*β/τ+log τ) (log n) (log (log n)) +
        1/log n*(log n-log r) ≤ 1) :
    Expansion (normalized r (√(r:ℝ)/a)
      (bank ((range (n+1+1)).filter Nat.Prime) (n+1) g))
      Real.log (Second.coef (3-2*β/τ+log τ) (log n) (log (log n)) +
      1/log n*(log n-log r)) (2*(1/log n))
      (rowConstant K M * Second.err (log n) (log (log n))) := by
  have rp : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have sr := Real.sqrt_pos.mpr rp
  have ru : (r:ℝ) ≤ n := Nat.cast_le.mpr hrn
  have vp : 0 < log n := by linarith only [hv]
  have sz : 3*(√(r:ℝ)/a) ≤ n := by
    rw [← mul_div_assoc, div_le_iff₀ ha]
    linarith only [Real.sqrt_le_sqrt ru,hsz]
  have h := expansion hP hg hg' hτ sr ha ha' sz hv hw hs hcτ
    (sub_nonneg.mpr (Real.log_le_log rp ru)) hx log_local
    (fun _ hy j => log_shift rp vp hτ ha ha' (hg j) hy) hm hc hc'
  rw [Real.mul_self_sqrt rp.le] at h
  exact h

theorem logRow {g : ℕ → ℝ} {n r : ℕ} {a b d e : ℝ}
    (hr : 0 < r) (ha : 0 < a)
    (hc : -(1/4) ≤ b+d*(log n-log r)) (hc' : b+d*(log n-log r) ≤ 1)
    (hd : 0 ≤ d) (hd' : d ≤ 1/24)
    (he : Expansion (normalized r (√(r:ℝ)/a)
      (bank ((range (n+1+1)).filter Nat.Prime) (n+1) g))
      Real.log (b+d*(log n-log r)) (2*d) e) :
    |optimum r (bank ((range (n+1+1)).filter Nat.Prime) (n+1) g) -
      a*√(r:ℝ)*(2+(b+d*(log n-log r)))| ≤
        a*√(r:ℝ)*(e+(b+d*(log n-log r)-2*d)^2) :=
  scaled_price_sandwich (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr))
    (Real.mul_self_sqrt (Nat.cast_nonneg r)) ha
    (fun q _ => bank_nn _ _ _ q) (bank_anti _ _ _)
    (fun _ h => Real.log_le_sub_one_of_pos h) Real.log_one hc hc' hd hd' he

#print axioms logExpansion
#print axioms logRow
end E1189.Dual

