import Results
import DirectLimit
import Strict

/-! The sparse sum can be evaluated without visiting the full period table. -/
noncomputable section
namespace E1189.Results
open Finset Filter Topology Real

theorem direct_error :
    ∀ᶠ n : ℕ in atTop, Direct.total n ≤ I n ∧
      (I n - Direct.total n) * 2^n ≤ I n := by
  simp_rw [Direct.total_eq]
  exact sparse_error

theorem direct_limit :
    Tendsto (fun n => (I n:ℝ) / Direct.total n) atTop (𝓝 1) := by
  simp_rw [original]
  exact Direct.relative

theorem generation_cost :
    Tendsto (fun n => log ((Direct.codes n).card+1:ℝ) /
      log ((Hyper.periods n).card:ℝ)) atTop (𝓝 0) := by
  have lim := (Direct.codes_limit 1).const_mul 16
  rw [mul_zero] at lim
  apply squeeze_zero' _ _ lim
  · filter_upwards [eventually_ge_atTop 100] with n hn
    have h := Hyper.period_growth hn
    have pos : 0 < √(n:ℝ) := Real.sqrt_pos_of_pos (by exact_mod_cast (show 0 < n by omega))
    have hl : 0 < log n := lt_of_lt_of_le zero_lt_one (Scale.logs (by omega : 10 ≤ n)).1
    have nn : 0 < log ((Hyper.periods n).card:ℝ) := by
      by_contra! he
      have e := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (by norm_num : (0:ℝ) ≤ 16) he) hl.le
      linarith
    exact div_nonneg (log_nonneg (by simp)) nn.le
  filter_upwards [eventually_ge_atTop 100] with n hn
  have h := Hyper.period_growth hn
  have pos : 0 < √(n:ℝ) := Real.sqrt_pos_of_pos (by exact_mod_cast (show 0 < n by omega))
  have hl : 0 < log n := lt_of_lt_of_le zero_lt_one (Scale.logs (by omega : 10 ≤ n)).1
  have nn : 0 < log ((Hyper.periods n).card:ℝ) := by
    by_contra! he
    have e := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (by norm_num : (0:ℝ) ≤ 16) he) hl.le
    linarith
  rw [pow_one,← mul_div_assoc,div_le_div_iff₀ nn pos]
  have a : 0 ≤ log ((Direct.codes n).card+1:ℝ) := Real.log_nonneg (by simp)
  linarith only [mul_le_mul_of_nonneg_left h a]


#print axioms minimum
#print axioms count
#print axioms estimate
#print axioms log_precision
#print axioms absolute_precision
#print axioms relative_error
#print axioms relative
#print axioms sparse_error
#print axioms sparse_equivalent
#print axioms thinning
#print axioms direct_error
#print axioms direct_limit
#print axioms generation_cost
#print axioms Direct.generated_eq
#print axioms Strict.charge_le
end E1189.Results
