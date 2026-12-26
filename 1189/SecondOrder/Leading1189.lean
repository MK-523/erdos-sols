import SecondLimit
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-! Recover the conventional leading logarithmic asymptotic. -/
noncomputable section
namespace E1189.Second
open Real Filter Topology Asymptotics
set_option maxHeartbeats 1200000

theorem small_log :
    Tendsto (fun n : ℕ => log (log n)/log n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 4 / log (log n)) atTop (𝓝 0) :=
    loglog_atTop.const_div_atTop 4
  apply squeeze_zero' _ _ h
  · filter_upwards [log_atTop.eventually (eventually_ge_atTop 1)] with n hn
    exact div_nonneg (log_nonneg hn) (zero_le_one.trans hn)
  filter_upwards [log_atTop.eventually (eventually_ge_atTop 1),
    loglog_atTop.eventually (eventually_ge_atTop 1)] with n h1 h2
  have hv : 0 < log n := zero_lt_one.trans_le h1
  have hw : 0 < log (log n) := zero_lt_one.trans_le h2
  have m := PrimeKernel.log_pow_growth _ h1 2 (by decide)
  rw [div_le_div_iff₀ hv hw]
  norm_num [lg,sq] at m
  linarith only [m]

theorem leading {t b : ℝ} {f : ℕ → ℝ} (ht : 0 < t) (hf : Formula f t b) :
    f ~[atTop] (fun k => 4/3 * scale t k) := by
  have h := (normalized ht hf).div_atTop log_atTop
  have a := (h.sub (small_log.div_const 2)).add (tendsto_const_nhds (x:=(1:ℝ)))
  rw [zero_div,sub_zero,zero_add] at a
  apply isEquivalent_of_tendsto_one
  apply a.congr'
  filter_upwards [log_atTop.eventually (eventually_ge_atTop 1)] with n hn
  have hv : 0 < log n := zero_lt_one.trans_le hn
  simp only [centered, lg,Pi.div_apply]
  rw [add_div,mul_div_cancel_left₀ _ hv.ne']
  ring

#print axioms leading
end E1189.Second
