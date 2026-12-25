import ShortGrowth
import ScaleGrowth

/-! The divisor cutoff tracks the endpoint value to every relative logarithmic order. -/
noncomputable section
namespace E1189.Short
open Finset Real Filter Topology
set_option maxHeartbeats 1600000

theorem logCut_lower_bound (a : ℕ) {n : ℕ} (hn : 10 ≤ n)
    (hp : 0 < endpoint n) :
    (1 - logCut n / endpoint n) * (log n)^a ≤
      √(216 * ((log n)^(2 + a*2) / endpoint n)) := by
  have hl : 0 ≤ log n := zero_le_one.trans (Scale.logs hn).1
  rcases le_total (endpoint n) (logCut n) with le|ge
  · have q : 1 ≤ logCut n / endpoint n := (one_le_div hp).mpr le
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr q) (by positivity))
      (sqrt_nonneg _)
  have h := cutoff_gap hn ge
  apply Real.le_sqrt_of_sq_le
  rw [show 1 - logCut n / endpoint n = (endpoint n - logCut n) / endpoint n by
    rw [sub_div,div_self hp.ne']]
  rw [mul_pow,div_pow,pow_add,pow_mul]
  rw [div_mul_eq_mul_div, ← mul_div_assoc]
  rw [div_le_div_iff₀ (by positivity) hp]
  have ht := mul_le_mul_of_nonneg_right h (show 0 ≤ ((log n)^a)^2 * endpoint n by positivity)
  linarith only [ht]

theorem logCut_upper_bound (a : ℕ) {n : ℕ} (hn : 10 ≤ n)
    (hp : 0 < endpoint n) :
    (logCut n / endpoint n - 1) * (log n)^a ≤ 7 * ((log n)^(a+1) / endpoint n) := by
  obtain ⟨l,u,_⟩ := Scale.logs hn
  have hl : 0 ≤ log n := zero_le_one.trans l
  have v : Envelope.error (n+1) 2 ≤ 7*log n := by
    unfold Envelope.error
    norm_num [add_assoc]
    linarith
  have h : logCut n - endpoint n ≤ 7*log n := by
    linarith only [logCut_upper (show 5 ≤ n by omega),v]
  rw [show logCut n / endpoint n - 1 = (logCut n - endpoint n) / endpoint n by
    rw [sub_div,div_self hp.ne']]
  rw [div_mul_eq_mul_div,←mul_div_assoc,div_le_div_iff_of_pos_right hp,pow_succ]
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (log n)^a by positivity)]

theorem cutoff_log_limit (a : ℕ) :
    Tendsto (fun n : ℕ => (logCut n / endpoint n - 1) * (log n)^a) atTop (𝓝 0) := by
  have lo : Tendsto (fun n : ℕ => -√(216 * ((log n)^(2+a*2) / endpoint n))) atTop (𝓝 0) := by
    simpa [endpoint] using (((Scale.log_vs_value (2+a*2)).const_mul 216).sqrt.neg)
  have hi : Tendsto (fun n : ℕ => 7 * ((log n)^(a+1) / endpoint n)) atTop (𝓝 0) := by
    simpa [endpoint] using ((Scale.log_vs_value (a+1)).const_mul 7)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · filter_upwards [eventually_ge_atTop 10, Scale.eventual_pos] with n hn hp
    simpa only [← neg_mul,neg_sub] using neg_le_neg (logCut_lower_bound a hn hp)
  filter_upwards [eventually_ge_atTop 10, Scale.eventual_pos] with n hn hp
  exact logCut_upper_bound a hn hp

theorem cutoff_log_ratio :
    Tendsto (fun n : ℕ => logCut n / endpoint n) atTop (𝓝 1) := by
  simpa using (cutoff_log_limit 0).add_const 1

theorem cutoff_grows :
    Tendsto (cutoff Layers.bank) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  have lim := cutoff_log_ratio.eventually (Ioi_mem_nhds (by norm_num : (1/2:ℝ) < 1))
  have f := Scale.log_vs_value 0
  have eps : 0 < (1:ℝ)/(2*(b+1)) := by positivity
  filter_upwards [lim, Scale.eventual_pos, f.eventually (Iio_mem_nhds eps)] with n hn hp hu
  change (1/2:ℝ) < logCut n / endpoint n at hn
  change 0 < endpoint n at hp
  change (log (n:ℝ))^0 / endpoint n < 1 / (2*(b+1)) at hu
  rw [pow_zero,div_lt_div_iff₀ hp (by positivity)] at hu
  rw [lt_div_iff₀ hp] at hn
  have bound : logCut n ≤ (cutoff Layers.bank n:ℝ) := by
    unfold logCut
    linarith only [log_le_sub_one_of_pos (show 0 < (cutoff Layers.bank n:ℝ)+1 by positivity)]
  have : (b:ℝ) ≤ (cutoff Layers.bank n:ℝ) := by linarith
  exact_mod_cast this

#print axioms cutoff_log_limit
#print axioms cutoff_log_ratio
#print axioms cutoff_grows

end E1189.Short
