import ProfileConcentration

/-! The profile radius is smaller than n divided by every fixed
power of log n. -/
namespace E1189.Envelope
open Finset Real Filter Topology
noncomputable section
set_option maxHeartbeats 2000000

theorem extra_absorb (a : ℕ) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, c * (log (n:ℝ))^a ≤ root8 n := by
  filter_upwards [Scale.eventual_absorb (a*4) (c^4) (by positivity)] with n hn
  rw [pow_mul, ← mul_pow, ← root8_power] at hn
  by_contra! lt
  exact (pow_lt_pow_left₀ lt (by unfold root8; positivity) (by decide : 4 ≠ 0)).not_ge hn

theorem radius_limit (a : ℕ) :
    Tendsto (fun n : ℕ => profileRadius n * (log n)^a / n) atTop (𝓝 0) := by
  have lim : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply squeeze_zero' _ _ (lim.const_div_atTop 1)
  · filter_upwards [eventually_ge_atTop 10] with n hn
    have hl : 0 < log n := lt_of_lt_of_le zero_lt_one (Scale.logs hn).1
    unfold profileRadius root8
    positivity
  filter_upwards [eventually_ge_atTop 10, extra_absorb (4+a+1) 3000000]
    with n hn he
  have hl := lt_of_lt_of_le zero_lt_one (Scale.logs hn).1
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [div_le_div_iff₀ hp hl, one_mul]
  unfold profileRadius
  calc
    _ = (root8 n)^7 * (3000000 * (log n)^(4+a+1)) := by rw [pow_succ,pow_add]; ring
    _ ≤ (root8 n)^7 * root8 n := mul_le_mul_of_nonneg_left he (by unfold root8; positivity)
    _ = (n:ℝ) := by
      rw [← pow_succ, show 7+1=4*2 by rfl,pow_mul,root8_power,Real.sq_sqrt hp.le]

#print axioms radius_limit
end
end E1189.Envelope
