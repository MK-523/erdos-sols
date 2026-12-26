import Structure1189

/-!
# An integer sample size with subpower growth relative to the count
-/

namespace E1189.Sampling
open Real Filter Topology

def trials (n : ℕ) : ℕ := n ^ (120 * n * (Nat.log 2 n + 1))

theorem trials_pos {n : ℕ} (hn : 0 < n) : 0 < trials n := pow_pos hn _

theorem log_trials (n : ℕ) :
    log (trials n : ℝ) = 120 * (n : ℝ) * ((Nat.log 2 n : ℝ) + 1) * log n := by
  rw [trials, Nat.cast_pow, log_pow]
  push_cast
  rfl

theorem trials_large_of_le {n : ℕ} (hn : 10 ≤ n) {c : ℝ} (hc : c ≤ 116) :
    2 * Real.exp (c * n * (Real.log n)^2) * ((2:ℝ)^n)^3 ≤ (trials n : ℝ) := by
  have np : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have tp := Nat.cast_pos (α := ℝ) |>.mpr (trials_pos (show 0 < n by omega))
  have hl := (Scale.logs hn).1
  have ho := Real.log_le_log np
    (show (n:ℝ) ≤ (2:ℝ)^(Nat.log 2 n+1) by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le)
  rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at ho
  have two : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    linarith
  have lo : log n ≤ (Nat.log 2 n:ℝ)+1 :=
    ho.trans (mul_le_of_le_one_right (by positivity) two)
  have ord : (n:ℝ) ≤ n * (log n)^2 :=
    le_mul_of_one_le_right np.le (one_le_pow₀ hl)
  have he := mul_le_mul_of_nonneg_left lo (mul_nonneg np.le (zero_le_one.trans hl))
  have hco := mul_le_mul_of_nonneg_right hc (show 0 ≤ (n : ℝ) * (log n)^2 by positivity)
  rw [← Real.log_le_log_iff (by positivity) tp, log_trials,
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_exp, log_pow, log_pow]
  norm_num
  linarith only [ord, two, mul_le_mul_of_nonneg_left two np.le, hh, he, hco]

theorem trials_large {n : ℕ} (hn : 10 ≤ n) :
    2 * Real.exp (53 * n * (Real.log n)^2) * ((2:ℝ)^n)^3 ≤ (trials n : ℝ) :=
  trials_large_of_le hn (by norm_num)

theorem trials_upper {n : ℕ} (hn : 10 ≤ n) :
    log (trials n : ℝ) ≤ 360 * n * (log n)^2 := by
  have hl := Scale.logs hn
  have hi : (Nat.log 2 n:ℝ)+1 ≤ 3*log n := by linarith only [hl.2.2,hl.1]
  rw [log_trials]
  have h := mul_le_mul_of_nonneg_left hi
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (zero_le_one.trans hl.1))
  linarith only [h]

theorem count_lower : ∀ᶠ n : ℕ in atTop,
    (n : ℝ) * Envelope.value (n+1) n ≤ 4 * log (Results.I n : ℝ) := by
  have he := (Scale.log_vs_value 1).eventually
    (gt_mem_nhds (show (0:ℝ) < 1/112 by norm_num))
  filter_upwards [eventually_ge_atTop 10, Scale.eventual_pos, he] with n hn hp h
  rw [pow_one, div_lt_iff₀ hp] at h
  have a := Scale.area_large (show 0 < n by omega)
  unfold Short.endpoint at a
  rw [Results.original]
  linarith only [a, Scale.lower hn, mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg n)]

theorem trials_small :
    Tendsto (fun n => Real.log (trials n : ℝ) / Real.log (Results.I n : ℝ))
      atTop (𝓝 0) := by
  have lim := (Scale.log_vs_value 2).const_mul 1440
  rw [mul_zero] at lim
  apply squeeze_zero' _ _ lim
  · filter_upwards [eventually_ge_atTop 10, Scale.eventual_pos, count_lower] with n hn hp hl
    have np : 0 < n := by omega
    have hc : 0 < log (Results.I n : ℝ) := by
      linarith only [hl, mul_pos (Nat.cast_pos (α := ℝ) |>.mpr np) hp]
    have ht := Real.log_nonneg (show (1 : ℝ) ≤ trials n by exact_mod_cast trials_pos np)
    exact div_nonneg ht hc.le
  filter_upwards [eventually_ge_atTop 10, Scale.eventual_pos, count_lower] with n hn hp hl
  have np : 0 < n := by omega
  have hc : 0 < log (Results.I n : ℝ) := by
    linarith only [hl, mul_pos (Nat.cast_pos (α := ℝ) |>.mpr np) hp]
  rw [← mul_div_assoc, div_le_div_iff₀ hc hp]
  linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg (log n)),
    mul_le_mul_of_nonneg_right (trials_upper hn) hp.le]

#print axioms trials_large
#print axioms trials_small
end E1189.Sampling
