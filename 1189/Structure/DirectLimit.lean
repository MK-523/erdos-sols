import DirectScale
/-! Logarithm of the number of exception lists is negligible compared
with sqrt n divided by every fixed power of log n. -/
namespace E1189.Direct
open Finset Real Filter Topology Envelope
set_option maxHeartbeats 2000000

theorem log_codes {n : ℕ} (hn : 10 ≤ n) :
    log ((codes n).card + 1 : ℝ) ≤
      18 * (2 * (⌈√(roundedRadius n)⌉₊:ℝ) + 1) * log n := by
  let t := ⌈√(roundedRadius n)⌉₊ + 1
  let b := (n+2)^2+1
  have cb : 1 ≤ b^ (2*t) := Nat.one_le_pow _ _ (by unfold b; omega)
  have b2 : 2 ≤ b := by
    have := Nat.one_le_pow 2 (n+2) (by omega)
    unfold b
    omega
  have small : (codes n).card + 1 ≤ b^(2*t+1) := by
    have c : (codes n).card ≤ b^(2*t) := accessible_size n
    rw [pow_succ]
    exact (show (codes n).card + 1 ≤ b^(2*t) * 2 by omega).trans
      (Nat.mul_le_mul_left _ b2)
  have ub : b ≤ (n+2)^3 := by
    have z := Nat.mul_le_mul_right ((n+2)^2) (show 2 ≤ n+2 by omega)
    have z' := Nat.one_le_pow 2 (n+2) (by omega)
    unfold b
    rw [pow_succ' (n+2) 2]
    omega
  have c := small.trans (Nat.pow_le_pow_left ub (2*t+1))
  have d := Real.log_le_log (show (0:ℝ) < (codes n).card + 1 by positivity)
    (show ((codes n).card:ℝ)+1 ≤ (((n:ℝ)+2)^3)^(2*t+1) by exact_mod_cast c)
  rw [Real.log_pow,Real.log_pow] at d
  push_cast at d
  have le := mul_le_mul_of_nonneg_left (Scale.logs hn).2.1
    (show 0 ≤ 2*(t:ℝ)+1 by positivity)
  have hl := (Scale.logs hn).1
  dsimp [t] at d le
  push_cast at d le
  linarith only [d,le,mul_nonneg (Nat.cast_nonneg (α:=ℝ) ⌈√(roundedRadius n)⌉₊) (zero_le_one.trans hl)]

theorem codes_scale {n : ℕ} (hn : 256 ≤ n) (a : ℕ) :
    (log ((codes n).card + 1 : ℝ) * (log n)^a / √(n:ℝ))^2 ≤
      656100 * (profileRadius n * (log n)^((a+1)*2) / n) := by
  have lo : 0 ≤ log ((codes n).card + 1 : ℝ) := Real.log_nonneg (by simp)
  have z := pow_le_pow_left₀ lo (log_codes (show 10 ≤ n by omega)) 2
  rw [mul_pow,mul_pow] at z
  have w := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Window.radius_ceil hn)
    (by norm_num : (0:ℝ) ≤ 18^2)) (sq_nonneg (log n)))
  rw [div_pow,Real.sq_sqrt (by positivity),mul_pow,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  apply (mul_le_mul_of_nonneg_right (z.trans w) (sq_nonneg _)).trans_eq
  rw [pow_mul,pow_succ]
  ring

theorem codes_limit (a : ℕ) :
    Tendsto (fun n : ℕ =>
      log ((codes n).card + 1 : ℝ) * (log n)^a / √(n:ℝ)) atTop (𝓝 0) := by
  have lim : Tendsto (fun n : ℕ =>
      √(656100 * (profileRadius n * (log n)^((a+1)*2) / n))) atTop (𝓝 0) := by
    simpa using ((radius_limit ((a+1)*2)).const_mul 656100).sqrt
  apply squeeze_zero' _ _ lim
  · filter_upwards [eventually_ge_atTop 10] with n hn
    have hl := lt_of_lt_of_le zero_lt_one (Scale.logs hn).1
    have lo : 0 ≤ log ((codes n).card + 1 : ℝ) := Real.log_nonneg (by simp)
    positivity
  filter_upwards [eventually_ge_atTop 256] with n hn
  have b := codes_scale hn a
  exact (Real.le_sqrt (by
    have hl := lt_of_lt_of_le zero_lt_one (Scale.logs (show 10 ≤ n by omega)).1
    have lo : 0 ≤ log ((codes n).card + 1 : ℝ) := Real.log_nonneg (by simp)
    positivity) ((sq_nonneg _).trans b)).mpr b

#print axioms codes_limit
end E1189.Direct
