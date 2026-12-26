import Mathlib.Analysis.Complex.ExponentialBounds

namespace Echo357

lemma factorial_third (k : ℕ) : ((k : ℝ) / 3)^k ≤ (k.factorial : ℝ) := by
  have hfac : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h : (k : ℝ)^k / (k.factorial : ℝ) ≤ (3 : ℝ)^k := by
    calc
      _ ≤ Real.exp k := Real.pow_div_factorial_le_exp (k : ℝ) (by positivity) k
      _ = Real.exp 1 ^ k := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le k
  rw [div_pow, div_le_iff₀ (by positivity), mul_comm]
  exact (div_le_iff₀ hfac).mp h

theorem factorial_gap {K e : ℝ} {k : ℕ}
    (kp : 1 ≤ K) (ep : 0 < e) (es : e ≤ 1)
    (l : 128*K ≤ k*e) (u : (k:ℝ)*e ≤ 129*K) :
    (4*K^2)^k * 2 < (k.factorial:ℝ) * (e*K/8)^k := by
  have Kp : 0 < K := by
    have h : 128 ≤ 129*K := (show 128 ≤ 128*K by linarith only [kp]).trans (l.trans u)
    linarith only [h]
  have kr : (3:ℝ) ≤ k := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_nonneg.mpr es)]
  have kk : 3 ≤ k := by exact_mod_cast kr
  have htwo : (2:ℝ) < (4/3:ℝ)^k := by
    calc
      _ < (4/3:ℝ)^3 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) kk
  have hb : 4*K^2*(4/3) ≤ ((k:ℝ)/3)*(e*K/8) := by
    nlinarith [mul_le_mul_of_nonneg_right l Kp.le]
  calc
    _ < (4*K^2)^k * (4/3:ℝ)^k := mul_lt_mul_of_pos_left htwo (by positivity)
    _ = (4*K^2*(4/3))^k := (mul_pow _ _ k).symm
    _ ≤ (((k:ℝ)/3)*(e*K/8))^k := pow_le_pow_left₀ (by positivity) hb k
    _ = ((k:ℝ)/3)^k * (e*K/8)^k := mul_pow _ _ k
    _ ≤ _ := mul_le_mul_of_nonneg_right (factorial_third k) (by positivity)

#print axioms factorial_gap
end Echo357
