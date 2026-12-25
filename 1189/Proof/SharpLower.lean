import SharpLowerConvergence
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The asymptotic lower bound for Erdős 1189 in the real numbers

The right endpoint sums and left endpoint sums enclose the logarithm by
telescoping, with an explicit gap. This identifies the cut used in the
factorial sieve without appealing to asymptotics for the distribution of primes.
-/

namespace E1189.FactorialSieve
open Filter

theorem log_two_sandwich (n : ℕ) (hn : 1 ≤ n) :
    (harmonicBlock n : ℝ) < Real.log 2 ∧
      Real.log 2 ≤ (harmonicBlock n : ℝ) + 1/(2*(n:ℝ)) := by
  refine sandwich Real.log ?_ ?_ ?_ hn
  · intro t ht
    have p : 0 < t+1 := by positivity
    have ne : t / (t + 1) ≠ 1 := by
      rw [Ne,div_eq_iff p.ne',one_mul]
      linarith
    have lt := Real.log_lt_sub_one_of_pos (div_pos ht p) ne
    rw [Real.log_div ht.ne' p.ne'] at lt
    have e : t / (t + 1) + 1 / (t + 1) = 1 := by
      rw [← add_div, div_self p.ne']
    linarith only [lt,e]
  · intro t ht
    have p : 0 < t+1 := by positivity
    have le := Real.log_le_sub_one_of_pos (div_pos p ht)
    rw [Real.log_div p.ne' ht.ne',add_div,div_self ht.ne'] at le
    linarith only [le]
  · intro t ht
    rw [← Real.log_div (by positivity) ht.ne',← two_mul,mul_div_cancel_right₀ _ ht.ne']

theorem belowLogTwo_iff (x : ℚ) : belowLogTwo x ↔ (x:ℝ) < Real.log 2 :=
  cut_iff log_two_sandwich x

theorem log_two_lt_one : Real.log 2 < 1 :=
  (Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 2) (by norm_num)).trans_le (by norm_num)

theorem lower_eventually {c : ℝ} (hc : c < 1 / (1 - Real.log 2)) :
    ∀ᶠ k : ℕ in atTop, c * ((k:ℝ)+4) < (leastModulus k:ℝ) :=
  real_ratio_of_cut log_two_lt_one belowLogTwo_iff hc

theorem lower_liminf :
    1 / (1 - Real.log 2) ≤ liminf (fun k : ℕ => (leastModulus k : ℝ) / (k:ℝ)) atTop :=
  liminf_of_bound (fun _ hc => lower_eventually hc)

#print axioms belowLogTwo_iff
#print axioms lower_eventually
#print axioms lower_liminf
end E1189.FactorialSieve

namespace E1189
open Filter Topology FactorialSieve

/-- The finite-window conjecture is precisely equivalent to the proposed
asymptotic, using the lower bound proved above. -/
theorem sharp_window_iff :
    FullWindow (1-Real.log 2) ↔
      Tendsto (fun k : ℕ => (leastModulus k:ℝ)/(k:ℝ)) atTop (𝓝 (1/(1-Real.log 2))) :=
  fullWindow_iff_tendsto (sub_pos.mpr log_two_lt_one) (fun _ hc => lower_eventually hc)

#print axioms sharp_window_iff
end E1189
