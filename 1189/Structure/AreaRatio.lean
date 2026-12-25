import CutMeasure
import ShortLimit
import GreedyExact

namespace E1189.Scale
open Short Envelope Finset Filter Topology Real
noncomputable section
set_option maxHeartbeats 2000000

/-- Each summand has a formula using just the integer word at this budget.
The notation r denotes the positive integer cost budget. -/
def calculated (n r : ℕ) : ℝ :=
  let ps := greedy (n+1) r
  let p := nextPrime (n+1) ps
  information (n+1) ps + rate p (ps.count p) * ((r:ℝ) - Layers.cost ps)

def approximation (n : ℕ) := ∑ i ∈ range n, calculated n (i+1)

theorem computable_area (n : ℕ) : area n = approximation n := by
  apply sum_congr rfl
  intro i hi
  have e := mem_range.mp hi
  exact value_formula (by omega) (by omega)

lemma triangle (n : ℕ) :
    2 * (∑ i ∈ range n, ((i:ℝ)+1)) = (n:ℝ)*((n:ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,Nat.cast_succ]; linarith

theorem area_large {n : ℕ} (hn : 0 < n) : (n:ℝ) * endpoint n ≤ 2 * area n := by
  have a := sum_le_sum (s:=range n) fun i hi =>
    value_scaled (n+1) (Nat.succ_le_of_lt (mem_range.mp hi)) hn
  simp only [Nat.cast_succ,← sum_mul,← mul_sum] at a
  have p := value_nonneg (n+1) n
  have t := congrArg (fun x : ℝ => x * value (n+1) n) (triangle n)
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by exact_mod_cast hn)
  unfold area endpoint
  linarith only [t,a,mul_nonneg (Nat.cast_nonneg n) p]

theorem area_ratio (a : ℕ) :
    Tendsto (fun n : ℕ =>
      |log (numberOfSets n) - approximation n| * (log n)^a / approximation n)
      atTop (𝓝 0) := by
  have lim := (log_vs_value (a+2)).const_mul 56
  rw [mul_zero] at lim
  apply squeeze_zero' _ _ lim
  · filter_upwards [eventually_ge_atTop 10, eventual_pos] with n hn hv
    have hl : 0 < log n := lt_of_lt_of_le zero_lt_one (logs hn).1
    have np : 0 < n := by omega
    have x : 0 < (n:ℝ) * endpoint n := mul_pos (Nat.cast_pos.mpr np) hv
    have ha : 0 < area n := by linarith only [area_large np,x]
    rw [← computable_area]
    positivity
  filter_upwards [eventually_ge_atTop 10, eventual_pos] with n hn hv
  have hl : 0 < log n := lt_of_lt_of_le zero_lt_one (logs hn).1
  have np : 0 < n := by omega
  have x : 0 < (n:ℝ) * endpoint n := mul_pos (Nat.cast_pos.mpr np) hv
  have ha : 0 < area n := by linarith only [area_large np,x]
  rw [← computable_area,← mul_div_assoc,div_le_div_iff₀ ha hv]
  have t := mul_le_mul_of_nonneg_right (error hn) (mul_nonneg (pow_nonneg hl.le a) hv.le)
  have u := mul_le_mul_of_nonneg_right (area_large np) (pow_nonneg hl.le (a+2))
  unfold endpoint at u
  rw [pow_add] at u ⊢
  linarith only [t,u]

#print axioms computable_area
#print axioms area_ratio
end
end E1189.Scale
