import LayerBank
import ShortRatio
import GreedyLower

/-! The error scale lemma is independent of the prime number theorem. -/
noncomputable section
namespace E1189.Scale
open Finset Real Filter Topology
set_option maxHeartbeats 2000000

def area (n : ℕ) : ℝ := ∑ i ∈ range n, Envelope.value (n+1) (i+1)

theorem logs {n : ℕ} (h : 10 ≤ n) :
    1 ≤ log n ∧ log ((n:ℝ)+2) ≤ 2*log n ∧ (Nat.log 2 n:ℝ) ≤ 2*log n := by
  have hn : (10:ℝ) ≤ n := by exact_mod_cast h
  have pos : (0:ℝ) < n := by linarith
  have two : (1:ℝ)/2 ≤ log 2 := by
    have l := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at l
    linarith
  have pl : log ((2:ℝ)^2) ≤ log n :=
    Real.log_le_log (by norm_num) (by linarith)
  rw [Real.log_pow] at pl
  norm_num at pl
  refine ⟨by linarith,?_,?_⟩
  · have pl' := Real.log_le_log (show 0 < (n:ℝ)+2 by positivity)
      (show (n:ℝ)+2 ≤ (n:ℝ)^2 by nlinarith)
    rw [Real.log_pow] at pl'
    simpa using pl'
  have bl := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  have u := Real.log_le_log (show 0 < (2:ℝ)^(Nat.log 2 n) by positivity)
    (show (2:ℝ)^(Nat.log 2 n) ≤ n by exact_mod_cast bl)
  rw [Real.log_pow] at u
  linarith [mul_le_mul_of_nonneg_left two (show 0 ≤ (Nat.log 2 n:ℝ) by positivity)]

def coeff (a : ℕ) : ℝ := (2:ℝ)^a * (a.factorial:ℝ)

lemma logpow (a : ℕ) {x : ℝ} (hx : 1 < x) :
    (log x)^a ≤ √x * coeff a := by
  have hl := Real.log_pos hx
  have fx : 0 < (a.factorial:ℝ) := by positivity
  have h := pow_div_factorial_le_exp (log x / 2) (by positivity) a
  rw [div_pow,exp_half,exp_log (by linarith)] at h
  have e := (div_le_iff₀ (show 0 < (2:ℝ)^a by positivity)).mp ((div_le_iff₀ fx).mp h)
  unfold coeff
  simpa only [mul_assoc,mul_comm,mul_left_comm] using e

theorem lower {n : ℕ} (hn : 10 ≤ n) :
    area n - 28 * n * log n ≤ log (numberOfSets n) := by
  have hh := Envelope.lower_area hn (Nat.le_succ n)
  rw [Nat.cast_succ, add_assoc (n:ℝ), one_add_one_eq_two] at hh
  have ⟨l,u,_⟩ := logs hn
  have v : 12 * log ((n:ℝ)+2) + 4 ≤ 28 * log n := by linarith
  unfold area
  linarith only [hh, mul_le_mul_of_nonneg_left v (Nat.cast_nonneg n)]

theorem upper {n : ℕ} (hn : 10 ≤ n) :
    log (numberOfSets n) ≤ area n + 25 * n * (log n)^2 := by
  have pos : 0 < (numberOfSets n:ℝ) := Nat.cast_pos.mpr (Short.total_pos (by omega))
  have hh := (log_le_iff_le_exp pos).mpr (Short.total_upper n)
  rw [sum_add_distrib, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Fin.sum_univ_eq_sum_range (fun i => Envelope.value (n+1) (i+1))] at hh
  have ⟨l,u,b⟩ := logs hn
  have p := Nat.cast_nonneg (α:=ℝ) n
  have x : 3*(n:ℝ)+3*n*(Nat.log 2 n) ≤ 9*n*log n := by
    nlinarith only [mul_le_mul_of_nonneg_left l p,mul_le_mul_of_nonneg_left b p]
  have s : 0 ≤ log n := by linarith
  have z := mul_le_mul x u (Real.log_nonneg (by linarith)) (by positivity)
  have v : Envelope.error (n+1) 2 ≤ 7*(log n)^2 := by
    unfold Envelope.error
    norm_num [add_assoc]
    nlinarith
  unfold area
  linarith only [hh,z,mul_le_mul_of_nonneg_left v p]

theorem error {n : ℕ} (hn : 10 ≤ n) :
    |log (numberOfSets n) - area n| ≤ 28*n*(log n)^2 := by
  have s := (logs hn).1
  have np := Nat.cast_nonneg (α:=ℝ) n
  have sq : log n ≤ (log n)^2 := by nlinarith
  rw [abs_le]
  constructor
  · linarith only [lower hn, mul_le_mul_of_nonneg_left sq np]
  · linarith only [upper hn,mul_nonneg np (sq_nonneg (log n))]

#print axioms error

theorem beyond_logs (a : ℕ) :
    Tendsto (fun n : ℕ => |log (numberOfSets n) - area n| * (log n)^a /
      ((n:ℝ) * √(n:ℝ))) atTop (𝓝 0) := by
  have lim : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply squeeze_zero' _ _ (lim.const_div_atTop (28 * coeff (a+3)))
  · filter_upwards [eventually_ge_atTop 10] with n hn
    have hl : 0 < log n := lt_of_lt_of_le zero_lt_one (logs hn).1
    positivity
  filter_upwards [eventually_ge_atTop 10] with n hn
  have hl : 0 < log n := lt_of_lt_of_le zero_lt_one (logs hn).1
  have hp : 1 < (n:ℝ) := by exact_mod_cast (show 1<n by omega)
  have np : 0 < (n:ℝ) := by linarith
  rw [div_le_div_iff₀ (by positivity) hl]
  calc
    _ ≤ (28*n*(log n)^2) * (log n)^a * log n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (error hn)
        (by positivity)) hl.le
    _ = (28*n) * (log n)^(a+3) := by rw [pow_add]; ring
    _ ≤ (28*n) * (√(n:ℝ) * coeff (a+3)) :=
      mul_le_mul_of_nonneg_left (logpow _ hp) (by positivity)
    _ = _ := by ring

#print axioms beyond_logs
end E1189.Scale
