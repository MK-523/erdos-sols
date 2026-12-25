import JointLimit
import Mathlib.Data.Nat.Choose.Sum

/-! # Subexponential size of the candidate family at the optimal cutoff -/
namespace E1189
open Filter Finset Topology
set_option maxHeartbeats 1800000

theorem log_choose_bound (k d : ℕ) {r : ℝ} (hr : 0 < r) :
    Real.log (((k+d).choose k:ℕ):ℝ) ≤
      (k:ℝ)*(1/r) + d*Real.log (r+1) := by
  have cp : (0:ℝ) < (k+d).choose k :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h : r^k * ((k+d).choose k:ℝ) ≤ (r+1)^(k+d) := by
    rw [add_pow]
    simp only [one_pow,mul_one]
    exact single_le_sum (f:=fun i => r^i * ((k+d).choose i:ℝ))
      (fun i _ => by positivity) (mem_range.mpr (by omega : k < k+d+1))
  have l := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) cp.ne',Real.log_pow,Real.log_pow,Nat.cast_add] at l
  have e := Real.log_le_sub_one_of_pos (show 0 < (r+1)/r by positivity)
  rw [Real.log_div (by positivity) hr.ne',add_div,div_self hr.ne'] at e
  linarith only [l,mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) k)]

theorem candidate_entropy :
    Tendsto (fun k : ℕ => Real.log (((pool (leastModulus k)).card.choose k : ℕ):ℝ) / k)
      atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventually_ge_atTop 5] with k hk
    rw [←payment k hk]
    have pos : 1 ≤ ((k+deficit k).choose k : ℝ) := by
      exact_mod_cast (show 1 ≤ (k+deficit k).choose k from Nat.choose_pos (by omega))
    exact ha.trans_le (div_nonneg (Real.log_nonneg pos) (Nat.cast_nonneg _))
  · intro a ha
    let r := 2/a
    have rp : 0 < r := by unfold r;positivity
    have e : 1/r = a/2 := by unfold r; field_simp
    have bound := sublinear_deficit.mul_const (Real.log (r+1))
    rw [zero_mul] at bound
    filter_upwards [eventually_ge_atTop 5, bound.eventually (gt_mem_nhds
      (show 0 < a/2 by positivity))] with k hk small
    change (deficit k:ℝ) / k * Real.log (r+1) < a/2 at small
    have kp : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
    rw [div_mul_eq_mul_div,div_lt_iff₀ kp] at small
    rw [←payment k hk,div_lt_iff₀ kp]
    have l := log_choose_bound k (deficit k) rp
    rw [e] at l
    linarith only [l,small]

theorem candidates_subexponential {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ((pool (leastModulus k)).card.choose k:ℝ) ≤ (1+δ)^k := by
  have pos := Real.log_pos (show 1 < 1+δ by linarith)
  filter_upwards [eventually_ge_atTop 5,candidate_entropy.eventually (gt_mem_nhds pos)]
    with k hk small
  have kp : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  have cp : (0:ℝ) < (pool (leastModulus k)).card.choose k := by
    rw [←payment k hk]
    exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  apply (Real.log_le_log_iff cp (by positivity)).mp
  rw [Real.log_pow,mul_comm]
  exact ((div_lt_iff₀ kp).mp small).le

#print axioms candidate_entropy
#print axioms candidates_subexponential
end E1189
