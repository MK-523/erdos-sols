import SharpLowerTail
import SharpLowerDensity

namespace E1189.SharpPool
open Finset Filter Topology
set_option maxHeartbeats 2200000

def excess (x : ℕ) := lost x - ∑ p ∈ largePrimes x,x/p

theorem log_excess {x t : ℕ} (ht : 2 ≤ t) (hx : max (64^3) (threshold t) ≤ x) :
    (4*(t:ℝ)-4) * Real.log x ≤ 6*t*Real.log (excess x) ∧
    3 * Real.log (excess x) ≤ Real.log 8 + 2*Real.log x := by
  obtain ⟨low,high⟩ := correction_exponent ht hx
  change x^(4*t-4) ≤ excess x^(6*t) at low
  change excess x^3 ≤ 8*x^2 at high
  have xp : 0 < x := by omega
  have ep : 0 < excess x := by
    by_contra! c
    rw [Nat.eq_zero_of_le_zero c,zero_pow (by omega : 6*t ≠ 0)] at low
    exact (Nat.pow_pos xp).not_ge low
  have xx : (0:ℝ) < x := Nat.cast_pos.mpr xp
  have ee : (0:ℝ) < excess x := Nat.cast_pos.mpr ep
  have h : (x:ℝ)^(4*t-4) ≤ (excess x:ℝ)^(6*t) := by exact_mod_cast low
  have k : (excess x:ℝ)^3 ≤ 8*(x:ℝ)^2 := by exact_mod_cast high
  have lh := Real.log_le_log (by positivity) h
  have lk := Real.log_le_log (by positivity) k
  rw [Real.log_pow,Real.log_pow,Nat.cast_sub (by omega : 4 ≤ 4*t)] at lh
  rw [Real.log_pow,Real.log_mul (by norm_num) (by positivity),Real.log_pow] at lk
  push_cast at lh lk
  exact ⟨lh,lk⟩

/-- The exact logarithmic order of the correction beyond the prime-only loss. -/
theorem correction_limit :
    Tendsto (fun x : ℕ => Real.log (excess x) / Real.log x) atTop (𝓝 (2/3)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have pos : 0 < 4-6*a := by linarith
    obtain ⟨t,h⟩ := exists_nat_gt (max (4/(4-6*a)) 2)
    have ht : 2 ≤ t := le_of_lt (by exact_mod_cast (max_lt_iff.mp h).2 : 2 < t)
    have pt : 0 < (t:ℝ) := Nat.cast_pos.mpr (by omega)
    have cut := (div_lt_iff₀ pos).mp (max_lt_iff.mp h).1
    refine eventually_atTop.mpr ⟨max (64^3) (threshold t),fun x hx => ?_⟩
    have px := Real.log_pos (by exact_mod_cast (show 1 < x by omega) : (1:ℝ) < x)
    apply (lt_div_iff₀ px).mpr
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 6*(t:ℝ))
    have lb := (log_excess ht hx).1
    exact lt_of_lt_of_le (by linarith only [mul_lt_mul_of_pos_right cut px]) lb
  · intro b hb
    have pos : 0 < 3*b-2 := by linarith
    obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp (Real.log 8 / (3*b-2)))
    refine eventually_atTop.mpr ⟨max N (max (64^3) (threshold 2)),fun x hx => ?_⟩
    have px := Real.log_pos (by exact_mod_cast (show 1 < x by omega) : (1:ℝ) < x)
    have big := hN.trans_le (show (N:ℝ) ≤ x by exact_mod_cast (show N ≤ x by omega))
    have e := Real.log_lt_log (Real.exp_pos _) big
    rw [Real.log_exp] at e
    have bound := (div_lt_iff₀ pos).mp e
    have ub := (log_excess (show 2 ≤ 2 from le_rfl) (x:=x) (by omega)).2
    apply (div_lt_iff₀ px).mpr
    linarith only [bound,ub]

#print axioms correction_limit
end E1189.SharpPool
