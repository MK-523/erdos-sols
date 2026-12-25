import SharpLowerExponent

/-! # Logarithmic order from integral bounds with constant factors -/
namespace E1189.SharpPool
open Filter Topology
set_option maxHeartbeats 2000000
variable {g : ℕ → ℕ}

theorem gap_eventually_pos
    (small : ∀ t : ℕ, 2 ≤ t → ∀ᶠ k : ℕ in atTop, k^(4*t-4) ≤ (4*g k)^(6*t)) :
    ∀ᶠ k : ℕ in atTop, 0 < g k := by
  filter_upwards [small 2 le_rfl, eventually_ge_atTop (1:ℕ)] with k h hk
  by_contra! hn
  rw [Nat.eq_zero_of_le_zero hn,mul_zero,zero_pow (by decide : 6*2 ≠ 0)] at h
  exact (Nat.pow_pos hk).not_ge h

theorem gap_exponent_lower
    (small : ∀ t : ℕ, 2 ≤ t → ∀ᶠ k : ℕ in atTop, k^(4*t-4) ≤ (4*g k)^(6*t))
    (a : ℝ) (ha : a < 2/3) :
    ∀ᶠ k : ℕ in atTop, a < Real.log (g k) / Real.log k := by
  have pos : 0 < 4-6*a := by linarith
  obtain ⟨t,h⟩ := exists_nat_gt (max (5/(4-6*a)) 2)
  have ht : 2 ≤ t := le_of_lt (by exact_mod_cast (max_lt_iff.mp h).2 : 2 < t)
  have pt : 0 < (t:ℝ) := Nat.cast_pos.mpr (by omega)
  have cut := (div_lt_iff₀ pos).mp (max_lt_iff.mp h).1
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp (6*t*Real.log 4))
  filter_upwards [small t ht,gap_eventually_pos small,eventually_ge_atTop N,
    eventually_ge_atTop (2:ℕ)] with k low gp nk hk
  have pp : (0:ℝ) < g k := Nat.cast_pos.mpr gp
  have kp : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have px := Real.log_pos kp
  have e := Real.log_lt_log (Real.exp_pos _) (hN.trans_le (Nat.cast_le.mpr nk))
  rw [Real.log_exp] at e
  have rl : (k:ℝ)^(4*t-4) ≤ (4*(g k:ℝ))^(6*t) := by exact_mod_cast low
  have lh := Real.log_le_log (by positivity) rl
  rw [Real.log_pow,Real.log_pow,Real.log_mul (by norm_num) pp.ne',
    Nat.cast_sub (by omega : 4 ≤ 4*t)] at lh
  push_cast at lh
  apply (lt_div_iff₀ px).mpr
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 6*(t:ℝ))
  linarith only [lh,e,mul_lt_mul_of_pos_right cut px]

theorem exponent_of_bounds
    (small : ∀ t : ℕ, 2 ≤ t → ∀ᶠ k : ℕ in atTop, k^(4*t-4) ≤ (4*g k)^(6*t))
    (big : ∀ᶠ k : ℕ in atTop, (g k)^3 ≤ 10^16 * k^2) :
    Tendsto (fun k : ℕ => Real.log (g k) / Real.log k) atTop (𝓝 (2/3)) := by
  refine tendsto_order.mpr ⟨gap_exponent_lower small,?_⟩
  intro b hb
  have pos : 0 < 3*b-2 := by linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp (Real.log (10^16) / (3*b-2)))
  filter_upwards [big,gap_eventually_pos small,eventually_ge_atTop N,
    eventually_ge_atTop (2:ℕ)] with k high gp nk hk
  have pp : (0:ℝ) < g k := Nat.cast_pos.mpr gp
  have kp : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have px := Real.log_pos kp
  have e := Real.log_lt_log (Real.exp_pos _) (hN.trans_le (Nat.cast_le.mpr nk))
  rw [Real.log_exp] at e
  have bound := (div_lt_iff₀ pos).mp e
  have rh : (g k:ℝ)^3 ≤ 10^16*(k:ℝ)^2 := by exact_mod_cast high
  have ub := Real.log_le_log (by positivity) rh
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow] at ub
  rw [Real.log_pow] at ub bound
  push_cast at ub bound
  apply (div_lt_iff₀ px).mpr
  linarith only [bound,ub]

theorem liminf_of_bounds
    (small : ∀ t : ℕ, 2 ≤ t → ∀ᶠ k : ℕ in atTop, k^(4*t-4) ≤ (4*g k)^(6*t))
    (big : ∀ᶠ k : ℕ in atTop, g k ≤ 10*k) :
    2/3 ≤ liminf (fun k : ℕ => Real.log (g k) / Real.log k) atTop := by
  have upper : ∀ᶠ k : ℕ in atTop, Real.log (g k) / Real.log k ≤ 2 := by
    filter_upwards [big,gap_eventually_pos small,eventually_ge_atTop (10:ℕ)] with k high gp hk
    have h : (g k:ℝ) ≤ (k:ℝ)^2 := by
      exact_mod_cast high.trans ((Nat.mul_le_mul_right k hk).trans (pow_two k).symm.le)
    have u := Real.log_le_log (Nat.cast_pos.mpr gp) h
    rw [Real.log_pow,Nat.cast_ofNat] at u
    exact (div_le_iff₀ (Real.log_pos (by exact_mod_cast (show 1 < k by omega) : (1:ℝ) < k))).mpr u
  have up := isBoundedUnder_of_eventually_le upper
  apply le_of_forall_lt
  intro c hc
  obtain ⟨d,hcd,hdb⟩ := exists_between hc
  exact hcd.trans_le (le_liminf_of_le up.isCoboundedUnder_flip
    ((gap_exponent_lower small d hdb).mono fun _ h => h.le))

#print axioms exponent_of_bounds
#print axioms liminf_of_bounds
end E1189.SharpPool
