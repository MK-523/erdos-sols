import SimpleCut

/-! The explicit threshold has the same log size as the maximum entropy
to every relative logarithmic order. In particular it tends to infinity. -/
noncomputable section
namespace E1189.Window
open Finset Real Filter Topology Envelope Short Scale
set_option maxHeartbeats 2500000

def edge (n : ℕ) := log ((simpleCut n:ℝ) + 1)

theorem edge_info {n : ℕ} (hn : 10 ≤ n) :
    edge n ≤ endpoint n ∧ endpoint n ≤ edge n + (height n + 1) * log n := by
  have l := (target_info hn).1
  have np : 0 < n := by omega
  have eq : (↑(simpleCut n+1:ℕ):ℝ) = (simpleCut n:ℝ)+1 := by simp
  unfold edge endpoint
  rw [← eq]
  refine ⟨le_trans (log_le_log (by positivity) ?_) (approx hn).1,?_⟩
  · have h : simpleCut n ≤ target n - 1 := Nat.div_le_self _ _
    exact_mod_cast (show simpleCut n+1 ≤ target n by omega)
  have u : target n - 1 < (simpleCut n + 1) * n^(height n) :=
    (Nat.div_lt_iff_lt_mul (pow_pos np _)).mp (Nat.lt_succ_self _)
  have v : target n ≤ (simpleCut n + 1) * n^(height n) := by omega
  have b := Real.log_le_log (show 0 < (target n:ℝ) by positivity)
    (Nat.cast_le (α:=ℝ) |>.mpr v)
  rw [Nat.cast_mul,Nat.cast_pow,log_mul (by positivity) (by positivity),log_pow] at b
  linarith only [b,(approx hn).2,(logs hn).1]

theorem height_le {n : ℕ} (hn : 10 ≤ n) :
    ((height n:ℝ)+1)^2 ≤ 2809 * √(n:ℝ) := by
  have hn1 : 1 ≤ n.sqrt.sqrt := by
    have h : 1 ≤ n.sqrt := by
      by_contra! h; have := Nat.sqrt_lt.mp h; omega
    by_contra! h'; have := Nat.sqrt_lt.mp h'; omega
  have u : (height n:ℝ)+1 ≤ 53 * (n.sqrt.sqrt:ℝ) := by
    unfold height
    exact_mod_cast (show 26*(n.sqrt.sqrt+1)+1 ≤ 53*n.sqrt.sqrt by omega)
  have v : (n.sqrt.sqrt:ℝ)^2 ≤ (n.sqrt:ℝ) := by
    rw [sq]
    exact_mod_cast Nat.sqrt_le n.sqrt
  have r : (n.sqrt:ℝ) ≤ √(n:ℝ) :=
    Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le n)
  refine (pow_le_pow_left₀ (by positivity) u 2).trans ?_
  rw [mul_pow]
  norm_num
  linarith only [v,r]

theorem small_height (a : ℕ) :
    ∀ᶠ n : ℕ in atTop, ((height n:ℝ)+1) * (log n)^(a+2) ≤ endpoint n := by
  filter_upwards [eventually_ge_atTop 10, eventual_growth,
    eventual_absorb ((a+3)*2) 3000000 (by norm_num)] with n hn hg hc
  have hl : 0 < log n := lt_of_lt_of_le zero_lt_one (logs hn).1
  have u : 32*((height n:ℝ)+1) * (log n)^(a+3) ≤ √(n:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,← pow_mul,mul_pow]
    have t := mul_le_mul_of_nonneg_right (height_le hn) (pow_nonneg hl.le ((a+3)*2))
    have v := mul_le_mul_of_nonneg_left hc (sqrt_nonneg (n:ℝ))
    nlinarith only [t,v,sq_nonneg (√(n:ℝ))]
  apply le_of_mul_le_mul_right _ (show 0 < 32 * log n by positivity)
  unfold endpoint
  rw [show a+3=a+2+1 by omega, pow_succ] at u
  linarith only [u,hg]


theorem explicit_log_limit (a : ℕ) :
    Tendsto (fun n : ℕ => (1 - edge n / endpoint n) * (log n)^a) atTop (𝓝 0) := by
  have lim : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply squeeze_zero' _ _ (lim.const_div_atTop 1)
  · filter_upwards [eventually_ge_atTop 10, Scale.eventual_pos] with n hn hp
    have hl := (logs hn).1
    exact mul_nonneg (sub_nonneg.mpr ((div_le_one hp).mpr (edge_info hn).1))
      (pow_nonneg (le_trans zero_le_one hl) _)
  filter_upwards [eventually_ge_atTop 10, Scale.eventual_pos, small_height a] with n hn hp ht
  have hl : 0 < log n := lt_of_lt_of_le zero_lt_one (logs hn).1
  change 0 < endpoint n at hp
  rw [show 1-edge n/endpoint n = (endpoint n-edge n)/endpoint n by
    rw [sub_div,div_self hp.ne'],div_mul_eq_mul_div,div_le_div_iff₀ hp hl]
  have r := mul_le_mul_of_nonneg_right (edge_info hn).2
    (mul_nonneg (pow_nonneg hl.le a) hl.le)
  rw [pow_add] at ht
  linarith only [r,ht]

theorem explicit_ratio :
    Tendsto (fun n : ℕ => edge n / endpoint n) atTop (𝓝 1) := by
  simpa using (explicit_log_limit 0).const_sub (1:ℝ)

theorem explicit_grows :
    Tendsto simpleCut atTop atTop := by
  apply tendsto_atTop.2
  intro b
  have lim := explicit_ratio.eventually (Ioi_mem_nhds (by norm_num : (1/2:ℝ) < 1))
  have f := Scale.log_vs_value 0
  have eps : 0 < (1:ℝ)/(2*(b+1)) := by positivity
  filter_upwards [lim, Scale.eventual_pos, f.eventually (Iio_mem_nhds eps)] with n hn hp hu
  change (1/2:ℝ) < edge n / endpoint n at hn
  change 0 < endpoint n at hp
  change (log (n:ℝ))^0 / endpoint n < 1 / (2*(b+1)) at hu
  rw [pow_zero,div_lt_div_iff₀ hp (by positivity)] at hu
  rw [lt_div_iff₀ hp] at hn
  have bound : edge n ≤ (simpleCut n:ℝ) := by
    unfold edge
    linarith only [log_le_sub_one_of_pos (show 0 < (simpleCut n:ℝ)+1 by positivity)]
  have : (b:ℝ) ≤ (simpleCut n:ℝ) := by linarith
  exact_mod_cast this


#print axioms explicit_log_limit
#print axioms explicit_ratio
#print axioms explicit_grows
end E1189.Window
