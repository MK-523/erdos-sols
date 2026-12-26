import Structure1189

/-! An exception budget with no fitted numerical constants. Compare via
integer powers. This budget absorbs the concentration radius but is
negligible on the scale of the logarithm of an optimal divisor count. -/

namespace E1189.Grouped
open Real Finset Filter Topology
set_option maxHeartbeats 1800000

def allowance (n : ℕ) := (n^15).sqrt.sqrt.sqrt.sqrt.sqrt

lemma allowance_iff (n r : ℕ) : r ≤ allowance n ↔ r^32 ≤ n^15 := by
  have e (m j : ℕ) : m ≤ j.sqrt ↔ m^2 ≤ j := by
    rw [← not_lt, Nat.sqrt_lt, not_lt, sq]
  unfold allowance
  rw [e,e,e,e,e,← pow_mul,← pow_mul,← pow_mul,← pow_mul]

lemma log_slow (a : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    ∀ᶠ n : ℕ in atTop, c * (log n)^a ≤ n := by
  filter_upwards [Scale.eventual_absorb a c hc,eventually_ge_atTop 1] with n he hn
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  apply he.trans
  exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩

theorem covers_budget : ∀ᶠ n in atTop, Direct.budget n ≤ allowance n := by
  let c : ℕ := 4^32 * 3000000^16
  filter_upwards [eventually_ge_atTop 10,log_slow 64 ((c:ℝ)*3^64) (by positivity)] with n hn he
  have hl := Scale.logs hn
  have h : ((Nat.log 2 n:ℝ)+1) ≤ 3*log n := by linarith [hl.1,hl.2.2]
  have hu : c * (Nat.log 2 n + 1)^64 ≤ n := by
    have hh : (c:ℝ) * ((Nat.log 2 n:ℝ)+1)^64 ≤ n := by
      apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 64)
        (Nat.cast_nonneg c))
      rwa [mul_pow,← mul_assoc]
    exact_mod_cast hh
  have x := (Direct.root_iff n (Direct.root n)).mp le_rfl
  have h1 : 1 ≤ Direct.root n := by
    rw [Direct.root_iff,one_pow]
    unfold Direct.threshold
    have : 0 < n := by omega
    exact Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 3000000)) (Nat.pow_pos this))
      (Nat.pow_pos (Nat.succ_pos _))
  rw [allowance_iff]
  calc
    _ ≤ (4 * Direct.root n)^32 := Nat.pow_le_pow_left (by unfold Direct.budget; omega) _
    _ = 4^32 * ((Direct.root n)^16)^2 := by rw [mul_pow,← pow_mul]
    _ ≤ 4^32 * (Direct.threshold n)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left x 2)
    _ = (c * (Nat.log 2 n+1)^64)*n^14 := by
      have heq (a b l : ℕ) : 4^32 * (a^8 * b^7 * l^32)^2 =
          (4^32 * a^16 * l^64)*b^14 := by
        rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul]
        simp only [show 8*2=16 by decide,show 7*2=14 by decide,show 32*2=64 by decide]
        ac_rfl
      exact heq 3000000 n (Nat.log 2 n+1)
    _ ≤ n*n^14 := Nat.mul_le_mul_right _ hu
    _ = n^15 := by ring

lemma allowance_bound (a : ℕ) :
    ∀ᶠ n : ℕ in atTop, (allowance n : ℝ) * (log n)^a ≤ √(n:ℝ) := by
  filter_upwards [eventually_ge_atTop 10,log_slow (a*32) 1 zero_le_one] with n hn he
  rw [one_mul] at he
  have hx : (allowance n:ℝ)^32 ≤ (n:ℝ)^15 := by
    exact_mod_cast (allowance_iff _ _).mp le_rfl
  have h : ((allowance n : ℝ) * (log n)^a)^32 ≤ (√(n:ℝ))^32 := by
    rw [mul_pow, ← pow_mul, show (32:ℕ) = 2*16 by decide, pow_mul (√(n:ℝ)),
      Real.sq_sqrt (by positivity)]
    exact (mul_le_mul hx he (by have hl := zero_le_one.trans (Scale.logs hn).1; positivity)
      (by positivity)).trans_eq (pow_succ (n:ℝ) 15).symm
  by_contra! gt
  exact h.not_gt (pow_lt_pow_left₀ gt (Real.sqrt_nonneg _) (by decide))

theorem allowance_small (a : ℕ) :
    Tendsto (fun n : ℕ => (allowance n : ℝ) * (log n)^a / √(n:ℝ)) atTop (𝓝 0) := by
  have lim : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply squeeze_zero' _ _ (lim.const_div_atTop 1)
  · filter_upwards [eventually_ge_atTop 10] with n hn
    have hl := zero_le_one.trans (Scale.logs hn).1
    positivity
  filter_upwards [eventually_ge_atTop 10,allowance_bound (a+1)] with n hn hu
  have hl := zero_lt_one.trans_le (Scale.logs hn).1
  have np : 0 < n := by omega
  rwa [div_le_div_iff₀ (by positivity) hl,one_mul,mul_assoc,← pow_succ]

#print axioms covers_budget
#print axioms allowance_small
end E1189.Grouped
