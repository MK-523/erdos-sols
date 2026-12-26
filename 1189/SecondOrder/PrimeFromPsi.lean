import PrimeTransfer
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! The standard medium-strength PNT suffices for the triangular expansion. -/
noncomputable section
namespace E1189.PrimeKernel
open Filter Real Asymptotics
set_option maxHeartbeats 1500000

/-- Uniform estimate for the decay in the medium strength PNT. -/
theorem log_sq_decay {c x y : ℝ} (hc : 0 < c) (hy : 0 ≤ y) (he : y^20 = log x^2) :
    exp (-c * y) * log x ^ 2 ≤ (20/c)^20 := by
  have h : y ≤ 20/c * exp (c*y/20) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith only [Real.add_one_le_exp (c*y/20)]
  have a := pow_le_pow_left₀ hy h 20
  rw [he,mul_pow,← Real.exp_nat_mul] at a
  have hd : (↑(20:ℕ) : ℝ) * (c*y/20) = c*y := by norm_num; ring
  rw [hd] at a
  rw [neg_mul, exp_neg,inv_mul_le_iff₀ (exp_pos _), mul_comm (exp _)]
  exact a

theorem sqrt_log_sq {x : ℝ} (hx : 1 ≤ x) : √x * log x ^ 2 ≤ 16*x := by
  have hp : 0 ≤ x := by linarith only [hx]
  have h := log_pow_growth _ (Real.one_le_sqrt.mpr hx) 2 (by decide)
  rw [log_sqrt hp] at h
  norm_num at h
  linarith only [mul_le_mul_of_nonneg_left h (sqrt_nonneg x),Real.sq_sqrt hp]

/-- The precise bridge to the usual ψ error and the prime-power tail. -/
theorem from_psi (ψ θ power : ℝ → ℝ)
    (hpow : ∀ x : ℝ, 1 ≤ x → 0 ≤ power x ∧ power x ^ 20 = log x ^ 2)
    (hθ : ∀ n : ℕ, θ n = primeLog n)
    (htail : (ψ - θ) =O[atTop] Real.sqrt)
    (hpnt : ∃ c > 0, (ψ - id) =O[atTop]
      fun (x : ℝ) ↦ x * Real.exp (-c * power x)) :
    ThetaError := by
  obtain ⟨c,hc,h⟩ := hpnt
  obtain ⟨C,hC,hc'⟩ := h.exists_nonneg
  obtain ⟨D,hD,hd'⟩ := htail.exists_nonneg
  refine ⟨C*(20/c)^20 + 16*D, by positivity, ?_⟩
  have natTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [natTop.eventually hc'.bound,natTop.eventually hd'.bound,
    eventually_ge_atTop 1] with n hp hq hn
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h0 := Nat.cast_nonneg (α:=ℝ) n
  simp only [Pi.sub_apply,id_eq,Real.norm_eq_abs] at hp hq
  rw [abs_of_nonneg (mul_nonneg h0 (exp_pos _).le)] at hp
  rw [abs_of_nonneg (sqrt_nonneg _)] at hq
  have htri : |θ n - (n:ℝ)| ≤ |ψ n - (n:ℝ)| + |ψ n - θ n| := by
    rw [abs_sub_comm (ψ n) (θ n), add_comm]
    exact abs_sub_le _ _ _
  rw [← hθ]
  have a := mul_le_mul_of_nonneg_right (htri.trans (add_le_add hp hq)) (sq_nonneg (log n))
  have b := mul_le_mul_of_nonneg_left (log_sq_decay hc (hpow n h1).1 (hpow n h1).2) (mul_nonneg hC h0)
  have d := mul_le_mul_of_nonneg_left (sqrt_log_sq h1) hD
  linarith only [a,b,d]

#print axioms from_psi
end E1189.PrimeKernel
