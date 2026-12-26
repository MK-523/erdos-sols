import PrimeFromPsi
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Medium-strength prime number theorem stated with the usual real power. -/
noncomputable section
namespace E1189.PrimeKernel
open Filter Real Asymptotics

theorem from_medium (ψ θ : ℝ → ℝ)
    (hθ : ∀ n : ℕ, θ n = primeLog n)
    (htail : (ψ - θ) =O[atTop] Real.sqrt)
    (hpnt : ∃ c > 0, (ψ - id) =O[atTop]
      fun (x : ℝ) ↦ x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10))) :
    ThetaError := by
  refine from_psi ψ θ (fun x => (Real.log x)^((1:ℝ)/10)) ?_ hθ htail hpnt
  intro x hx
  have hp := Real.log_nonneg hx
  refine ⟨Real.rpow_nonneg hp _, ?_⟩
  rw [← Real.rpow_mul_natCast hp]
  norm_num [Real.rpow_two]

#print axioms from_medium
end E1189.PrimeKernel
