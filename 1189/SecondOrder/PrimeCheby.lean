import PrimeMedium
import Mathlib.NumberTheory.Chebyshev

/-! Identify the finite weighted sum and dispose of the prime-power tail. -/
noncomputable section
namespace E1189.PrimeKernel
open Finset Filter Asymptotics

theorem theta_eq (n : ℕ) : Chebyshev.theta n = primeLog n := by
  rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast, primeLog, Nat.range_succ_eq_Icc_zero]

theorem of_medium_pnt (h : ∃ c > 0, (Chebyshev.psi - id) =O[atTop]
    fun (x : ℝ) ↦ x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10))) :
    ThetaError :=
  from_medium Chebyshev.psi Chebyshev.theta theta_eq
    Chebyshev.isBigO_psi_sub_theta_sqrt h

#print axioms of_medium_pnt
end E1189.PrimeKernel
