import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A normalized sum of triangular weights on the shifted primes. -/
namespace E1189.PrimeKernel
open Finset
noncomputable section

def P (u : ℝ) : ℝ :=
  (∑ p ∈ (range (⌊u+1⌋₊+1)).filter Nat.Prime, max (u - (↑(p-1) : ℝ)) 0) / u^2

def flag (i : ℕ) : ℝ := if (i+1).Prime then 1 else 0

theorem flag_bounds (i : ℕ) : 0 ≤ flag i ∧ flag i ≤ 1 := by
  unfold flag
  split <;> norm_num

def wt (u : ℝ) (i : ℕ) : ℝ := 1 - ((i:ℝ) + 1)/u

def Q (u : ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, flag i * wt u i

end
end E1189.PrimeKernel
