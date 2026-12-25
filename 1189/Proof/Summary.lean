import Audit
import HighExtras
import Arithmetic
import LogCut

namespace E1189
open Contraction

/-- The total of the arithmetic formula, divided by its stated factor,
counts all irreducible k-sets at the unrestricted cutoff. -/
theorem arithmetic_count (k : ℕ) :
    total k (maxValue k) =
      (↑({S : Finset ℕ | Irred S ∧ S.card = k}.ncard) : ℤ) *
        scale (bound (pool (maxValue k))) := by
  rw [total_eq, ← exact_count k]
  rfl

/-- The two general minimum formulas and the independently certified
short table agree. -/
theorem arithmetic_agrees (k : ℕ) (hk : 5 ≤ k) :
    arithmeticMinimum k = leastModulus k ∧
      (k ≤ 25 → arithmeticMinimum k = smallMinimum k) := by
  have h := IsLeast.unique (arithmetic_exact k hk) (exact_minimum k hk)
  exact ⟨h,fun hi => h.trans (table_eq k hk hi)⟩

#check arithmetic_exact
#check arithmetic_count
#check FactorialSieve.lower_harmonic
#check FactorialSieve.thirteen_fourths
#check FactorialSieve.eventual_ratio
#check HighLow.lower27
#check HighLow.lower28_basic
#check HighLow.lower29
#check HighLow.lower30_basic
#check HighLow.lower31_basic
#print axioms arithmetic_exact
#print axioms arithmetic_count
#print axioms arithmetic_agrees
#print axioms FactorialSieve.lower_harmonic
#print axioms FactorialSieve.thirteen_fourths
#print axioms FactorialSieve.eventual_ratio

end E1189
