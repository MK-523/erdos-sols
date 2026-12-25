import Combined
import Slope

/-! # Explicit arithmetic bounds and exact evaluation for Erdős problem 1189 -/
namespace E1189.Wide
open Finset Chain Construct.Data

theorem tight : ∃ K : ℕ, ∀ k ≥ K,
    IsLeast (Largest k) (Narrow.solve k (14*k)) ∧
    (3258891353/1000000000 : ℚ) * ((k:ℚ)+4) ≤ (leastModulus k:ℚ) ∧
    leastModulus k ≤ 14*k ∧
    (43/100) * harmonic k ≤ maxReciprocal k ∧
    2^k ≤ (qualifying k (14*k) (43/100 * harmonic k)).card ^ 130 := by
  obtain ⟨K,h⟩ := stronger_ratio (by norm_num) FactorialSieve.explicit_cut
  refine ⟨max K 5,fun k hk => ?_⟩
  have ⟨lo,hi⟩ := h k (by omega)
  exact ⟨Narrow.solve_spec (by omega) hi.minimum,lo,hi.minimum,hi.reciprocalMaximum,hi.count⟩

#print axioms tight
#print axioms direct_integer_statement
#print axioms Narrow.answer_spec
end E1189.Wide
