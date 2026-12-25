import WideResult
import EndToEnd
import Narrow
import LowerNext

/-! # Combined unconditional estimates and the exact arithmetic search. -/
noncomputable section
namespace E1189.Wide
open Finset Construct Construct.Data Chain
open scoped Classical
set_option exponentiation.threshold 5000
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
variable {u r w k s : ℕ}

theorem main : ∃ K : ℕ, ∀ k ≥ K,
    13*(k+4) ≤ 4*leastModulus k ∧ leastModulus k ≤ 14*k ∧
    (43/100) * harmonic k ≤ maxReciprocal k ∧
    2^k ≤ (qualifying k (14*k) (43/100 * harmonic k)).card ^ 130 := by
  obtain ⟨K,h⟩ := simultaneous
  obtain ⟨L,g⟩ := Simple.linear
  refine ⟨max L K,fun k hk => ?_⟩
  have q := h k ((le_max_right _ _).trans hk)
  exact ⟨(g k ((le_max_left _ _).trans hk)).1,q.minimum,q.reciprocalMaximum,q.count⟩

theorem direct_integer_statement : ∃ K : ℕ, ∀ k ≥ K,
    ∃ S : Finset ℕ, S.card = k ∧ (∀ d ∈ S, 1 < d ∧ d ≤ 14*k) ∧
      (∃ a : ℕ → ℤ, ∀ x : ℤ, ∃ d ∈ S, x ≡ a d [ZMOD (d : ℤ)]) ∧
      (∀ T : Finset ℕ, T ⊂ S → ∀ b : ℕ → ℤ,
        ∃ x : ℤ, ∀ d ∈ T, ¬ x ≡ b d [ZMOD (d : ℤ)]) ∧
      (43/100 : ℚ) * (∑ i ∈ range k, 1 / ((i:ℚ)+1)) ≤ ∑ d ∈ S, 1 / (d:ℚ) := by
  obtain ⟨K,h⟩ := simultaneous
  refine ⟨K,fun k hk => ?_⟩
  obtain ⟨S,hi,sz,massCut,lb⟩ := (h k hk).witness
  refine ⟨S,sz,fun d hd => ⟨hi.1 d hd,(le_sup (f:=id) hd).trans massCut⟩,hi.2.1,?_,lb⟩
  intro T sub b
  by_contra! no
  exact hi.2.2 T sub ⟨b,no⟩

theorem count_interpretation {S : Finset ℕ} :
    S ∈ qualifying k (14*k) (43/100 * harmonic k) ↔
      Irred S ∧ S.card = k ∧ S.sup id ≤ 14*k ∧
      43/100 * harmonic k ≤ reciprocal S := by
  rw [qualifying,mem_filter,familyAt_spec]
  tauto


theorem binary_search : ∃ K : ℕ, ∀ k ≥ K,
    IsLeast (Largest k) (Narrow.solve k (14*k)) := by
  obtain ⟨K,h⟩ := simultaneous
  exact ⟨max 5 K,fun k hk => Narrow.solve_spec (by omega) (h k (by omega)).minimum⟩

theorem stronger_ratio {c : ℚ} (hc : 0 < c) (cut : FactorialSieve.belowLogTwo (1 - 1/c)) :
    ∃ K : ℕ, ∀ k : ℕ, k ≥ K → c * ((k:ℚ)+4) ≤ (leastModulus k:ℚ) ∧
      Compressed k (14*k) (43/100 * harmonic k) := by
  obtain ⟨K,h⟩ := simultaneous
  obtain ⟨N,L⟩ := FactorialSieve.eventual_ratio hc cut
  exact ⟨max N K,fun k hk => ⟨L k (by omega),h k (by omega)⟩⟩

#print axioms main
#print axioms direct_integer_statement
#print axioms count_interpretation
#print axioms binary_search
#print axioms stronger_ratio
#print axioms Narrow.answer_spec
#print axioms Expanded.touches
#print axioms SharpPool.pool_iff
#print axioms SharpPool.lower
#print axioms SharpPool.improved
end E1189.Wide
