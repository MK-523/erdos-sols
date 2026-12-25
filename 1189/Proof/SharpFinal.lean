import SharpCore
import ArithmeticSingle
import SharpGapResult
import SharpTailFactor

/-! # Erdős 1189 — verified results
The two arithmetic formulas are unconditional. The leading constant for
the minimum is equivalent to the sublinear omission condition below.
The sufficient construction hypothesis in SharpReduction remains open.
-/
namespace E1189
open Filter Topology Finset

theorem exact_single {k : ℕ} (hk : 5 ≤ k) :
    let m := ArithmeticIE.singleSum k
    (∃ S : Finset ℕ, S.card = k ∧ S.sup id = m ∧
      (∀ n ∈ S, 1 < n) ∧
      (∃ a : ℕ → ℤ, ∀ x : ℤ, ∃ d ∈ S, x ≡ a d [ZMOD (d : ℤ)]) ∧
      (∀ U : Finset ℕ, U ⊂ S → ∀ a : ℕ → ℤ,
        ∃ x : ℤ, ∀ d ∈ U, ¬ x ≡ a d [ZMOD (d : ℤ)])) ∧
    (∀ S : Finset ℕ, Irred S → S.card = k → m ≤ S.sup id) := by
  rw [ArithmeticIE.singleSum_eq hk,← ArithmeticIE.formula_eq hk]
  exact arithmetic_minimum hk

theorem sharp_status :
    Tendsto deficit atTop atTop ∧
    (Tendsto (fun k : ℕ => (leastModulus k:ℝ)/k) atTop (𝓝 (1/(1-Real.log 2))) ↔
      Tendsto (fun k : ℕ => (deficit k:ℝ)/k) atTop (𝓝 0)) ∧
    (Sharp.DenseRows → Tendsto (fun k : ℕ => (deficit k:ℝ)/k) atTop (𝓝 0)) :=
  ⟨strict_loss,sharp_iff_sublinear,fun rows => sharp_iff_sublinear.mp (Sharp.sharp_of_dense_rows rows)⟩

#print axioms exact_single
#print axioms ArithmeticIE.singleSum_spec
#print axioms ArithmeticIE.formula_spec
#print axioms ArithmeticIE.linearCode
#print axioms Ten.simultaneous
#print axioms ratio_sandwich
#print axioms sharp_status
#print axioms SharpPool.inverse_gap
#print axioms SharpPool.minimum_gap
#print axioms SharpPool.minimum_gap_powers
end E1189
