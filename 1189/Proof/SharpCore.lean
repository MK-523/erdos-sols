import Complete
import SharpRange
import SharpLowerExponent
import SharpReduction
import SharpMarginal
import SharpMoment
import SharpSettings

/-! Unconditional theorems, and the precise remaining construction hypothesis. -/
namespace E1189
open Filter Topology Finset

theorem arithmetic_minimum {k : ℕ} (hk : 5 ≤ k) :
    let m := ArithmeticIE.formula k
    (∃ S : Finset ℕ, S.card = k ∧ S.sup id = m ∧
      (∀ n ∈ S, 1 < n) ∧
      (∃ a : ℕ → ℤ, ∀ x : ℤ, ∃ d ∈ S, x ≡ a d [ZMOD (d : ℤ)]) ∧
      (∀ U : Finset ℕ, U ⊂ S → ∀ a : ℕ → ℤ,
        ∃ x : ℤ, ∀ d ∈ U, ¬ x ≡ a d [ZMOD (d : ℤ)])) ∧
    (∀ S : Finset ℕ, Irred S → S.card = k → m ≤ S.sup id) := by
  intro m
  have h := ArithmeticIE.formula_spec hk
  obtain ⟨S,hs,hk',eq⟩ := h.1
  refine ⟨⟨S,hk',eq,hs.1,hs.2.1,?_⟩,fun U hu hc => h.2 ⟨U,hu,hc,rfl⟩⟩
  intro U sub a
  by_contra! cover
  exact hs.2.2 _ sub ⟨a,cover⟩

theorem arithmetic_sharp (h : Sharp.DenseRows) :
    Tendsto (fun k : ℕ => (ArithmeticIE.formula k:ℝ) / k)
      atTop (𝓝 (1/(1-Real.log 2))) := by
  apply (Sharp.sharp_of_dense_rows h).congr'
  exact (eventually_ge_atTop 5).mono fun k hk => by simp only [ArithmeticIE.formula_eq hk]

#print axioms arithmetic_minimum
#print axioms ratio_sandwich
#print axioms strict_loss
#print axioms FactorialSieve.pool_density
#print axioms SharpPool.correction_limit
#print axioms Sharp.Gate.all_labels
#print axioms Sharp.Rows.sound
#print axioms arithmetic_sharp
end E1189
