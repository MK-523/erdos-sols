import StrongMass
import SimpleCompact
import EverySize

/-! # End-to-end linear bound in Erdős 1189

The main assertions have no unproved numerical inputs.
See direct_integer_statement for a formulation bypassing the solver,
and simultaneous for the strengthened quantitative version.
-/
noncomputable section
namespace E1189.Simple
open Finset Construct Construct.Data Chain
open scoped Classical
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {u r w k : ℕ}


theorem simultaneous : ∃ K : ℕ, ∀ k ≥ K, Compressed k (6889*k) (3/20 * harmonic k) := by
  obtain ⟨s,w,hs,hz,hw⟩ := sharper_exists
  refine ⟨start w,fun k hk => ?_⟩
  obtain ⟨u,h,su,⟨a⟩,k0,k1,k2⟩ := sharper_scales hz hw hk
  obtain ⟨d,c,rows,ap,bd,sz⟩ := sharper_instance_at h hs su a k0 k1
  have mass := baseline_fraction (k:=k) h a (by omega)
  exact compact_result h a.E_large a.E_small a.E_card rows ap bd k0 sz (by omega) mass

theorem main : ∃ K : ℕ, ∀ k ≥ K,
    13*(k+4) ≤ 4*leastModulus k ∧ leastModulus k ≤ 6889*k ∧
    (3/20) * harmonic k ≤ maxReciprocal k ∧
    2^k ≤ (qualifying k (6889*k) (3/20 * harmonic k)).card ^ 130 := by
  obtain ⟨K,h⟩ := simultaneous
  obtain ⟨L,g⟩ := linear
  refine ⟨max L K,fun k hk => ?_⟩
  have q := h k ((le_max_right _ _).trans hk)
  exact ⟨(g k ((le_max_left _ _).trans hk)).1,q.minimum,q.reciprocalMaximum,q.count⟩

theorem direct_integer_statement : ∃ K : ℕ, ∀ k ≥ K,
    ∃ S : Finset ℕ, S.card = k ∧ (∀ d ∈ S, 1 < d ∧ d ≤ 6889*k) ∧
      (∃ a : ℕ → ℤ, ∀ x : ℤ, ∃ d ∈ S, x ≡ a d [ZMOD (d : ℤ)]) ∧
      (∀ T : Finset ℕ, T ⊂ S → ∀ b : ℕ → ℤ,
        ∃ x : ℤ, ∀ d ∈ T, ¬ x ≡ b d [ZMOD (d : ℤ)]) ∧
      (3/20 : ℚ) * (∑ i ∈ range k, 1 / ((i:ℚ)+1)) ≤ ∑ d ∈ S, 1 / (d:ℚ) := by
  obtain ⟨K,h⟩ := simultaneous
  refine ⟨K,fun k hk => ?_⟩
  obtain ⟨S,hi,sz,massCut,lb⟩ := (h k hk).witness
  refine ⟨S,sz,fun d hd => ⟨hi.1 d hd,(le_sup (f:=id) hd).trans massCut⟩,hi.2.1,?_,lb⟩
  intro T sub b
  by_contra! no
  exact hi.2.2 T sub ⟨b,no⟩

theorem linear_search : ∃ K : ℕ, ∀ k ≥ K,
    IsLeast (Largest k) (first k (k+1) (6889*k-(k+1))) := by
  obtain ⟨K,h⟩ := simultaneous
  refine ⟨max 5 K,fun k hk => ?_⟩
  have hk' : 5 ≤ k := (le_max_left _ _).trans hk
  rw [bounded_search hk' (h k ((le_max_right _ _).trans hk)).minimum]
  exact exact_minimum k hk'

theorem count_interpretation {S : Finset ℕ} :
    S ∈ qualifying k (6889*k) (3/20 * harmonic k) ↔
      Irred S ∧ S.card = k ∧ S.sup id ≤ 6889*k ∧
      3/20 * harmonic k ≤ reciprocal S := by
  rw [qualifying,mem_filter,familyAt_spec]
  tauto

#print axioms simultaneous
#print axioms main
#print axioms direct_integer_statement
#print axioms linear_search
#print axioms count_interpretation
end E1189.Simple
