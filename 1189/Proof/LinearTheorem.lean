import SimpleAssembly
import SimpleResult
import SimpleTightScale
import LogCut
/-! # Unconditional linear growth for the minimum largest modulus

These results assume no prime estimates or conjectures. The elementary
argument gives a large absolute constant. The quantitative refinement
in Certificate.lean has additional numerical hypotheses.
-/
noncomputable section
namespace E1189.Simple
open Finset Construct Construct.Data Chain
open scoped Classical
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {u r w k : ℕ}


theorem huge_exists : ∃ z, Huge z :=
  ⟨max (10^12) (2000^(2*2000)),le_max_left _ _,le_max_right _ _⟩

theorem mono_family {x y : ℕ} (h : x ≤ y) : familyAt k x ⊆ familyAt k y := by
  intro S hs
  obtain ⟨i,b,l⟩ := familyAt_spec.mp hs
  exact familyAt_spec.mpr ⟨i,b,l.trans h⟩

theorem upper_and_count (hz : Huge w) (hk : start w ≤ k) :
    leastModulus k ≤ 360001*k ∧
    2^k ≤ (familyAt k (360001*k)).card ^ 130 := by
  obtain ⟨v,h,⟨a⟩,k0,k1,k2⟩ := tight_scales hz hk
  obtain ⟨d,c,rows,ap,bd,sz⟩ := instance_at h a k0 k1
  obtain ⟨m,n⟩ := result h a.E_large a.E_small a.E_card rows ap bd k0 sz
  exact ⟨m.trans k2,n.trans (Nat.pow_le_pow_left (card_le_card (mono_family k2)) 130)⟩

theorem linear : ∃ K, ∀ k ≥ K,
    13*(k+4) ≤ 4*leastModulus k ∧ leastModulus k ≤ 360001*k ∧
    2^k ≤ (familyAt k (360001*k)).card ^ 130 := by
  obtain ⟨z,hz⟩ := huge_exists
  exact ⟨max (FactorialSieve.threshold 360 100000) (start z),
    fun k hk => ⟨FactorialSieve.thirteen_fourths ((le_max_left _ _).trans hk),
      upper_and_count hz ((le_max_right _ _).trans hk)⟩⟩

theorem direct : ∃ K, ∀ k ≥ K,
    ∃ S : Finset ℕ, S.card = k ∧ (∀ d ∈ S, 1 < d ∧ d ≤ 360001*k) ∧
      (∃ a : ℕ → ℤ, ∀ x : ℤ, ∃ d ∈ S, x ≡ a d [ZMOD (d : ℤ)]) ∧
      (∀ T : Finset ℕ, T ⊂ S → ∀ b : ℕ → ℤ,
        ∃ x : ℤ, ∀ d ∈ T, ¬ x ≡ b d [ZMOD (d : ℤ)]) := by
  obtain ⟨K,h⟩ := linear
  refine ⟨max 5 K,fun k hk => ?_⟩
  have bound := (h k ((le_max_right _ _).trans hk)).2.1
  obtain ⟨S,hi,sz,eq⟩ := (exact_minimum k ((le_max_left _ _).trans hk)).1
  refine ⟨S,sz,fun d hd => ⟨hi.1 d hd,?_⟩, hi.2.1,?_⟩
  · rw [← eq] at bound
    exact (le_sup (f:=id) hd).trans bound
  · intro T sub b
    by_contra! no
    exact hi.2.2 T sub ⟨b,no⟩

#print axioms upper_and_count
#print axioms linear
#print axioms direct
end E1189.Simple
