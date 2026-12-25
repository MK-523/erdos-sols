import Narrow
namespace E1189.Sharp
open Finset
open scoped Classical

/-- Outside any prescribed finite set, many admissible labels must be omitted.
Only irreducibility and the inclusion of earlier witnesses in the sieve are needed. -/
theorem outside_loss (r : ℕ) (F : Finset ℕ) :
    ∃ K : ℕ, ∀ S : Finset ℕ, Irred S → Disjoint S F → K ≤ S.card →
      ∀ x : ℕ, S.sup id ≤ x → r ≤ (pool x \ (S ∪ F)).card := by
  induction r generalizing F with
  | zero => exact ⟨0,fun _ _ _ _ _ _ => Nat.zero_le _⟩
  | succ r ih =>
    by_cases ex : ∃ W, Irred W ∧ Disjoint W F
    · obtain ⟨W,hw,hf⟩ := ex
      choose k hk using fun d : ℕ => ih (insert d F)
      refine ⟨max (max (W.sup id) (W.card+1)) (W.sup k),?_⟩
      intro S hs hd big x ub
      obtain ⟨b,c⟩ := max_le_iff.mp big
      obtain ⟨a,sm⟩ := max_le_iff.mp b
      have ns : ¬W ⊆ S := by
        intro m
        exact hs.2.2 W ⟨m,fun back => (Nat.not_lt.mpr (card_le_card back)) sm⟩ hw.2.1
      obtain ⟨d,mem,out⟩ := not_subset.mp ns
      have inc := (pool_spec hw).mpr (a.trans ((Nat.le_of_lt (size_lower ⟨S,hs,rfl,rfl⟩)).trans ub))
      have dF : d ∉ F := disjoint_left.mp hf mem
      have lost := hk d S hs (disjoint_insert_right.mpr ⟨out,hd⟩)
        ((le_sup mem).trans c) x ub
      have nd : d ∉ pool x \ (S ∪ insert d F) := by simp
      have sub : insert d (pool x \ (S ∪ insert d F)) ⊆ pool x \ (S ∪ F) := by
        apply insert_subset
        · exact mem_sdiff.mpr ⟨inc mem,by simp [out,dF]⟩
        exact sdiff_subset_sdiff Subset.rfl (union_subset_union Subset.rfl (subset_insert _ _))
      have cnt := card_le_card sub
      rw [card_insert_of_notMem nd] at cnt
      exact (Nat.succ_le_succ lost).trans cnt
    exact ⟨0,fun S hs hd => (ex ⟨S,hs,hd⟩).elim⟩

theorem unbounded_loss (r : ℕ) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ x ≥ leastModulus k, k+r ≤ (pool x).card := by
  obtain ⟨K,h⟩ := outside_loss r ∅
  refine ⟨max K 5,fun k hk x hx => ?_⟩
  obtain ⟨S,hs,card,eq⟩ := (exact_minimum k (by omega)).1
  have sup : S.sup id ≤ x := eq.trans_le hx
  have lost := h S hs (disjoint_empty_right _) (by omega) x sup
  rw [union_empty,card_sdiff_of_subset ((pool_spec hs).mpr sup)] at lost
  have := card_le_card ((pool_spec hs).mpr sup)
  omega

#print axioms unbounded_loss
end E1189.Sharp
