import APDensity

/-! The total variation of an increasing list controls disjoint local spans. -/

namespace Credit357
open Finset

def termAt (S : ℕ → ℕ) (i : ℕ) := S (i+1)-S i

variable {S : ℕ → ℕ} {m n : ℕ}

/-- The sum of the differences between last and first terms of pairwise
disjoint stretches is at most the global upper bound for a term. -/
theorem span_sum (g : Increasing S m n) (U : Finset ℕ) (w : ℕ → ℕ)
    (inside : ∀ l ∈ U, l+w l+2 ≤ m)
    (apart : ∀ l ∈ U, ∀ k ∈ U, l < k → l+w l+2 ≤ k) :
    ∑ l ∈ U, (termAt S (l+w l+1) - termAt S l) ≤ n := by
  let region (l : ℕ) := Ico (termAt S l) (termAt S (l+w l+1))
  have orderedTerms (l : ℕ) (hl : l ∈ U) (k : ℕ) (hk : k ∈ U) (lt : l < k) :
      termAt S (l+w l+1) < termAt S k := by
    have km := inside k hk
    exact g.inc _ _ (apart l hl k hk lt) (by omega)
  have dis : (U : Set ℕ).PairwiseDisjoint region := by
    intro l hl k hk ne
    apply disjoint_left.mpr
    intro z zl zk
    obtain ⟨lo,hi⟩ := mem_Ico.mp zl
    obtain ⟨lo',hi'⟩ := mem_Ico.mp zk
    rcases lt_or_gt_of_ne ne with lt|gt
    · have := orderedTerms l hl k hk lt
      omega
    · have := orderedTerms k hk l hl gt
      omega
  have cover : U.biUnion region ⊆ range n := by
    intro z hz
    obtain ⟨l,hl,mem⟩ := mem_biUnion.mp hz
    have upper : termAt S (l+w l+1) ≤ n := by
      have cap := g.cap (l+w l+1) (inside l hl)
      unfold termAt
      omega
    exact mem_range.mpr ((mem_Ico.mp mem).2.trans_le upper)
  calc
    _ = ∑ l ∈ U, (region l).card := by simp only [region,Nat.card_Ico]
    _ = (U.biUnion region).card := (card_biUnion dis).symm
    _ ≤ (range n).card := card_le_card cover
    _ = n := card_range n

#print axioms span_sum

end Credit357

