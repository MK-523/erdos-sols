import CollisionCount

namespace Credit357
open Finset

/-- Remove the second block of every collision in C.  If every equality in W
is represented in C in at least one order, the remaining sums are distinct. -/
theorem block_budget_of_cover (S : ℕ → ℕ) (B : ℕ)
    (W : Finset (ℕ × ℕ)) (C : Finset Pair)
    (bounded : ∀ x ∈ W, 1 ≤ S x.2 - S x.1 ∧ S x.2 - S x.1 ≤ B)
    (cover : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → S x.2 - S x.1 = S y.2 - S y.1 →
      (x.1,x.2,y.1,y.2) ∈ C ∨ (y.1,y.2,x.1,x.2) ∈ C) :
    W.card ≤ B + C.card := by
  let D := C.image (fun p => p.2.2)
  have h : (W \ D).card ≤ (Icc 1 B).card := by
    apply card_le_card_of_injOn (fun x => S x.2 - S x.1)
    · intro x hx
      exact mem_Icc.mpr (bounded x (mem_sdiff.mp hx).1)
    · intro x hx y hy e
      obtain ⟨xw,xd⟩ := mem_sdiff.mp hx
      obtain ⟨yw,yd⟩ := mem_sdiff.mp hy
      by_contra ne
      rcases cover x xw y yw ne e with hxy | hyx
      · exact yd (mem_image.mpr ⟨_,hxy,rfl⟩)
      · exact xd (mem_image.mpr ⟨_,hyx,rfl⟩)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h
  exact card_le_card_sdiff_add_card.trans (Nat.add_le_add h card_image_le)

/-- A family of positive block sums at most B costs at most B distinct
values and one ordered collision per extra block. -/
theorem block_budget (S : ℕ → ℕ) (m B : ℕ) (W : Finset (ℕ × ℕ))
    (ok : ∀ x ∈ W, x.1 < x.2 ∧ x.2 ≤ m ∧
      1 ≤ S x.2 - S x.1 ∧ S x.2 - S x.1 ≤ B) :
    W.card ≤ B + (collisions S m).card := by
  apply block_budget_of_cover S B W (collisions S m) (fun x hx => (ok x hx).2.2)
  intro x hx y hy ne e
  obtain ⟨xi,xm,_⟩ := ok x hx
  obtain ⟨yi,ym,_⟩ := ok y hy
  left
  simp only [collisions, mem_filter, mem_product, mem_range]
  exact ⟨⟨by omega,by omega,by omega,by omega⟩,xi,yi,ne,e⟩

/-- For increasing lists a repeated sum can be charged to the block with
later endpoint, so the budget needs only one order of each collision. -/
theorem block_budget_pairs (S : ℕ → ℕ) (m B : ℕ) (W : Finset (ℕ × ℕ))
    {n : ℕ} (g : Increasing S m n)
    (ok : ∀ x ∈ W, x.1 < x.2 ∧ x.2 ≤ m ∧
      1 ≤ S x.2 - S x.1 ∧ S x.2 - S x.1 ≤ B) :
    W.card ≤ B + (pairs S m).card := by
  apply block_budget_of_cover S B W (pairs S m) (fun x hx => (ok x hx).2.2)
  rintro ⟨i,j⟩ hx ⟨k,l⟩ hy ne e
  obtain ⟨ij,jm,_⟩ := ok (i,j) hx
  obtain ⟨kl,lm,_⟩ := ok (k,l) hy
  rcases lt_trichotomy j l with h | h | h
  · exact Or.inl (mem_pairs.mpr ⟨ij,kl,h,lm,e⟩)
  · subst l
    exact (ne (Prod.ext (no_tie g ij kl jm e) rfl)).elim
  · exact Or.inr (mem_pairs.mpr ⟨kl,ij,h,jm,e.symm⟩)

#print axioms block_budget_of_cover
#print axioms block_budget
#print axioms block_budget_pairs

end Credit357

