import CollisionCount
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace Credit357
open Finset

/-- Ordered pairs of distinct arguments in the same fiber of `f`. -/
def qPairs (A : Finset ℕ) (f : ℕ → ℕ) :=
  (A ×ˢ A).filter fun z => z.1 ≠ z.2 ∧ f z.1 = f z.2

/-- The second moment of the fiber sizes counts the diagonal together
with exactly the ordered off-diagonal pairs in `qPairs`. -/
theorem quotient_moments (A : Finset ℕ) (f : ℕ → ℕ) (B : ℕ)
    (bound : ∀ x ∈ A, f x < B) :
    A.card = (∑ y ∈ range B, (A.filter fun x => f x = y).card) ∧
    A.card + (qPairs A f).card =
      ∑ y ∈ range B, (A.filter fun x => f x = y).card^2 := by
  let F (y : ℕ) := A.filter fun x => f x = y
  have dis : (range B : Set ℕ).PairwiseDisjoint F := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro x hi hj
    exact ne ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  constructor
  · have cover : A = (range B).biUnion F := by
      ext x
      constructor
      · intro hx
        exact mem_biUnion.mpr ⟨f x, mem_range.mpr (bound x hx), mem_filter.mpr ⟨hx,rfl⟩⟩
      · intro hx
        obtain ⟨_,_,h⟩ := mem_biUnion.mp hx
        exact (mem_filter.mp h).1
    exact (congrArg Finset.card cover).trans (card_biUnion dis)
  · let P (y : ℕ) := F y ×ˢ F y
    let diag := A.image (fun x => (x,x))
    have pd : (range B : Set ℕ).PairwiseDisjoint P := by
      intro i hi j hj ne
      apply disjoint_left.mpr
      intro z zi zj
      exact disjoint_left.mp (dis hi hj ne) (mem_product.mp zi).1 (mem_product.mp zj).1
    have split : Disjoint diag (qPairs A f) := by
      apply disjoint_left.mpr
      intro z hz hp
      obtain ⟨x,_,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp hp).2.1 rfl
    have cover : diag ∪ qPairs A f = (range B).biUnion P := by
      ext ⟨x,y⟩
      constructor
      · intro hz
        rcases mem_union.mp hz with hd|hp
        · obtain ⟨t,ht,eq⟩ := mem_image.mp hd
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
          have mem : t ∈ F (f t) := mem_filter.mpr ⟨ht,rfl⟩
          exact mem_biUnion.mpr ⟨f t,mem_range.mpr (bound t ht),mem_product.mpr ⟨mem,mem⟩⟩
        · obtain ⟨pair,_,eq⟩ := mem_filter.mp hp
          obtain ⟨hx,hy⟩ := mem_product.mp pair
          exact mem_biUnion.mpr ⟨f x,mem_range.mpr (bound x hx),
            mem_product.mpr ⟨mem_filter.mpr ⟨hx,rfl⟩,mem_filter.mpr ⟨hy,eq.symm⟩⟩⟩
      · intro hz
        obtain ⟨t,_,hp⟩ := mem_biUnion.mp hz
        obtain ⟨hx,hy⟩ := mem_product.mp hp
        obtain ⟨ax,fx⟩ := mem_filter.mp hx
        obtain ⟨ay,fy⟩ := mem_filter.mp hy
        by_cases h : x = y
        · subst y
          exact mem_union_left _ (mem_image_of_mem _ ax)
        · exact mem_union_right _ (mem_filter.mpr
            ⟨mem_product.mpr ⟨ax,ay⟩,h,fx.trans fy.symm⟩)
    have dc : diag.card = A.card :=
      card_image_of_injective _ (fun _ _ eq => congrArg Prod.fst eq)
    calc
      _ = (diag ∪ qPairs A f).card := by rw [card_union_of_disjoint split, dc]
      _ = ∑ y ∈ range B, (P y).card := by rw [cover, card_biUnion pd]
      _ = _ := by
        apply sum_congr rfl
        intro y _
        exact (card_product (F y) (F y)).trans (Nat.pow_two _).symm

theorem quotient_cs (A : Finset ℕ) (f : ℕ → ℕ) (B : ℕ)
    (bound : ∀ x ∈ A, f x < B) :
    A.card^2 ≤ B*(A.card+(qPairs A f).card) := by
  obtain ⟨mass, moment⟩ := quotient_moments A f B bound
  have cs := sum_mul_sq_le_sq_mul_sq (range B) (fun _ => (1 : ℕ))
    (fun y => (A.filter fun x => f x = y).card)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one,
    card_range] at cs
  rw [← mass, ← moment] at cs
  exact cs

#print axioms quotient_moments
#print axioms quotient_cs
end Credit357
