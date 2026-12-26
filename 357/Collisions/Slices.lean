import CollisionCount
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Credit357
open Finset

/-- Prefix sums starting after the first `l` terms, translated to start at zero. -/
def slice (S : ℕ → ℕ) (l i : ℕ) := S (l+i) - S l

variable {S : ℕ → ℕ} {m n l i j w : ℕ}

lemma slice_diff (g : Increasing S m n) (ij : i ≤ j) (jm : l+j ≤ m) :
    slice S l j - slice S l i = S (l+j) - S (l+i) := by
  have low := rise g (show l ≤ l+i by omega) (by omega)
  unfold slice
  omega

theorem slice_increasing (g : Increasing S m n) (wm : l+w ≤ m) :
    Increasing (slice S l) w n := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [slice]
  · intro i hi
    have base := rise g (show l ≤ l+i by omega) (by omega)
    have step := g.pos (l+i) (by omega)
    rw [slice, slice, ← Nat.add_assoc]
    omega
  · intro i hi
    have step := g.cap (l+i) (by omega)
    rw [slice, slice, ← Nat.add_assoc l i]
    omega
  · intro i j ij hj
    rw [slice_diff g (Nat.le_succ i) (by omega), slice_diff g (Nat.le_succ j) (by omega)]
    exact g.inc (l+i) (l+j) (by omega) (by omega)

/-- A collision in the slice maps to an original collision with first
block starting in the index interval `[l,l+w)`. -/
theorem slice_bound (g : Increasing S m n) (wm : l+w ≤ m) :
    (collisions (slice S l) w).card ≤
      ((collisions S m).filter fun x => l ≤ x.1 ∧ x.1 < l+w).card := by
  apply card_le_card_of_injOn
    (fun x : Pair => (l+x.1, l+x.2.1, l+x.2.2.1, l+x.2.2.2))
  · rintro ⟨i,j,u,v⟩ hx
    change (i,j,u,v) ∈ collisions (slice S l) w at hx
    change (l+i,l+j,l+u,l+v) ∈
      (collisions S m).filter (fun x => l ≤ x.1 ∧ x.1 < l+w)
    simp only [collisions, mem_filter, mem_product, mem_range, Ne, Prod.mk.injEq] at hx ⊢
    obtain ⟨⟨hi,hj,hu,hv⟩,ij,uv,ne,eq⟩ := hx
    rw [slice_diff g ij.le (by omega), slice_diff g uv.le (by omega)] at eq
    exact ⟨⟨⟨by omega,by omega,by omega,by omega⟩,by omega,by omega,by omega,eq⟩,
      by omega,by omega⟩
  · rintro ⟨i,j,u,v⟩ _ ⟨i',j',u',v'⟩ _ eq
    simp only [Prod.mk.injEq] at eq ⊢
    omega

/-- For disjoint intervals of terms the local ordered collision counts
sum to at most the total ordered collision count. Adjacent intervals are allowed. -/
theorem slice_budget (g : Increasing S m n) (U : Finset ℕ) (size : ℕ → ℕ)
    (inside : ∀ l ∈ U, l+size l ≤ m)
    (apart : ∀ l ∈ U, ∀ k ∈ U, l < k → l+size l ≤ k) :
    ∑ l ∈ U, (collisions (slice S l) (size l)).card ≤ (collisions S m).card := by
  let region (l : ℕ) := (collisions S m).filter fun x => l ≤ x.1 ∧ x.1 < l+size l
  have dis : (U : Set ℕ).PairwiseDisjoint region := by
    intro x hx y hy ne
    apply disjoint_left.mpr
    intro z hzx hzy
    have zx := (mem_filter.mp hzx).2
    have zy := (mem_filter.mp hzy).2
    rcases lt_or_gt_of_ne ne with h|h
    · have := apart x hx y hy h
      omega
    · have := apart y hy x hx h
      omega
  calc
    _ ≤ ∑ l ∈ U, (region l).card := sum_le_sum fun l hl => slice_bound g (inside l hl)
    _ = (U.biUnion region).card := (card_biUnion dis).symm
    _ ≤ _ := by
      apply card_le_card
      intro x hx
      obtain ⟨_,_,mem⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp mem).1

#print axioms slice_diff
#print axioms slice_increasing
#print axioms slice_bound
#print axioms slice_budget
end Credit357
