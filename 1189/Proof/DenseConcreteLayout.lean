import DenseConcreteFrame

/-! # All finite book layout conditions for the numerical schedule -/
noncomputable section
namespace E1189.Dense.Concrete.Data
open Finset SharpTail Joint
open scoped Classical
set_option maxHeartbeats 2500000
variable {t x b : ℕ} {s : Scale t} {m : Partition s b x}
variable {E P₀ : Finset ℕ} {n : Row m → ℕ} (a : Data m E P₀ n)

theorem book_unique (l : ℕ) (hl : l ∈ a.book.labels) (k : ℕ) (hk : k ∈ a.book.labels)
    (eq : a.book.lg l = a.book.lg k) (pos : a.book.position l = a.book.position k)
    (same : ∀ j ∈ a.book.md l, a.book.pick l j = a.book.pick k j) : l = k := by
  obtain ⟨⟨u,f⟩,rfl⟩ := a.labels.mp hl
  obtain ⟨⟨v,g⟩,rfl⟩ := a.labels.mp hk
  rw [a.lg,a.lg] at eq
  rw [a.pos,a.pos] at pos
  have key : u = v := a.route_inj (Prod.ext eq pos)
  subst v
  rw [a.md,a.picks,a.picks] at same
  have e : f = g := by
    funext j
    have y := same j.val j.property
    simp only [selectWord,dif_pos j.property] at y
    exact y
  rw [e]

theorem book_height (P : Finset (I s b)) (i : ℕ) :
    (∏ j ∈ a.book.groups P i, Fintype.card (Q m j)) ≤ x := by
  by_cases h : ∃ u, a.route u = (P,i)
  · obtain ⟨u,he⟩ := h
    have e := a.groups u
    rw [he] at e
    rw [show a.book.groups P i = mask u from e]
    exact (a.tag_bound u.2).2
  · have e : a.book.groups P i = ∅ := Function.extend_apply' mask (fun _ => ∅) _ h
    rw [e,prod_empty]
    have := a.base.limit
    omega

theorem layout : a.book.Layout s.D (2*s.r) (b^s.τ) x := by
  refine ⟨Nat.pow_pos a.base.pos,?_,?_,?_,?_,?_,a.book_unique,fun P i _ => a.book_height P i⟩
  · intro l hl
    obtain ⟨w,rfl⟩ := a.labels.mp hl
    rw [a.lg]
    have t := (shape (lift_family a.base.base w.1.1.property)).1
    have := t.trans card_image_le
    exact card_pos.mp (by omega)
  · intro l hl
    obtain ⟨w,rfl⟩ := a.labels.mp hl
    rw [a.lg]
    have t := (shape (lift_family a.base.base w.1.1.property)).2.1
    rwa [card_image_of_injOn (lift_inj a.base.base w.1.1.property)] at t
  · intro l hl
    obtain ⟨w,rfl⟩ := a.labels.mp hl
    rw [a.md]
    exact (a.tag_bound w.1.2).1
  · intro l hl
    obtain ⟨w,rfl⟩ := a.labels.mp hl
    rw [a.lg,a.pos,lift_card a.base.base w.1.1.property]
    exact (a.slot w.1.1 w.1.2).isLt
  · intro l hl
    obtain ⟨w,rfl⟩ := a.labels.mp hl
    rw [a.md,a.lg,a.pos]
    exact (a.groups w.1).symm
#print axioms layout
end E1189.Dense.Concrete.Data
