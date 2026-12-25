import JointPlanAxis
noncomputable section
namespace E1189.Joint
open Finset Sharp Extra
open scoped Classical
set_option maxHeartbeats 3400000
set_option linter.unusedSectionVars false
variable {J : Type} [Fintype J] [DecidableEq J] {Q : J → Type} [∀ j, Fintype (Q j)]
  {m d R D : ℕ} {N : ℕ → ℕ} {b : Book (Prime m N) Q} {z : b.Frame N D}
namespace Plan
variable (c : Plan z d R)

open Chain
theorem cross_product (l : ↥b.labels) :
    Moduli c.lengths c.axes (c.cr l) = (∏ i ∈ b.lg l.val, c.p i) *
      (∏ j ∈ b.md l.val, c.q (b.coord l.val j)) := by
  change (∏ i ∈ (b.lg l.val).image c.cp ∪ (b.medium l.val).image c.cq, c.lengths i) = _
  have left : Function.Injective c.cp := by
    intro u v h
    simpa only [cp,Sum.inr.injEq,Sum.inl.injEq] using h
  have right : Function.Injective c.cq := by
    intro u v h
    simpa only [cq,Sum.inr.injEq] using h
  have dis : Disjoint ((b.lg l.val).image c.cp) ((b.medium l.val).image c.cq) := by
    rw [disjoint_left]
    intro i hi hj
    obtain ⟨p,_,rfl⟩ := mem_image.mp hi
    obtain ⟨q,_,he⟩ := mem_image.mp hj
    cases he
  rw [prod_union dis,prod_image left.injOn,prod_image right.injOn,Book.medium,
    prod_image (b.coord_inj l.val).injOn]
  rfl

#print axioms cross_product
end Plan
end E1189.Joint
