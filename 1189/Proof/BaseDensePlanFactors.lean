import JointPlanProjection

/-! # Outside factors for typed rows -/
noncomputable section
namespace E1189.Joint.Plan
open Finset Extra Chain
open scoped Classical
set_option maxHeartbeats 3100000
variable {J : Type} [DecidableEq J] {Q : J → Type} [∀ j, Fintype (Q j)]
  {m d R D : ℕ} {N : ℕ → ℕ} {b : Book (Prime m N) Q} {z : b.Frame N D}
  (c : Plan z d R)

abbrev factor := Moduli c.lengths c.axes

theorem factor_gate (l : c.Gates) : c.factor (c.gt l) = ∏ i, c.g i := by
  change (∏ a ∈ univ.image c.cg, c.lengths a) = _
  rw [prod_image (show Function.Injective c.cg from fun _ _ he => Sum.inl.inj he).injOn]
  rfl

theorem factor_left (i : Fin m) (l : c.LS i) :
    c.factor (c.sl ⟨i,l⟩) = ∏ a, c.h i a := by
  have inj : Function.Injective (c.cl i) := fun _ _ he =>
    (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj he))).2
  change (∏ a ∈ univ.image (c.cl i), c.lengths a) = _
  rw [prod_image inj.injOn]
  rfl

theorem factor_right (j : J) (l : c.MS j) :
    c.factor (c.sm ⟨j,l⟩) = ∏ a, c.k j a := by
  have inj : Function.Injective (c.cm j) := fun _ _ he =>
    (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj he)))).2
  change (∏ a ∈ univ.image (c.cm j), c.lengths a) = _
  rw [prod_image inj.injOn]
  rfl

theorem factor_extra (l : c.Extras) :
    c.factor (c.ex l) = c.p (c.ep l) * ∏ i, c.g i := by
  change (∏ a ∈ insert (c.cp (c.ep l)) (univ.image c.cg), c.lengths a) = _
  rw [prod_insert (by simp [cg,cp]),prod_image
    (show Function.Injective c.cg from fun _ _ he => Sum.inl.inj he).injOn]
  rfl

theorem factor_cross (l : ↥b.labels) :
    c.factor (c.cr l) = (∏ i ∈ b.lg l.val,c.p i) * ∏ j ∈ b.medium l.val,c.q j := by
  have dis : Disjoint ((b.lg l.val).image c.cp) ((b.medium l.val).image c.cq) := by
    apply disjoint_left.mpr
    intro a h k
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    obtain ⟨j,_,e⟩ := mem_image.mp k
    cases e
  have pi : Function.Injective c.cp := by intro a b e;simpa [cp] using e
  have qi : Function.Injective c.cq := by intro a b e;simpa [cq] using e
  unfold factor Moduli
  rw [show c.axes (c.cr l) = (b.lg l.val).image c.cp ∪ (b.medium l.val).image c.cq from rfl,
    prod_union dis,prod_image pi.injOn,prod_image qi.injOn]
  rfl

omit [DecidableEq J] in
private theorem at_most_one {K : Type} {n r a : ℕ} (L : Reel K n r a)
    (l : L.Label) (f : K → c.Coord) {u : ℕ} (hu : 0 < u) (hf : ∀ i, c.lengths (f i) ≤ u) :
    (∏ j ∈ (L.limit l).image f,c.lengths j) ≤ u := by
  rcases l with i|i
  · simpa only [Reel.limit,image_empty,prod_empty] using (show 1 ≤ u from hu)
  · simpa only [Reel.limit,image_singleton,prod_singleton] using hf (L.digit i.val)

theorem factor_big (i : Prime m N) (l : (c.big i).Label) {u : ℕ}
    (hu : 0 < u) (hf : ∀ j, c.lengths (c.cd i.1 j) ≤ u) :
    c.factor (c.bg ⟨i,l⟩) ≤ c.p i * u := by
  change (∏ j ∈ insert (c.cp i) (((c.big i).limit l).image (c.cd i.1)), c.lengths j) ≤ _
  rw [prod_insert (by
    intro h
    obtain ⟨t,_,e⟩ := mem_image.mp h
    cases t <;> cases e)]
  exact Nat.mul_le_mul_left _ (at_most_one c _ l _ hu hf)

theorem factor_med (i : Sigma Q) (l : (c.mid i).Label) {u : ℕ}
    (hu : 0 < u) (hf : ∀ j, c.k i.1 j ≤ u) :
    c.factor (c.mi ⟨i,l⟩) ≤ c.q i * u := by
  change (∏ j ∈ insert (c.cq i) (((c.mid i).limit l).image (c.cm i.1)), c.lengths j) ≤ _
  rw [prod_insert (by simp [cq,cm])]
  exact Nat.mul_le_mul_left _ (at_most_one c _ l (c.cm i.1) hu hf)

#print axioms factor_cross
#print axioms factor_big
#print axioms factor_med
end E1189.Joint.Plan
