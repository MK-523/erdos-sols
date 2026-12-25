import JointPlanInjective

/-! # Lower bounds for rows used to place mandatory multipliers -/
noncomputable section
namespace E1189.Joint.Plan
open Finset Sharp Extra
open scoped Classical
set_option maxHeartbeats 3800000
set_option linter.unusedSectionVars false

variable {J : Type} [Fintype J] [DecidableEq J] {Q : J → Type} [∀ j, Fintype (Q j)]
  {m d R D : ℕ} {N : ℕ → ℕ} {b : Book (Prime m N) Q} {z : b.Frame N D}
  (c : Plan z d R)
open Chain

theorem row_room {A : Type} [Fintype A] (f : A → c.Label)
    (inj : Function.Injective f) (r : ℕ) (eq : ∀ i, Moduli c.lengths c.axes (f i) = r) :
    Fintype.card A ≤ (labels (Moduli c.lengths c.axes) r).card := by
  rw [←card_univ]
  exact card_le_card_of_injOn f (fun i _ => in_labels.mpr (eq i)) inj.injOn

theorem gate_room {r : ℕ} (eq : ∀ l, Moduli c.lengths c.axes (c.gt l) = r) :
    Fintype.card c.Gates ≤ (labels (Moduli c.lengths c.axes) r).card :=
  c.row_room c.gt (fun _ _ e => Sum.inl.inj e) r eq

theorem large_room (i : Fin m) {r : ℕ}
    (eq : ∀ l, Moduli c.lengths c.axes (c.sl ⟨i,l⟩) = r) :
    Fintype.card (c.LS i) ≤ (labels (Moduli c.lengths c.axes) r).card :=
  c.row_room (fun l : c.LS i => c.sl ⟨i,l⟩)
    (fun _ _ e => eq_of_heq (Sigma.mk.inj (Sum.inl.inj (Sum.inr.inj e))).2) r eq

theorem medium_room (j : J) {r : ℕ}
    (eq : ∀ l, Moduli c.lengths c.axes (c.sm ⟨j,l⟩) = r) :
    Fintype.card (c.MS j) ≤ (labels (Moduli c.lengths c.axes) r).card :=
  c.row_room (fun l : c.MS j => c.sm ⟨j,l⟩)
    (fun _ _ e => eq_of_heq (Sigma.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj e)))).2) r eq

theorem row_occupied {r : ℕ}
    (pos : 0 < (labels (Moduli c.lengths c.axes) r).card) :
    r ∈ rows (Moduli c.lengths c.axes) := by
  obtain ⟨l,hl⟩ := card_pos.mp pos
  exact mem_image.mpr ⟨l,mem_univ _,in_labels.mp hl⟩

theorem gate_present {r : ℕ} (eq : ∀ l, Moduli c.lengths c.axes (c.gt l) = r) :
    r ∈ rows (Moduli c.lengths c.axes) := by
  apply c.row_occupied
  apply lt_of_lt_of_le _ (c.gate_room eq)
  rw [Fintype.card_fin]
  exact prod_pos fun i _ => by have := c.ag i; omega

theorem large_present (i : Fin m) {r : ℕ}
    (eq : ∀ l, Moduli c.lengths c.axes (c.sl ⟨i,l⟩) = r)
    (pos : 0 < Fintype.card (c.LS i)) : r ∈ rows (Moduli c.lengths c.axes) :=
  c.row_occupied (pos.trans_le (c.large_room i eq))

theorem medium_present (j : J) {r : ℕ}
    (eq : ∀ l, Moduli c.lengths c.axes (c.sm ⟨j,l⟩) = r)
    (pos : 0 < Fintype.card (c.MS j)) : r ∈ rows (Moduli c.lengths c.axes) :=
  c.row_occupied (pos.trans_le (c.medium_room j eq))

/-- Pinning a prescribed collection at any one occupied and sufficiently large row. -/
theorem pins {r : ℕ} (T : Finset ℕ)
    (room : T.card ≤ (labels (Moduli c.lengths c.axes) r).card)
    (U : ℕ → Finset ℕ) (sub : T ⊆ U r) :
    ∃ must : ℕ → Finset ℕ,
      (∀ t ∈ T, ∃ n ∈ rows (Moduli c.lengths c.axes), t ∈ must n) ∧
      (∀ n ∈ rows (Moduli c.lengths c.axes), must n ⊆ U n) ∧
      (∀ n ∈ rows (Moduli c.lengths c.axes),
        (must n).card ≤ (labels (Moduli c.lengths c.axes) n).card) := by
  refine ⟨fun n => if n = r then T else ∅,?_,?_,?_⟩
  · intro t ht
    exact ⟨r,c.row_occupied ((card_pos.mpr ⟨t,ht⟩).trans_le room),by simpa using ht⟩
  · intro n _
    dsimp only
    split
    · next e => exact e.symm ▸ sub
    · exact empty_subset _
  intro n _
  dsimp only
  split
  · next e => exact e.symm ▸ room
  simp

#print axioms gate_present
#print axioms large_present
#print axioms medium_present
#print axioms pins
end E1189.Joint.Plan
