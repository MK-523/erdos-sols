import SharpMarginalSlots

/-! # Two descriptions of the random medium choices

To evaluate a single label we use a product over groups. To estimate higher
moments we first sample all selectors, then use a product over primes. Both
give the same measure, by the explicit change of finite coordinates below.
-/
noncomputable section
namespace E1189.SharpMarginal
open Finset
open scoped Classical
open SharpMoment SharpMoment.Test
set_option maxHeartbeats 2300000
variable {J : Type} [Fintype J] [DecidableEq J]
variable {S Q : J → Type} [∀ j, Fintype (S j)] [∀ j, Fintype (Q j)]
variable {W : Sigma Q → Type} [∀ z, Fintype (W z)]
variable (A : ∀ j, System (S j) (Q j) (fun q => W ⟨j,q⟩))

abbrev Joint := ∀ j, (A j).Space
abbrev Slots := ∀ j, ↥(A j).sample
abbrev Points (W : Sigma Q → Type) := ∀ z, W z

def split : Joint A ≃ Slots A × Points W where
  toFun y := (fun j => (y j).1, fun z => (y z.1).2 z.2)
  invFun p j := (p.1 j,fun q => p.2 ⟨j,q⟩)
  left_inv _ := rfl
  right_inv _ := rfl

def freq (s : Slots A) (z : Sigma Q) (v : W z) :=
  ((A z.1).choice z.2).prob (s z.1) v

def uniform (_s : Slots A) : ℚ := ∏ j, 1 / (Fintype.card ↥(A j).sample : ℚ)

def groupLaw (j : J) := (A j).law

theorem groupLaw_norm : (∑ y, wt (groupLaw A) y) = 1 := by
  simp only [wt,← Fintype.prod_sum,groupLaw]
  apply prod_eq_one
  intro j _
  exact (A j).law_norm

omit [DecidableEq J] [∀ z, Fintype (W z)] in
theorem uniform_nn (s : Slots A) : 0 ≤ uniform A s :=
  prod_nonneg fun _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _)

omit [∀ z, Fintype (W z)] in
theorem uniform_norm : ∑ s, uniform A s = 1 := by
  let u := fun j (_ : ↥(A j).sample) => 1 / (Fintype.card ↥(A j).sample : ℚ)
  have e : (∑ s, uniform A s) = ∏ j, ∑ t, u j t :=
    (Fintype.prod_sum (κ:=fun j => ↥(A j).sample) u).symm
  rw [e]
  apply prod_eq_one
  intro j _
  have pos : 0 < Fintype.card ↥(A j).sample := by
    rw [Fintype.card_coe];exact card_pos.mpr (A j).nonempty
  rw [Fintype.card_coe] at pos
  simp [u, (Nat.cast_pos (α:=ℚ)).mpr pos |>.ne']

omit [DecidableEq J] in
theorem split_weight (y : Joint A) :
    wt (groupLaw A) y = uniform A ((split A y).1) * wt (freq A (split A y).1) (split A y).2 := by
  unfold wt uniform
  rw [Fintype.prod_sigma,← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  change ((∏ q, ((A j).choice q).prob (y j).1 ((y j).2 q)) /
    (Fintype.card ↥(A j).sample : ℚ)) = (1 / (Fintype.card ↥(A j).sample : ℚ)) *
      (∏ q, ((A j).choice q).prob (y j).1 ((y j).2 q))
  ring

theorem total (E : Finset (Points W)) :
    (∑ y : Joint A with (split A y).2 ∈ E, wt (groupLaw A) y) =
      ∑ s, uniform A s * ∑ w ∈ E, wt (freq A s) w := by
  rw [sum_filter]
  let f := fun p : Slots A × Points W =>
    if p.2 ∈ E then uniform A p.1 * wt (freq A p.1) p.2 else 0
  calc
    _ = ∑ y, f (split A y) := by
      apply sum_congr rfl
      intro y _
      rw [split_weight A y]
    _ = ∑ p, f p := (split A).sum_comp _
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro s _
      simp only [f, sum_ite_mem, univ_inter, mul_sum]

#print axioms total
end E1189.SharpMarginal
