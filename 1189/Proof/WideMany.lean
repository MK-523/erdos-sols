import Fiber
import WideRowsBase

/-! # The large cross rows retain almost all cross labels -/
noncomputable section
namespace E1189.Construct.Data
open Finset Chain
open scoped Classical
set_option exponentiation.threshold 3500
set_option maxHeartbeats 2000000
variable {P : Type} [Fintype P] [LinearOrder P] (d : Data (Fin 17) P Unit)

theorem wide_pair_card_bound : Fintype.card d.Pair ≤ (Fintype.card P)^2 := by
  have h : Fintype.card d.Pair ≤ Fintype.card (P × P) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  simpa [Fintype.card_prod,pow_two] using h

theorem wideMany (large : ∀ j, 1 < d.width j)
    (cop : ∀ i j, i ≠ j → (d.width i).Coprime (d.width j)) :
    ∃ T : Finset ℕ, T ⊆ rows d.outsideProduct ∧
      (∀ r ∈ T, 10000 ≤ (labels d.outsideProduct r).card) ∧
      d.crossCount ≤ (∑ r ∈ T, (labels d.outsideProduct r).card) +
         10000 * (Fintype.card P)^2 ∧
      ∀ r ∈ T, ∃ p q, r = d.p p * d.p q ∧
        (labels d.outsideProduct r).card = d.R p * d.R q ∧ r ≠ d.H 0 := by
  let f (z : d.Pair) := d.blockProduct (d.crossBlock z)
  let n (z : d.Pair) := d.R z.val.1 * d.R z.val.2
  let S := univ.filter fun z => 10000 ≤ n z
  have inj : Function.Injective f := by
    intro z w e
    have h := d.block_inj large cop e
    simpa [crossBlock] using h
  have size (z : d.Pair) : (labels d.outsideProduct (f z)).card = n z :=
    d.fiber_count large cop (d.crossBlock z)
  refine ⟨S.image f,?_,?_,?_,?_⟩
  · intro r hr
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hr
    have h : 10000 ≤ n z := (mem_filter.mp hz).2
    exact (d.row_iff large cop _).mpr ⟨d.crossBlock z,
      show 0 < n z from lt_of_lt_of_le (by decide) h,rfl⟩
  · intro r hr
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hr
    rw [size]
    exact (mem_filter.mp hz).2
  · rw [sum_image inj.injOn]
    simp_rw [size]
    change (∑ z, n z) ≤ (∑ z ∈ S, n z) + _
    have small : (∑ _z : d.Pair, (10000 : ℕ)) ≤ 10000 * (Fintype.card P)^2 := by
      simpa [sum_const,Nat.mul_comm] using Nat.mul_le_mul_left 10000 d.wide_pair_card_bound
    refine le_trans ?_ (Nat.add_le_add_left small _)
    unfold S
    rw [sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro z _
    split <;> omega
  · intro r hr
    obtain ⟨z,_,rfl⟩ := mem_image.mp hr
    refine ⟨z.val.1,z.val.2,WideRows.cross_product d z,size z,?_⟩
    rw [← WideRows.sel_product d 0]
    intro e
    have eq := d.block_inj large cop e
    simp [crossBlock,selBlock] at eq

#print axioms wideMany
end E1189.Construct.Data
