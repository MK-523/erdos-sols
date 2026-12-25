import SharpAvoidExtend
import SharpMomentSupport

/-!
# From the good medium outcome to sparse incidents

The number of passing labels on any fixed large-prime support is at most N.
Charge each eligible prime weight one and each ineligible prime the reciprocal
of its free-set size. Erasing the chosen ineligible prime from the supports
through it preserves the multiplicity bound. The resulting bound uses only
the sum of all charges, so it does not need a separate sum for each family
of group supports.
-/
noncomputable section
namespace E1189.SharpAvoid
open Finset
open scoped Classical
set_option maxHeartbeats 1700000
variable {I L : Type} [DecidableEq I] [Fintype I]
variable {W : I → Type} [∀ i, Fintype (W i)]
variable {D M : ℕ}

def charge (W : I → Type) [∀ i, Fintype (W i)] (eligible : Finset I) (i : I) : ℚ :=
  if i ∉ eligible then 1 / (Fintype.card (W i) : ℚ) else 1

omit [Fintype I] in
theorem charge_nn (eligible : Finset I) (i : I) : 0 ≤ charge W eligible i := by
  unfold charge
  split
  · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  · exact zero_le_one

omit [Fintype I] in
theorem charges (supp : L → Finset I) (eligible : Finset I) (e : L) :
    (∏ j ∈ remaining supp eligible e, (1:ℚ) / Fintype.card (W j)) =
      ∏ j ∈ supp e, charge W eligible j := by
  rw [remaining,prod_filter]
  rfl

theorem incidentSum (labels : Finset L) (supp : L → Finset I) (eligible : Finset I)
    (arity : ∀ e ∈ labels, (supp e).card ≤ D)
    (mult : SharpMoment.Multiplicity labels supp M) (i : I) (hi : i ∉ eligible) :
    (∑ e ∈ labels with i ∈ supp e,
      ∏ j ∈ remaining supp eligible e, (1:ℚ) / Fintype.card (W j)) ≤
      (1 / (Fintype.card (W i) : ℚ)) * (M * (1 + ∑ j, charge W eligible j)^D) := by
  let through := labels.filter (fun e => i ∈ supp e)
  let rest (e : L) := (supp e).erase i
  have m : SharpMoment.Multiplicity through rest M := by
    intro T
    apply le_trans _ (mult (insert i T))
    apply card_le_card
    intro e he
    obtain ⟨h,eq⟩ := mem_filter.mp he
    obtain ⟨he,hm⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨he, by rw [← eq]; exact (insert_erase hm).symm⟩
  have size (e : L) (he : e ∈ through) : (rest e).card ≤ D :=
    (card_le_card (erase_subset _ _)).trans (arity e (mem_filter.mp he).1)
  have b := SharpMoment.sum_products (charge W eligible) (charge_nn eligible)
    through rest m size
  apply le_trans _ (mul_le_mul_of_nonneg_left b (div_nonneg zero_le_one (Nat.cast_nonneg _)))
  rw [mul_sum]
  apply sum_le_sum
  intro e he
  have inside := (mem_filter.mp he).2
  have wt : charge W eligible i = 1 / (Fintype.card (W i) : ℚ) := if_pos hi
  rw [charges,← wt]
  exact (mul_prod_erase _ (charge W eligible) inside).symm.le

/-- The uniform bound can be read without a product over individual rows. -/
theorem sparseOfMultiplicity (labels : Finset L) (supp : L → Finset I) (eligible : Finset I)
    (arity : ∀ e ∈ labels, (supp e).card ≤ D)
    (mult : SharpMoment.Multiplicity labels supp M)
    (room : ∀ i ∉ eligible, (1 / (Fintype.card (W i) : ℚ)) *
      (M * (1 + ∑ j, charge W eligible j)^D) ≤ 1 / (4 * (D:ℚ))) :
    Sparse W labels supp eligible D :=
  fun i hi => (incidentSum labels supp eligible arity mult i hi).trans (room i hi)

/-- The eligible grid is covered whenever the free-set sizes absorb a common
multiplicity bound on all passing large-prime supports. -/
theorem gridOfMultiplicity (labels : Finset L) (supp : L → Finset I)
    (mark : L → ∀ i, W i → Prop) (eligible : Finset I)
    (nonempty : ∀ i ∉ eligible, Nonempty (W i))
    (single : ∀ e ∈ labels, ∀ i ∈ supp e, ∀ a b : W i, mark e i a → mark e i b → a = b)
    (pos : 0 < D) (arity : ∀ e ∈ labels, (supp e).card ≤ D)
    (mult : SharpMoment.Multiplicity labels supp M)
    (room : ∀ i ∉ eligible, (1 / (Fintype.card (W i) : ℚ)) *
      (M * (1 + ∑ j, charge W eligible j)^D) ≤ 1 / (4 * (D:ℚ)))
    (covered : ∀ x : ∀ i, W i, ∃ e ∈ labels, ∀ i ∈ supp e, mark e i (x i))
    (given : ∀ i ∈ eligible, W i) :
    ∃ e ∈ labels, (supp e ⊆ eligible) ∧
      ∀ i, ∀ h : i ∈ eligible, i ∈ supp e → mark e i (given i h) :=
  coveredGrid labels supp mark eligible nonempty single pos arity
    (sparseOfMultiplicity labels supp eligible arity mult room) covered given

#print axioms incidentSum
#print axioms gridOfMultiplicity
end E1189.SharpAvoid
