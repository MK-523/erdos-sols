import SharpAvoid

/-!
# The eligible grid is covered

If all assignments from free sets are covered for one good medium outcome,
then every assignment on the eligible coordinates is covered by a passing
class supported entirely on those coordinates. No free set on the eligible
coordinates needs to be assumed nonempty.
-/
noncomputable section
namespace E1189.SharpAvoid
open Finset
open scoped Classical
set_option maxHeartbeats 1700000
variable {I L : Type} [DecidableEq I] [Fintype I]
variable {W : I → Type} [∀ i, Fintype (W i)]
variable (labels : Finset L) (supp : L → Finset I)
variable (mark : L → ∀ i, W i → Prop) (eligible : Finset I)

def remaining (supp : L → Finset I) (eligible : Finset I) (e : L) :=
  (supp e).filter fun i => i ∉ eligible

/-- The finite incident-sum hypothesis for ineligible coordinates.
Each label is counted separately, even when several prescribe the same tuple. -/
def Sparse (W : I → Type) [∀ i, Fintype (W i)]
    (labels : Finset L) (supp : L → Finset I) (eligible : Finset I) (D : ℕ) : Prop :=
  ∀ i ∉ eligible, (∑ e ∈ labels with i ∈ supp e,
    ∏ j ∈ remaining supp eligible e, (1:ℚ) / Fintype.card (W j)) ≤ 1 / (4 * (D:ℚ))

theorem extend
    (nonempty : ∀ i ∉ eligible, Nonempty (W i))
    (single : ∀ e ∈ labels, ∀ i ∈ supp e, ∀ a b : W i, mark e i a → mark e i b → a = b)
    {D : ℕ} (pos : 0 < D) (arity : ∀ e ∈ labels, (supp e).card ≤ D)
    (budget : Sparse W labels supp eligible D)
    (given : ∀ i ∈ eligible, W i)
    (clear : ∀ e ∈ labels, (supp e ⊆ eligible) →
      ¬ (∀ i, ∀ h : i ∈ eligible, i ∈ supp e → mark e i (given i h))) :
    ∃ x : ∀ i, W i, (∀ i, ∀ h : i ∈ eligible, x i = given i h) ∧
      ∀ e ∈ labels, ¬ (∀ i ∈ supp e, mark e i (x i)) := by
  let inst : ∀ i, Nonempty (W i) := fun i => by
    by_cases hi : i ∈ eligible
    · exact ⟨given i hi⟩
    · exact nonempty i hi
  let rem := remaining supp eligible
  let active := labels.filter fun e => (rem e).Nonempty
  have in_supp (e : L) : rem e ⊆ supp e := filter_subset _ _
  have sub : active ⊆ labels := filter_subset _ _
  have few (i : I) : (∑ e ∈ active with i ∈ rem e,
      ∏ j ∈ rem e, (1:ℚ) / Fintype.card (W j)) ≤ 1 / (4 * (D:ℚ)) := by
    by_cases hi : i ∈ eligible
    · have eq : active.filter (fun e => i ∈ rem e) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        exact (mem_filter.mp (mem_filter.mp he).2).2 hi
      rw [eq,sum_empty]
      exact div_nonneg zero_le_one (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    · apply le_trans _ (budget i hi)
      apply sum_le_sum_of_subset_of_nonneg
      · intro e he
        obtain ⟨mem,here⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨sub mem,in_supp e here⟩
      · exact fun e _ _ => chance_nn (W:=W) rem e
  obtain ⟨y,hy⟩ := avoid active rem mark
    (fun e he i hi => single e (sub he) i (in_supp e hi))
    (fun _ he => (mem_filter.mp he).2) pos
    (fun e he => (card_le_card (in_supp e)).trans (arity e (sub he))) few
  let x : ∀ i, W i := fun i => if h : i ∈ eligible then given i h else y i
  have keep (i : I) (hi : i ∈ eligible) : x i = given i hi := dif_pos hi
  refine ⟨x,keep,?_⟩
  intro e he bad
  by_cases inside : supp e ⊆ eligible
  · apply clear e he inside
    intro i hi hm
    rw [← keep i hi]
    exact bad i hm
  · have active_e : e ∈ active := by
      obtain ⟨i,hi,ni⟩ := not_subset.mp inside
      exact mem_filter.mpr ⟨he,i,mem_filter.mpr ⟨hi,ni⟩⟩
    apply hy e active_e
    intro i hi
    obtain ⟨here,out⟩ := mem_filter.mp hi
    simpa only [x,dif_neg out] using bad i here

theorem coveredGrid
    (nonempty : ∀ i ∉ eligible, Nonempty (W i))
    (single : ∀ e ∈ labels, ∀ i ∈ supp e, ∀ a b : W i, mark e i a → mark e i b → a = b)
    {D : ℕ} (pos : 0 < D) (arity : ∀ e ∈ labels, (supp e).card ≤ D)
    (budget : Sparse W labels supp eligible D)
    (covered : ∀ x : ∀ i, W i, ∃ e ∈ labels, ∀ i ∈ supp e, mark e i (x i))
    (given : ∀ i ∈ eligible, W i) :
    ∃ e ∈ labels, (supp e ⊆ eligible) ∧
      ∀ i, ∀ h : i ∈ eligible, i ∈ supp e → mark e i (given i h) := by
  by_contra missing
  have clear : ∀ e ∈ labels, (supp e ⊆ eligible) →
      ¬ (∀ i, ∀ h : i ∈ eligible, i ∈ supp e → mark e i (given i h)) :=
    fun e he sub bad => missing ⟨e,he,sub,bad⟩
  obtain ⟨x,_,hx⟩ := extend labels supp mark eligible nonempty single pos arity budget given clear
  obtain ⟨e,he,hit⟩ := covered x
  exact hx e he hit

#print axioms extend
#print axioms coveredGrid
end E1189.SharpAvoid
