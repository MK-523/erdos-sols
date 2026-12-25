import Random
import Certificate
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# A finite local lemma by conditioning on previously avoided events

An event may be empty. A bad event has conditional probability at most its
weight on avoiding events outside its neighbourhood. If every closed
neighbourhood has weight at most one quarter, the conditional probability
after avoiding *any* earlier list is at most twice its weight.
-/
noncomputable section
namespace E1189.SharpAvoid
open Finset
open scoped Classical
set_option maxHeartbeats 1700000
variable {Ω L : Type} [Fintype Ω]

def safe (bad : L → Ω → Prop) (S : Finset L) : Finset Ω :=
  univ.filter fun x => ∀ e ∈ S, ¬bad e x

theorem safe_iff (bad : L → Ω → Prop) (S : Finset L) (x : Ω) :
    x ∈ safe bad S ↔ ∀ e ∈ S, ¬bad e x := by simp [safe]

def hits (bad : L → Ω → Prop) (S : Finset L) (i : L) : Finset Ω :=
  (safe bad S).filter (bad i)

theorem hits_iff (bad : L → Ω → Prop) (S : Finset L) (i : L) (x : Ω) :
    x ∈ hits bad S i ↔ x ∈ safe bad S ∧ bad i x := mem_filter

def N (bad : L → Ω → Prop) (S : Finset L) : ℚ := (safe bad S).card
def H (bad : L → Ω → Prop) (S : Finset L) (i : L) : ℚ := (hits bad S i).card

theorem N_nn (bad : L → Ω → Prop) (S : Finset L) : 0 ≤ N bad S := Nat.cast_nonneg _

theorem loss (bad : L → Ω → Prop) (S A B : Finset L)
    (cover : ∀ i ∈ S, i ∈ A ∨ i ∈ B) :
    N bad A ≤ N bad S + ∑ i ∈ B, H bad A i := by
  have sub : safe bad A ⊆ safe bad S ∪ B.biUnion (hits bad A) := by
    intro x hx
    by_cases h : x ∈ safe bad S
    · exact mem_union_left _ h
    rw [safe_iff] at h
    push Not at h
    obtain ⟨i,hi,hbad⟩ := h
    have hb := (cover i hi).resolve_left (fun ha => (safe_iff _ _ _).mp hx i ha hbad)
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,hb,(hits_iff _ _ _ _).mpr ⟨hx,hbad⟩⟩)
  have m := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))
  unfold N H
  exact_mod_cast m

/-- Counting version of a conditional probability bound. No positivity
assumption on the conditioning event is necessary. -/
def IndependentBound (bad : L → Ω → Prop) (labels : Finset L)
    (near : L → L → Prop) (w : L → ℚ) : Prop :=
  ∀ i ∈ labels, ∀ A ⊆ labels, (∀ j ∈ A, ¬ near i j) → H bad A i ≤ w i * N bad A

def LocalBudget (labels : Finset L) (near : L → L → Prop) (w : L → ℚ) : Prop :=
  ∀ i ∈ labels, (∑ j ∈ labels with near i j, w j) ≤ 1/4

theorem conditioned (bad : L → Ω → Prop) (labels : Finset L)
    (near : L → L → Prop) (w : L → ℚ)
    (nn : ∀ i ∈ labels, 0 ≤ w i)
    (loc : LocalBudget labels near w) (indep : IndependentBound bad labels near w)
    (S : Finset L) (sub : S ⊆ labels) (i : L) (hi : i ∈ labels) :
    H bad S i ≤ 2 * w i * N bad S := by
  induction S using Finset.strongInductionOn generalizing i with
  | _ S ih =>
    let A := S.filter (fun j => ¬ near i j)
    let B := S.filter (near i)
    have sa : A ⊆ S := filter_subset _ _
    have sb : B ⊆ S := filter_subset _ _
    have cmp : H bad S i ≤ H bad A i := by
      apply Nat.cast_le.mpr
      apply card_le_card
      intro x hx
      obtain ⟨safeS,hit⟩ := (hits_iff _ _ _ _).mp hx
      exact (hits_iff _ _ _ _).mpr ⟨(safe_iff _ _ _).mpr
        (fun j hj => (safe_iff _ _ _).mp safeS j (sa hj)),hit⟩
    have cond := indep i hi A (sa.trans sub) (fun _ hj => (mem_filter.mp hj).2)
    have bound : N bad A ≤ 2 * N bad S := by
      by_cases ne : B.Nonempty
      · obtain ⟨j,hj⟩ := ne
        have strict : A ⊂ S := (ssubset_iff_of_subset sa).mpr
          ⟨j,sb hj,fun hm => (mem_filter.mp hm).2 (mem_filter.mp hj).2⟩
        have budget : ∑ j ∈ B, w j ≤ 1/4 := by
          apply le_trans _ (loc i hi)
          apply sum_le_sum_of_subset_of_nonneg
          · intro j hj
            exact mem_filter.mpr ⟨sub (sb hj),(mem_filter.mp hj).2⟩
          · intro j hj _
            exact nn j (mem_filter.mp hj).1
        have used : (∑ j ∈ B, H bad A j) ≤ 2 * (∑ j ∈ B, w j) * N bad A := by
          rw [mul_sum,sum_mul]
          exact sum_le_sum (fun j hj => ih A strict (sa.trans sub) j (sub (sb hj)))
        have paid := mul_le_mul_of_nonneg_right budget (N_nn bad A)
        have paid' := loss bad S A B (by
          intro j hj
          by_cases h : near i j
          · exact Or.inr (mem_filter.mpr ⟨hj,h⟩)
          · exact Or.inl (mem_filter.mpr ⟨hj,h⟩))
        linarith only [used,paid,paid']
      · have eq : A = S := Subset.antisymm sa (fun j hj =>
          mem_filter.mpr ⟨hj,fun h => ne ⟨j,mem_filter.mpr ⟨hj,h⟩⟩⟩)
        rw [eq]
        linarith only [N_nn bad S]
    apply (cmp.trans cond).trans
    rw [mul_assoc,mul_left_comm]
    exact mul_le_mul_of_nonneg_left bound (nn i hi)

/-- A finite asymmetric local lemma with a simple sufficient budget. -/
theorem simultaneous [Nonempty Ω] (bad : L → Ω → Prop) (labels : Finset L)
    (near : L → L → Prop) (w : L → ℚ)
    (refl : ∀ i ∈ labels, near i i) (nn : ∀ i ∈ labels, 0 ≤ w i)
    (loc : LocalBudget labels near w) (indep : IndependentBound bad labels near w) :
    ∃ x : Ω, ∀ i ∈ labels, ¬bad i x := by
  have pos (S : Finset L) (sub : S ⊆ labels) : 0 < N bad S := by
    induction S using Finset.induction_on with
    | empty =>
      have h : (safe bad (∅ : Finset L)).Nonempty := by
        obtain ⟨x⟩ := (inferInstance : Nonempty Ω)
        exact ⟨x,(safe_iff _ _ _).mpr (by simp)⟩
      exact Nat.cast_pos.mpr (card_pos.mpr h)
    | @insert i S _ ih =>
      have hi := sub (mem_insert_self i S)
      have ss : S ⊆ labels := (subset_insert _ _).trans sub
      have p := ih ss
      have b : w i ≤ 1/4 :=
        (single_le_sum (f:=w) (fun j hj => nn j (mem_filter.mp hj).1)
          (mem_filter.mpr ⟨hi,refl i hi⟩)).trans (loc i hi)
      have q := mul_le_mul_of_nonneg_right b p.le
      have c := conditioned bad labels near w nn loc indep S ss i hi
      have d := loss bad (insert i S) S {i} (by simp [or_comm])
      rw [sum_singleton] at d
      linarith only [p,q,c,d]
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.cast_pos.mp (pos labels (Subset.refl _)))
  exact ⟨x,(safe_iff _ _ _).mp hx⟩

#print axioms simultaneous
end E1189.SharpAvoid
