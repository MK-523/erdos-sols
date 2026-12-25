import Exact
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Inclusion-exclusion for covering assignments
The finite arithmetic expression counts assignments modulo the members of A.
Each occurrence of a missed point contributes a cancellation factor 1−1.
-/
namespace E1189.ArithmeticIE
open Finset
open scoped Classical
set_option maxHeartbeats 1900000

/-- The signed arithmetic expression, with residue counts in the factor
indexed by each modulus. -/
def T (L : ℕ) (A : Finset ℕ) : ℤ :=
  ∑ U ∈ (range L).powerset, (-1:ℤ)^U.card *
    ∏ d ∈ A, ((d : ℤ) - ((U.image (fun x => x % d)).card : ℤ))

def choices (A : Finset ℕ) : Finset (↥A → ℕ) :=
  Fintype.piFinset (fun d : A => range d.val)

def missed (L : ℕ) {A : Finset ℕ} (a : ↥A → ℕ) :=
  (range L).filter fun x => ∀ d : A, x % d.val ≠ a d

def successful (L : ℕ) (A : Finset ℕ) :=
  (choices A).filter fun a => missed L a = ∅

variable {L : ℕ} {A U : Finset ℕ}

theorem avoid_set (hu : U ⊆ range L) :
    ((choices A).filter fun a => U ⊆ missed L a) =
      Fintype.piFinset (fun d : A => range d.val \ U.image (fun x => x % d.val)) := by
  ext a
  rw [mem_filter,choices,Fintype.mem_piFinset,Fintype.mem_piFinset]
  constructor
  · rintro ⟨ha,hm⟩ d
    refine mem_sdiff.mpr ⟨ha d,?_⟩
    rintro h
    obtain ⟨x,hx,eq⟩ := mem_image.mp h
    exact (mem_filter.mp (hm hx)).2 d eq
  · intro h
    refine ⟨fun d => (mem_sdiff.mp (h d)).1,?_⟩
    intro x hx
    exact mem_filter.mpr ⟨hu hx,fun d he =>
      (mem_sdiff.mp (h d)).2 (mem_image.mpr ⟨x,hx,he⟩)⟩

theorem avoid_count (hA : Valid A) (hu : U ⊆ range L) :
    (((choices A).filter fun a => U ⊆ missed L a).card : ℤ) =
    ∏ d ∈ A, ((d : ℤ) - ((U.image (fun x => x % d)).card : ℤ)) := by
  rw [avoid_set hu,Fintype.card_piFinset,Nat.cast_prod]
  rw [← prod_attach A (fun d => (d : ℤ) - ((U.image (fun x => x % d)).card : ℤ))]
  apply prod_congr rfl
  intro d _
  have sub : U.image (fun x => x % d.val) ⊆ range d.val := by
    intro v hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    exact mem_range.mpr (Nat.mod_lt _ (Nat.lt_trans Nat.zero_lt_one (hA _ d.property)))
  rw [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),card_range]

theorem alternating (s : Finset ℕ) :
    (∑ u ∈ s.powerset, (-1:ℤ)^u.card) = if s = ∅ then 1 else 0 := by
  have eq := prod_one_add (f:=fun _ : ℕ => (-1:ℤ)) s
  simp only [prod_const] at eq
  rw [← eq]
  by_cases he : s = ∅
  · simp [he]
  · have hn := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
    simp [he,zero_pow hn.ne']

theorem cancellation (L : ℕ) (a : ↥A → ℕ) :
    (∑ U ∈ (range L).powerset, if U ⊆ missed L a then (-1:ℤ)^U.card else 0) =
      if missed L a = ∅ then 1 else 0 := by
  have e : ((range L).powerset.filter fun U => U ⊆ missed L a) = (missed L a).powerset := by
    ext U
    rw [mem_filter,mem_powerset,mem_powerset]
    exact and_iff_right_of_imp fun h => h.trans (filter_subset _ _)
  rw [← sum_filter,e,alternating]

/-- The exact signed expression equals the unsigned number of covering
assignments of residues on the whole period. -/
theorem T_card (hA : Valid A) :
    T L A = ((successful L A).card : ℤ) := by
  calc
    _ = ∑ U ∈ (range L).powerset, ∑ a ∈ choices A,
        if U ⊆ missed L a then (-1:ℤ)^U.card else 0 := by
      unfold T
      apply sum_congr rfl
      intro U hu
      rw [← sum_filter,sum_const,nsmul_eq_mul,avoid_count hA (mem_powerset.mp hu),mul_comm]
    _ = ∑ a ∈ choices A, if missed L a = ∅ then (1:ℤ) else 0 := by
      rw [sum_comm]
      exact sum_congr rfl (fun a _ => cancellation L a)
    _ = _ := by rw [sum_boole,successful]

theorem T_nonneg (hA : Valid A) : 0 ≤ T L A := by
  rw [T_card hA];exact Nat.cast_nonneg _

#print axioms T_card
#print axioms T_nonneg
end E1189.ArithmeticIE
