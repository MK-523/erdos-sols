import Construct
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Exact label counts

The gate count includes patterns with zero or one active group and
the last row includes just one orientation for each cross-group pair.
-/
noncomputable section
namespace E1189.Construct.Data
open Finset
open scoped Classical

variable {I P Q : Type} [Fintype I] [DecidableEq I] (d : Data I P Q)

def F : ℕ := (∏ i, (d.g i - 1)) + ∑ i, ∏ j ∈ (univ : Finset I).erase i, (d.g j - 1)

def options (k : Option I) (j : I) : Finset (Fin (d.g j)) :=
  if k = some j then {d.zero j} else univ.erase (d.zero j)

def patterns (k : Option I) := Fintype.piFinset (d.options k)

theorem patterns_iff (k : Option I) (w : d.Gate) :
    w ∈ d.patterns k ↔ ∀ j, (w j = d.zero j ↔ k = some j) := by
  rw [patterns,Fintype.mem_piFinset]
  apply forall_congr'
  intro j
  by_cases h : k = some j <;> simp [options,h]

theorem pattern_unique {w : d.Gate} {k t : Option I}
    (hk : w ∈ d.patterns k) (ht : w ∈ d.patterns t) : k = t := by
  have he (j : I) : k = some j ↔ t = some j :=
    ((d.patterns_iff k w).mp hk j).symm.trans ((d.patterns_iff t w).mp ht j)
  cases k with
  | none =>
    cases t with
    | none => rfl
    | some i => exact (he i).mpr rfl
  | some i => exact ((he i).mp rfl).symm

theorem pattern_partition :
    univ.filter (fun w : d.Gate => ¬ Gates.two (fun i y => y = d.zero i) w) =
      univ.biUnion d.patterns := by
  ext w
  simp only [mem_filter,mem_univ,true_and,mem_biUnion]
  constructor
  · intro small
    by_cases hit : ∃ i, w i = d.zero i
    · obtain ⟨i,hi⟩ := hit
      refine ⟨some i,(d.patterns_iff _ _).mpr ?_⟩
      intro j
      constructor
      · intro hj
        exact congrArg some (by_contra fun ne => small ⟨i,j,ne,hi,hj⟩)
      · intro e
        cases e
        exact hi
    · exact ⟨none,(d.patterns_iff _ _).mpr (fun j =>
        ⟨fun hj => (hit ⟨j,hj⟩).elim,fun h => nomatch h⟩)⟩
  · rintro ⟨k,hk⟩ ⟨i,j,ne,hi,hj⟩
    have hz := (d.patterns_iff k w).mp hk
    exact ne (Option.some.inj (((hz i).mp hi).symm.trans ((hz j).mp hj)))

theorem no_active :
    (d.patterns none).card = ∏ j, (d.g j - 1) := by
  rw [patterns,Fintype.card_piFinset]
  apply prod_congr rfl
  intro j _
  simp [options,card_erase_of_mem]

theorem one_active (i : I) :
    (d.patterns (some i)).card = ∏ j ∈ (univ : Finset I).erase i, (d.g j - 1) := by
  rw [patterns,Fintype.card_piFinset]
  rw [← prod_erase (univ : Finset I) (a:=i) (f:=fun j => (d.options (some i) j).card)
      (by simp [options])]
  apply prod_congr rfl
  intro j hj
  have h := (mem_erase.mp hj).1
  simp [options,Ne.symm h,card_erase_of_mem]

theorem gates_card : Fintype.card d.GRow = d.F := by
  have hd : (↑(univ : Finset (Option I)) : Set (Option I)).PairwiseDisjoint d.patterns := by
    intro k _ t _ ne
    exact disjoint_left.mpr fun _ hk ht => ne (d.pattern_unique hk ht)
  unfold GRow
  rw [Fintype.card_subtype,d.pattern_partition,card_biUnion hd,Fintype.sum_option]
  simp only [no_active,one_active,F]

variable [Fintype P] [Fintype Q] [LinearOrder P]

def crossCount : ℕ := ∑ u : d.Pair, d.R u.val.1 * d.R u.val.2

theorem raw_count :
    Fintype.card d.Label =
      d.F + ((∑ i, (d.H i - d.J i)) + ((∑ b, (d.q b - d.r b)) +
      ((∑ a, d.singles a) + ((∑ a, d.h a) +
      ((∑ a, ∑ b, d.t a b * d.r b) + d.crossCount))))) := by
  unfold Label
  simp only [Fintype.card_sum,gates_card,HRow,QRow,PRow,SRow,MRow,XRow,
    Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,crossCount]

def count : ℕ :=
  d.F + (∑ i, (d.H i - d.J i)) + (∑ b, (d.q b - d.r b)) +
  (∑ a, (d.p a - d.R a)) + (∑ a, ∑ b, (d.r b - 1) * d.t a b) + d.crossCount

omit [Fintype I] [LinearOrder P] in
theorem large_count (ok : d.Fits) (hr : ∀ b, 1 ≤ d.r b) (a : P) :
    d.singles a + d.h a + ∑ b, d.t a b * d.r b =
      d.p a - d.R a + ∑ b, (d.r b - 1) * d.t a b := by
  have hm : ∑ b, d.t a b * d.r b = (∑ b, (d.r b - 1) * d.t a b) + d.A a := by
    unfold A
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro b _
    rw [Nat.mul_comm (d.t a b),← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (hr b)]
  rw [hm]
  unfold singles
  have := ok.large a
  omega

/-- The nonbase part of the cardinality identity (6). -/
theorem label_count (ok : d.Fits) (hr : ∀ b, 1 ≤ d.r b) :
    Fintype.card d.Label = d.count := by
  have he := Finset.sum_congr (s₁:=univ) (s₂:=univ) rfl
    (fun a _ => d.large_count ok hr a)
  simp only [sum_add_distrib] at he
  rw [raw_count,count]
  omega

#print axioms gates_card
#print axioms label_count
end E1189.Construct.Data

