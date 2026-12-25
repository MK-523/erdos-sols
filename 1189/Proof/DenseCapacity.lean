import DenseDensity
import Mathlib.Data.Fintype.BigOperators

/-! # The full numerical capacity of the nonempty medium rows -/
noncomputable section
namespace E1189.Dense
open Filter Finset SharpTail
open scoped Classical
set_option maxHeartbeats 2100000
variable {t b x n z : ℕ} {s : Scale t} {E P Q : Finset ℕ}

def tuples (s : Scale t) (b : ℕ) :=
  (band (b^s.c) (b^(s.r-s.c))).powerset.filter (BigTuple s b)

theorem mem_tuples (h : s.At b x) (v : BigTuple s b P) : P ∈ tuples s b := by
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_,v⟩
  intro p hp
  have i := mem_Ico.mp (v.allowed.sub (mem_image_of_mem (group b) hp))
  have pr := band_prime (v.primes p hp)
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt_of_not_ge fun l =>
    i.1.not_gt ((group_lt _ h.base pr).mpr l),(group_lt _ h.base pr).mp i.2⟩,pr⟩

variable (m : Partition s b x)

def subsets := m.I.powerset.filter Finset.Nonempty
def caps (E P : Finset ℕ) (J : Finset m.ι) :=
  (Icc 1 (b^s.a)).filter (Fits s m E P J)
def mult (J : Finset m.ι) := ∏ j ∈ J, (m.G j).card
def capacity (E : Finset ℕ) :=
  ∑ P ∈ tuples s b, ∑ J ∈ subsets m, (caps m E P J).card * mult m J

def choices (J : Finset m.ι) : Finset (↥J → ℕ) :=
  Fintype.piFinset fun j : J => m.G j

def entries (E P : Finset ℕ) (J : Finset m.ι) :=
  ((caps m E P J) ×ˢ (choices m J)).image fun w =>
    w.1 * (∏ j, w.2 j) * (∏ p ∈ P, p)

theorem entries_count (E P : Finset ℕ) (J : Finset m.ι) :
    (entries m E P J).card ≤ (caps m E P J).card * mult m J := by
  apply card_image_le.trans
  rw [card_product,choices,Fintype.card_piFinset,mult,
    ←prod_attach J (fun j => (m.G j).card)]
  exact le_rfl

theorem mem_subsets (mq : MidTuple s m Q) : Q.image m.group ∈ subsets m := by
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_,mq.used.image m.group⟩
  intro j hj
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
  exact (mq.primes q hq).1

theorem entry (mq : MidTuple s m Q) (fit : Fits s m E P (Q.image m.group) z) :
    z * (∏ q ∈ Q,q) * (∏ p ∈ P,p) ∈ entries m E P (Q.image m.group) := by
  let J := Q.image m.group
  have pick (j : m.ι) : ∃ q : ℕ, j ∈ J → q ∈ Q ∧ m.group q = j := by
    by_cases h : j ∈ J
    · obtain ⟨q,hq,eq⟩ := mem_image.mp h
      exact ⟨q, fun _ => ⟨hq,eq⟩⟩
    · exact ⟨0,fun hj => (h hj).elim⟩
  choose f hf using pick
  have ok : (fun j : J => f j.val) ∈ choices m J := by
    apply Fintype.mem_piFinset.mpr
    intro j
    obtain ⟨hq,eq⟩ := hf _ j.property
    simpa only [eq] using (mq.primes _ hq).2
  have val : (∏ j : J, f j.val) = ∏ q ∈ Q,q := by
    rw [show (∏ j : J, f j.val) = ∏ j ∈ J, f j from prod_attach _ _]
    unfold J
    rw [prod_image mq.separate]
    apply prod_congr rfl
    intro q hq
    obtain ⟨hq',eq⟩ := hf _ (mem_image_of_mem m.group hq)
    exact mq.separate hq' hq eq
  exact mem_image.mpr ⟨(z,fun j : J => f j.val),mem_product.mpr
    ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨fit.1,fit.2.1⟩,fit⟩,ok⟩,
    congrArg (fun y => z*y*(∏ p ∈ P,p)) val⟩

theorem count_capacity (h : s.At b x) (E : Finset ℕ) :
    (available s m E).card ≤ capacity m E := by
  have sub : available s m E ⊆ (tuples s b).biUnion
      (fun P => (subsets m).biUnion (entries m E P)) := by
    intro n hn
    obtain ⟨_,P,Q,z,bp,mq,fit,rfl⟩ := mem_filter.mp hn
    exact mem_biUnion.mpr ⟨P,mem_tuples h bp,
      mem_biUnion.mpr ⟨_,mem_subsets m mq,entry m mq fit⟩⟩
  apply ((card_le_card sub).trans card_biUnion_le).trans
  apply sum_le_sum
  intro P _
  exact card_biUnion_le.trans (sum_le_sum (fun J _ => entries_count m E P J))

#print axioms count_capacity
end E1189.Dense
