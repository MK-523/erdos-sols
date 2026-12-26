import GeneralRuns
import RunCount
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Count different length pairs in an interval at an arbitrary offset.
The terminal term determines the integer location of the two windows. -/
namespace Credit357
open Finset
set_option maxHeartbeats 2300000
variable {S : ℕ → ℕ} {m n q a b : ℕ}

def vacancies (S : ℕ → ℕ) (m a b : ℕ) := Icc (a+1) b \ values S m

def ofLength (S : ℕ → ℕ) (m q : ℕ) :=
  (pairs S m).filter (fun x => x.2.2.2-x.2.2.1=q)

theorem length_budget (S : ℕ → ℕ) (m : ℕ) (U : Finset ℕ) :
    ∑ q ∈ U, (ofLength S m q).card ≤ (pairs S m).card := by
  have dis : (U : Set ℕ).PairwiseDisjoint (ofLength S m) := by
    intro x _ y _ ne
    apply disjoint_left.mpr
    intro z hx hy
    exact ne ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  rw [← card_biUnion dis]
  apply card_le_card
  intro x hx
  obtain ⟨q,_,h⟩ := mem_biUnion.mp hx
  exact (mem_filter.mp h).1

def readT (S : ℕ → ℕ) (q : ℕ) (x : Pair) :=
  let l := x.2.2.2
  (S l - S (l-1) - q) / (q+1)

lemma survivors_le (g : Increasing S m n) (qp : 0 < q) (start : q*q ≤ a) :
    (survivors S m a b q).card ≤ (ofLength S m q).card := by
  classical
  have sub : survivors S m a b q ⊆ (ofLength S m q).image (readT S q) := by
    intro t ht
    obtain ⟨mem,low,high⟩ := mem_filter.mp ht
    have h := (mem_Icc.mp mem).1
    have := (Nat.le_div_iff_mul_le qp).mpr start
    obtain ⟨i,p,ip,pm,eq,last⟩ := gen_runs g qp (by omega) low high
    refine mem_image.mpr ⟨(i,i+(q+1),p,p+q),mem_filter.mpr ⟨?_,?_⟩,?_⟩
    · exact mem_pairs.mpr ⟨by omega,by omega,by omega,pm,eq⟩
    · exact Nat.add_sub_cancel_left p q
    · change (S (p+q) - S (p+q-1) - q)/(q+1) = t
      rw [last,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by omega)]
  exact (card_le_card sub).trans card_image_le

theorem offset_single (g : Increasing S m n) (qp : 0 < q) (start : q*q ≤ a) (b : ℕ) :
    b/(q+1) ≤ a/q + (ofLength S m q).card + 3*(vacancies S m a b).card + 2 := by
  have u := survivor_count S m a b q qp
  have h := survivors_le (b:=b) g qp start
  unfold vacancies
  omega

#print axioms length_budget
#print axioms offset_single
end Credit357
