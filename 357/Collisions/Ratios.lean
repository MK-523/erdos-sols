import ExtendedRuns
import ExtendedCount
import Offset
import Reserve

/-! Partition collisions by the reduced ratio of block lengths.
For lengths (q+1)(2k+1) and q(2k+1), both q and k can be recovered
from the lengths. This permits summation over all odd multipliers. -/
namespace Credit357
open Finset
set_option maxHeartbeats 2300000
variable {S : ℕ → ℕ} {m n i p v u q k a b : ℕ}

lemma longer_first (g : Increasing S m n) (vp : 0 < v) (len : v < u)
    (im : i+u ≤ m) (pm : p+v ≤ m)
    (eq : S (i+u)-S i = S (p+v)-S p) : i+u < p+v := by
  have endpt := strict g (show i+v < i+u by omega) im
  have start := strict g (show i < i+v by omega) (by omega)
  rcases lt_trichotomy i p with h|h|h
  · by_contra! le
    have := strict g h (by omega)
    have := rise g le im
    omega
  · subst p
    omega
  · have := later_block g h vp (show i+v ≤ m by omega)
    omega

def spread (x : Pair) := (x.2.1 - x.1) - (x.2.2.2 - x.2.2.1)
def ratioIndex (x : Pair) := (x.2.2.2 - x.2.2.1) / spread x
def ratioClass (S : ℕ → ℕ) (m q : ℕ) := (pairs S m).filter (fun x => ratioIndex x = q)
def multiplierClass (S : ℕ → ℕ) (m q k : ℕ) :=
  (ratioClass S m q).filter (fun x => spread x = 2*k+1)

lemma ratio_member (g : Increasing S m n) (qp : 0 < q)
    (im : i+(q+1)*(2*k+1) ≤ m) (pm : p+q*(2*k+1) ≤ m)
    (eq : S (i+(q+1)*(2*k+1))-S i = S (p+q*(2*k+1))-S p) :
    (i,i+(q+1)*(2*k+1),p,p+q*(2*k+1)) ∈ multiplierClass S m q k := by
  have vp : 0 < q*(2*k+1) := Nat.mul_pos qp (by omega)
  have len : q*(2*k+1) < (q+1)*(2*k+1) := by rw [Nat.succ_mul q]; omega
  have e : spread (i,i+(q+1)*(2*k+1),p,p+q*(2*k+1)) = 2*k+1 := by
    simp only [spread, Nat.add_sub_cancel_left,Nat.succ_mul q]
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,?_⟩,e⟩
  · exact mem_pairs.mpr ⟨by omega,by omega,longer_first g vp len im pm eq,pm,eq⟩
  · rw [ratioIndex,e]
    exact (congrArg (fun x => x / (2*k+1)) (Nat.add_sub_cancel_left p (q*(2*k+1)))).trans
      (Nat.mul_div_cancel _ (by omega))

def centerIndex (S : ℕ → ℕ) (q k : ℕ) (x : Pair) :=
  let l := x.2.2.2
  (S l-S (l-1)-q*k-q)/(q+1)

theorem wide_le (g : Increasing S m n) (qp : 0 < q) :
    (wideSet S m a b q k).card ≤ (multiplierClass S m q k).card := by
  classical
  have cover : wideSet S m a b q k ⊆
      (multiplierClass S m q k).image (centerIndex S q k) := by
    intro t h
    obtain ⟨_,wide,low,high⟩ := mem_filter.mp h
    obtain ⟨i,p,im,pm,eq,last⟩ := extended_runs g qp wide low high
    refine mem_image.mpr ⟨_,ratio_member g qp im pm eq,?_⟩
    change (S (p+q*(2*k+1))-S (p+q*(2*k+1)-1)-q*k-q)/(q+1) = t
    rw [last,Nat.add_sub_cancel,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by omega)]
  exact (card_le_card cover).trans card_image_le

theorem multipliers_le (S : ℕ → ℕ) (m q h : ℕ) :
    ∑ k ∈ range h, (multiplierClass S m q k).card ≤ (ratioClass S m q).card := by
  have dis : (range h : Set ℕ).PairwiseDisjoint (multiplierClass S m q) := by
    intro x _ y _ ne
    apply disjoint_left.mpr
    intro z hx hy
    have e : 2*x+1 = 2*y+1 := (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
    omega
  rw [← card_biUnion dis]
  apply card_le_card
  intro t ht
  obtain ⟨k,_,mem⟩ := mem_biUnion.mp ht
  exact (mem_filter.mp mem).1

theorem ratio_budget (S : ℕ → ℕ) (m : ℕ) (U : Finset ℕ) :
    ∑ q ∈ U, (ratioClass S m q).card ≤ (pairs S m).card := by
  have dis : (U : Set ℕ).PairwiseDisjoint (ratioClass S m) := by
    intro x _ y _ ne
    apply disjoint_left.mpr
    intro z hx hy
    exact ne ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  rw [← card_biUnion dis]
  apply card_le_card
  intro x hx
  obtain ⟨q,_,h⟩ := mem_biUnion.mp hx
  exact (mem_filter.mp h).1

#print axioms wide_le
#print axioms multipliers_le
#print axioms ratio_budget
end Credit357
