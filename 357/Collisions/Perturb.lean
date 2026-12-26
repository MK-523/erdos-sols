import CollisionCount
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A choice at the newest mark can spoil at most one of the available
labels for each unordered collision at that mark. -/
namespace Credit357
open Finset
set_option maxHeartbeats 3000000
variable {S R : ℕ → ℕ} {m n b i j p l : ℕ}

structure Near (S R : ℕ → ℕ) (m b : ℕ) : Prop where
  zero : R 0 = 0
  box : ∀ i ≤ m, 2*b*S i ≤ R i ∧ R i < 2*b*S i + b

lemma gap_scale (_hb : 0 < b) {u v : ℕ} (h : u < v) :
    2*b*u + 2*b ≤ 2*b*v := by
  simpa only [Nat.mul_succ] using Nat.mul_le_mul_left (2*b) (show u+1 ≤ v from h)

lemma near_increasing (g : Increasing S m n) (hn : 0 < n) (hb : 0 < b)
    (a : Near S R m b) : Increasing R m (3*b*n) := by
  refine ⟨a.zero,?_,?_,?_⟩
  · intro i im
    have := gap_scale hb (g.pos i im)
    have := a.box i (by omega)
    have := a.box (i+1) im
    omega
  · intro i im
    have h := Nat.mul_le_mul_left (2*b) (g.cap i im)
    rw [Nat.mul_add] at h
    have w := Nat.mul_le_mul_left b hn
    rw [Nat.mul_one] at w
    have := a.box i (by omega)
    have := a.box (i+1) im
    rw [Nat.mul_assoc 3]
    have z : 2*b*n = 2*(b*n) := Nat.mul_assoc _ _ _
    omega
  · intro i j ij jm
    have h := gap_scale hb (g.inc i j ij jm)
    rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib] at h
    have := a.box i (by omega)
    have := a.box (i+1) (by omega)
    have := a.box j (by omega)
    have := a.box (j+1) jm
    have := Nat.mul_le_mul_left (2*b) (g.pos i (by omega)).le
    omega

lemma near_reflect (g : Increasing S m n) (hn : 0 < n) (hb : 0 < b)
    (a : Near S R m b) (ij : i < j) (pl : p < l) (jm : j ≤ m) (lm : l ≤ m)
    (eq : R j - R i = R l - R p) : S j - S i = S l - S p := by
  have u := near_increasing g hn hb a
  have := strict u ij jm
  have := strict u pl lm
  have := a.box i (by omega)
  have := a.box j jm
  have := a.box p (by omega)
  have := a.box l lm
  have := Nat.mul_le_mul_left (2*b) (strict g ij jm).le
  have := Nat.mul_le_mul_left (2*b) (strict g pl lm).le
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt|gt
  · have w := gap_scale hb lt
    rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib] at w
    omega
  · have w := gap_scale hb gt
    rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib] at w
    omega

/-- The unordered equalities first appearing at endpoint k+1. -/
def fresh (S : ℕ → ℕ) (k : ℕ) := pairs S (k+1) \ pairs S k

lemma mem_fresh : (i,j,p,l) ∈ fresh S m ↔
    i < j ∧ p < l ∧ j < l ∧ l = m+1 ∧ S j - S i = S l - S p := by
  rw [fresh,mem_sdiff,mem_pairs,mem_pairs]
  omega

lemma fresh_add (S : ℕ → ℕ) (m : ℕ) :
    (fresh S m).card + (pairs S m).card = (pairs S (m+1)).card := by
  exact card_sdiff_add_card_eq_card (pair_mono (S:=S) (l:=m+1))

def appendLabel (S R : ℕ → ℕ) (m b z i : ℕ) :=
  if i = m+1 then 2*b*S i + z else R i

lemma extend_near (a : Near S R m b) {z : ℕ} (hz : z < b) :
    Near S (appendLabel S R m b z) (m+1) b := by
  refine ⟨by simp [appendLabel,a.zero],?_⟩
  intro i hi
  unfold appendLabel
  split
  · omega
  · exact a.box i (by omega)

lemma extend_pairs (S R : ℕ → ℕ) (m b z : ℕ) :
    pairs (appendLabel S R m b z) m = pairs R m := by
  ext ⟨i,j,p,l⟩
  rw [mem_pairs,mem_pairs]
  by_cases h : i < j ∧ p < l ∧ j < l ∧ l ≤ m
  · simp only [appendLabel,if_neg (show i ≠ m+1 by omega),
      if_neg (show j ≠ m+1 by omega),if_neg (show p ≠ m+1 by omega),
      if_neg (show l ≠ m+1 by omega)]
  · omega

lemma distinct_options (g : Increasing S (m+1) n) (hn : 0 < n) (hb : 0 < b)
    (a : Near S R m b) :
    (range b : Set ℕ).PairwiseDisjoint (fun z => fresh (appendLabel S R m b z) m) := by
  intro x hx y _ ne
  apply disjoint_left.mpr
  rintro ⟨i,j,p,l⟩ h k
  obtain ⟨ij,pl,jl,el,e⟩ := mem_fresh.mp h
  have f := (mem_fresh.mp k).2.2.2.2
  subst l
  have gp := near_increasing g hn hb (extend_near a (mem_range.mp hx))
  have d := strict gp pl le_rfl
  simp only [appendLabel,if_true, if_neg (show i ≠ m+1 by omega),
    if_neg (show j ≠ m+1 by omega),if_neg (show p ≠ m+1 by omega)] at d e f
  omega

theorem next_label (g : Increasing S (m+1) n) (hn : 0 < n) (hb : 0 < b)
    (a : Near S R m b) :
    ∃ z < b, (fresh (appendLabel S R m b z) m).card ≤ (fresh S m).card / b := by
  let F := fun z => fresh (appendLabel S R m b z) m
  have sub : (range b).biUnion F ⊆ fresh S m := by
    rintro ⟨i,j,p,l⟩ h
    obtain ⟨z,hz,t⟩ := mem_biUnion.mp h
    obtain ⟨ij,pl,jl,el,e⟩ := mem_fresh.mp t
    exact mem_fresh.mpr ⟨ij,pl,jl,el,near_reflect g hn hb
      (extend_near a (mem_range.mp hz)) ij pl (by omega) (by omega) e⟩
  have upper := card_le_card sub
  rw [card_biUnion (distinct_options g hn hb a)] at upper
  by_contra! bad
  have lo : ∑ _ ∈ range b, ((fresh S m).card / b + 1) ≤ ∑ z ∈ range b, (F z).card := by
    apply sum_le_sum
    intro z hz
    exact bad z (mem_range.mp hz)
  have nope := lo.trans upper
  rw [sum_const,card_range] at nope
  change b * ((fresh S m).card / b + 1) ≤ (fresh S m).card at nope
  rw [Nat.mul_comm] at nope
  have := (Nat.le_div_iff_mul_le hb).mpr nope
  omega

#print axioms next_label
end Credit357
