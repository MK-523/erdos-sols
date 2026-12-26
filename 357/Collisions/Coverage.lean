import Blocks
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Count explicit suffixes beneath an arbitrary common cap. -/
namespace Credit357
open Finset
set_option maxHeartbeats 1600000
variable {S : ℕ → ℕ} {m n i j k : ℕ}

def gapAt (S : ℕ → ℕ) (i : ℕ) := S (i+1) - S i

lemma gap_le (g : Increasing S m n) (h : i ≤ j) (hj : j < m) :
    gapAt S i ≤ gapAt S j := by
  rcases h.eq_or_lt with h|h
  · rw [h]
  · exact (g.inc i j h hj).le

lemma suffix_cap (g : Increasing S m n) (hj : j < m) {p : ℕ}
    (h : p ≤ k) (endpt : k ≤ j+1) :
    S k ≤ S p + (k-p) * gapAt S j := by
  induction k with
  | zero => simp [show p = 0 by omega]
  | succ k ih =>
    by_cases eq : p = k+1
    · simp [eq]
    have u := ih (by omega) (by omega)
    have v := gap_le g (show k ≤ j by omega) hj
    rw [show k+1-p=k-p+1 by omega,Nat.succ_mul]
    unfold gapAt at v u ⊢
    omega

def allowed (S : ℕ → ℕ) (B i : ℕ) := min (i+1) (B / gapAt S i)

def ends (S : ℕ → ℕ) (B i : ℕ) :=
  (range (allowed S B i)).image (fun t => (i-t,i+1))

def covered (S : ℕ → ℕ) (B m : ℕ) := (range m).biUnion (ends S B)

theorem covered_size (S : ℕ → ℕ) (B m : ℕ) :
    (covered S B m).card = ∑ i ∈ range m, allowed S B i := by
  have dis : (range m : Set ℕ).PairwiseDisjoint (ends S B) := by
    intro x _ y _ ne
    apply disjoint_left.mpr
    intro z hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,e⟩ := mem_image.mp hy
    exact ne (Nat.succ.inj (congrArg Prod.snd e.symm))
  rw [covered,card_biUnion dis]
  apply sum_congr rfl
  intro i _
  have inj : Set.InjOn (fun t : ℕ => (i-t,i+1)) ↑(range (allowed S B i)) := by
    intro x hx y hy eq
    have a := mem_range.mp hx
    have b := mem_range.mp hy
    have c : i-x=i-y := congrArg Prod.fst eq
    unfold allowed at a b
    omega
  rw [ends,card_image_iff.mpr inj,card_range]

theorem covered_ok (g : Increasing S m n) (B : ℕ) :
    ∀ x ∈ covered S B m, x.1 < x.2 ∧ x.2 ≤ m ∧
      1 ≤ S x.2 - S x.1 ∧ S x.2 - S x.1 ≤ B := by
  intro x hx
  obtain ⟨i,hi,w⟩ := mem_biUnion.mp hx
  obtain ⟨t,ht,rfl⟩ := mem_image.mp w
  have im := mem_range.mp hi
  have a := mem_range.mp ht
  unfold allowed at a
  have pos := strict g (show i-t < i+1 by omega) im
  have b := suffix_cap g im (show i-t ≤ i+1 by omega) le_rfl
  have d := (Nat.mul_le_mul_right (gapAt S i)
    (show i+1-(i-t) ≤ B / gapAt S i by omega)).trans (Nat.div_mul_le_self _ _)
  dsimp only
  omega

theorem coverage (g : Increasing S m n) (B : ℕ) :
    2 * (∑ i ∈ range m, allowed S B i) ≤ 2*B + (collisions S m).card := by
  have h := block_budget_pairs S m B (covered S B m) g (covered_ok g B)
  rw [covered_size] at h
  rw [count_eq g,ordered]
  omega

#print axioms coverage
end Credit357
