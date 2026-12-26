import Runs
import Bands

/-! Complete integer intervals of arbitrary lengths give ordered blocks.
The two windows for lengths q+1 and q have the same sum. -/

namespace Credit357
open Finset

variable {S : ℕ → ℕ} {m n q t : ℕ}

/-- Strict comparison of two terms determines the order of their indices. -/
lemma gen_run_order (g : Increasing S m n) {i j : ℕ} (hi : i < m)
    (lt : S (i+1) - S i < S (j+1) - S j) : i < j := by
  rcases lt_trichotomy i j with h|h|h
  · exact h
  · subst j
    omega
  · have := g.inc _ _ h hi
    omega

/-- An interval of k consecutive integers found among the terms occurs
at k consecutive indices. -/
lemma gen_consecutive (g : Increasing S m n) {a k : ℕ} (kp : 0 < k)
    (full : ∀ x ∈ Icc a (a+k-1), x ∈ values S m) :
    ∃ i, ∀ d < k, i+d < m ∧ S (i+d+1) - S (i+d) = a+d := by
  obtain ⟨i,hi,start⟩ := mem_image.mp (full a (mem_Icc.mpr (by omega)))
  refine ⟨i,?_⟩
  intro d hd
  induction d with
  | zero => exact ⟨mem_range.mp hi,start⟩
  | succ d ih =>
    obtain ⟨im,cur⟩ := ih (by omega)
    obtain ⟨j,hj,nxt⟩ := mem_image.mp (full (a+d+1) (mem_Icc.mpr (by omega)))
    have jm := mem_range.mp hj
    have ij : i+d < j := gen_run_order g im (by omega)
    have e : i+(d+1) = j := by
      by_contra ne
      have := g.inc (i+d) (i+d+1) (by omega) (by omega)
      have := g.inc (i+d+1) j (by omega) jm
      omega
    rw [e]
    exact ⟨jm,nxt⟩

/-- The sum of the offsets 0 through k-1. -/
def runOffsets : ℕ → ℕ
  | 0 => 0
  | k+1 => runOffsets k + k

/-- Summing a consecutive run requires only a start value and the offsets. -/
lemma gen_block_sum (g : Increasing S m n) {a i k : ℕ}
    (run : ∀ d < k, i+d < m ∧ S (i+d+1) - S (i+d) = a+d) :
    S (i+k) - S i = k*a + runOffsets k := by
  induction k with
  | zero => simp [runOffsets]
  | succ k ih =>
    have prev := ih (fun d hd => run d (by omega))
    obtain ⟨im,last⟩ := run k (by omega)
    have left := rise g (i:=i) (j:=i+k) (by omega) (by omega)
    have right := g.pos _ im
    rw [show i+k.succ = i+k+1 by omega, Nat.succ_mul, runOffsets]
    omega

/-- The complete runs from qt to qt+q and from (q+1)t+1 to (q+1)t+q
produce equal sums in disjoint blocks, with adjacency allowed. -/
theorem gen_runs (g : Increasing S m n) (qp : 0 < q) (large : q+1 ≤ t)
    (low : ∀ x ∈ Icc (q*t) (q*t+q), x ∈ values S m)
    (high : ∀ x ∈ Icc ((q+1)*t+1) ((q+1)*t+q), x ∈ values S m) :
    ∃ i p, i+(q+1) ≤ p ∧ p+q ≤ m ∧ S (i+(q+1))-S i = S (p+q)-S p ∧
      S (p+q)-S (p+q-1) = (q+1)*t+q := by
  obtain ⟨i,lo⟩ := gen_consecutive g (a:=q*t) (k:=q+1) (by omega)
    (by rw [show q*t+(q+1)-1 = q*t+q by omega]; exact low)
  obtain ⟨p,up⟩ := gen_consecutive g (a:=(q+1)*t+1) (k:=q) qp
    (by rw [show (q+1)*t+1+q-1 = (q+1)*t+q by omega]; exact high)
  obtain ⟨im,lastLow⟩ := lo q (by omega)
  have firstHigh : S (p+1)-S p = (q+1)*t+1 := (up 0 qp).2
  have ip : i+q < p := gen_run_order g im (by
    rw [lastLow,firstHigh,Nat.succ_mul]
    omega)
  obtain ⟨pm,lastHigh⟩ := up (q-1) (by omega)
  refine ⟨i,p,by omega,by omega,?_,?_⟩
  · rw [gen_block_sum g lo, gen_block_sum g up, runOffsets,
      Nat.mul_add q ((q+1)*t) 1, Nat.mul_one, ← Nat.mul_assoc,
      Nat.mul_comm (q+1) q, Nat.mul_assoc]
    omega
  · rw [show p+(q-1)+1 = p+q by omega, show p+(q-1) = p+q-1 by omega] at lastHigh
    omega

#print axioms gen_consecutive
#print axioms gen_block_sum
#print axioms gen_runs

end Credit357

