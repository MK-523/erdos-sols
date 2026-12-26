import HighInterval

/-! Complete arithmetic progressions in the actual term list.
A clean cell contains exactly its leftmost integer. -/

namespace Credit357
open Finset

def cleanCell (S : ℕ → ℕ) (m d r x : ℕ) : Prop :=
  d*x+r ∈ values S m ∧ ∀ z ∈ Icc (d*x+r+1) (d*x+r+d-1), z ∉ values S m

variable {S : ℕ → ℕ} {m n d r x h : ℕ}

/-- Consecutive clean cells place their left endpoints at consecutive indices. -/
lemma cell_consecutive (g : Increasing S m n) (dp : 0 < d) {a k : ℕ}
    (kp : 0 < k) (full : ∀ b < k, cleanCell S m d r (a+b)) :
    ∃ i, ∀ b < k, i+b < m ∧ S (i+b+1) - S (i+b) = d*(a+b)+r := by
  obtain ⟨i,hi,start⟩ := mem_image.mp (full 0 kp).1
  refine ⟨i,?_⟩
  intro b hb
  induction b with
  | zero => exact ⟨mem_range.mp hi,start⟩
  | succ b ih =>
    obtain ⟨im,cur⟩ := ih (by omega)
    obtain ⟨j,hj,nxt⟩ := mem_image.mp (full (b+1) hb).1
    have jm := mem_range.mp hj
    have step : d*(a+(b+1))+r = d*(a+b)+r+d := by
      rw [← Nat.add_assoc, Nat.mul_succ]
      omega
    have ij : i+b < j := gen_run_order g im (by rw [cur,nxt,step]; omega)
    have e : i+(b+1) = j := by
      by_contra ne
      have lo := g.inc (i+b) (i+b+1) (by omega) (by omega)
      have up := g.inc (i+b+1) j (by omega) jm
      rw [cur] at lo
      rw [nxt,step] at up
      apply (full b (by omega)).2 (S (i+b+1+1)-S (i+b+1)) (mem_Icc.mpr (by omega))
      exact mem_image.mpr ⟨i+b+1,mem_range.mpr (by omega),rfl⟩
    rw [e]
    exact ⟨jm,nxt⟩

/-- The sum of k consecutive terms in an arithmetic progression. -/
lemma cell_block_sum (g : Increasing S m n) {a i k : ℕ}
    (run : ∀ b < k, i+b < m ∧ S (i+b+1) - S (i+b) = d*(a+b)+r) :
    S (i+k) - S i = k*(d*a+r) + d*runOffsets k := by
  induction k with
  | zero => simp [runOffsets]
  | succ k ih =>
    have prev := ih (fun b hb => run b (by omega))
    obtain ⟨im,last⟩ := run k (by omega)
    rw [Nat.mul_add] at last
    have left := rise g (i:=i) (j:=i+k) (by omega) (by omega)
    have right := g.pos _ im
    rw [show i+k.succ = i+k+1 by omega, Nat.succ_mul k, runOffsets,
      Nat.mul_add d (runOffsets k) k]
    omega

/-- An odd run of clean cells represents its length times the middle value. -/
theorem centered_cell (g : Increasing S m n) (dp : 0 < d) (room : h ≤ x)
    (full : ∀ y ∈ Icc (x-h) (x+h), cleanCell S m d r y) :
    ∃ i, i+(2*h+1) ≤ m ∧ S (i+(2*h+1))-S i = (2*h+1)*(d*x+r) ∧
      S (i+h+1)-S (i+h) = d*x+r := by
  obtain ⟨i,run⟩ := cell_consecutive g dp (r:=r) (a:=x-h) (k:=2*h+1)
    (by omega) (fun b hb => full _ (mem_Icc.mpr (by omega)))
  have last := (run (2*h) (by omega)).1
  have middle := (run h (by omega)).2
  rw [Nat.sub_add_cancel room] at middle
  have off : runOffsets (2*h+1) = (2*h+1)*h := by
    have e := twice_run_offsets (2*h+1)
    rw [Nat.mul_add (2*h+1) (2*h) 1, Nat.mul_one, Nat.mul_left_comm (2*h+1) 2 h] at e
    omega
  refine ⟨i,by omega,?_,middle⟩
  have center : d*(x-h)+r+d*h = d*x+r := by
    rw [Nat.add_right_comm, ← Nat.mul_add, Nat.sub_add_cancel room]
  rw [cell_block_sum g run, off, Nat.mul_left_comm d (2*h+1) h, ← Nat.mul_add, center]

#print axioms cell_consecutive
#print axioms cell_block_sum
#print axioms centered_cell

end Credit357

