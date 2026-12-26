import GeneralRuns

/-! Odd multiples of the two window lengths preserve the common sum
after recentering each interval on the original midpoint. -/

namespace Credit357
open Finset

variable {S : ℕ → ℕ} {m n q t k : ℕ}

lemma twice_run_offsets (k : ℕ) : 2*runOffsets k + k = k*k := by
  induction k with
  | zero => simp [runOffsets]
  | succ k ih =>
    rw [runOffsets, Nat.mul_add, Nat.succ_mul k k.succ, Nat.mul_succ k k]
    omega

/-- Twice the sum of a complete integer interval is the number of
terms times the sum of the two endpoint values. -/
lemma interval_double_sum (g : Increasing S m n) {a b z : ℕ}
    (zp : 0 < z) (ends : a+z = b+1) (full : ∀ x ∈ Icc a b, x ∈ values S m) :
    ∃ i, i+z ≤ m ∧ 2*(S (i+z)-S i) = z*(a+b) ∧ S (i+z)-S (i+z-1) = b := by
  obtain ⟨i,run⟩ := gen_consecutive g (a:=a) zp
    (by rw [show a+z-1 = b by omega]; exact full)
  obtain ⟨im,last⟩ := run (z-1) (by omega)
  refine ⟨i,by omega,?_,?_⟩
  · have dist := congrArg (fun u => z*u) ends
    change z*(a+z) = z*(b+1) at dist
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at dist
    have off := twice_run_offsets z
    rw [gen_block_sum g run, Nat.mul_add, Nat.mul_add z a b]
    omega
  · rw [show i+(z-1)+1 = i+z by omega, show i+(z-1) = i+z-1 by omega] at last
    omega

/-- A common odd factor in the two lengths yields a collision for each
pair of complete centered runs. The blocks may overlap. -/
theorem extended_runs (g : Increasing S m n) (qp : 0 < q) (wide : 2*k ≤ t)
    (low : ∀ x ∈ Icc (q*t-(q+1)*k) (q*t+q+(q+1)*k), x ∈ values S m)
    (high : ∀ x ∈ Icc ((q+1)*t+1-q*k) ((q+1)*t+q+q*k), x ∈ values S m) :
    ∃ i p, i+(q+1)*(2*k+1) ≤ m ∧ p+q*(2*k+1) ≤ m ∧
      S (i+(q+1)*(2*k+1))-S i = S (p+q*(2*k+1))-S p ∧
      S (p+q*(2*k+1))-S (p+q*(2*k+1)-1) = (q+1)*t+q+q*k := by
  have lo : (q+1)*k ≤ q*t := calc
    (q+1)*k ≤ (q*2)*k := Nat.mul_le_mul_right k (by omega)
    _ = q*(2*k) := Nat.mul_assoc _ _ _
    _ ≤ q*t := Nat.mul_le_mul_left q wide
  have hi : q*k ≤ (q+1)*t := Nat.mul_le_mul (by omega) (by omega)
  have length (u : ℕ) : u*(2*k+1) = 2*(u*k)+u := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm u 2 k]
  have loLen : q*t-(q+1)*k+(q+1)*(2*k+1) = q*t+q+(q+1)*k+1 := by
    rw [length]
    omega
  have hiLen : (q+1)*t+1-q*k+q*(2*k+1) = (q+1)*t+q+q*k+1 := by
    rw [length]
    omega
  obtain ⟨i,im,first,_⟩ := interval_double_sum g
    (Nat.mul_pos (Nat.succ_pos q) (Nat.succ_pos (2*k))) loLen low
  obtain ⟨p,pm,second,last⟩ := interval_double_sum g
    (Nat.mul_pos qp (Nat.succ_pos (2*k))) hiLen high
  have loEnds : q*t-(q+1)*k+(q*t+q+(q+1)*k) = q*(2*t+1) := by
    rw [Nat.mul_add q (2*t) 1, Nat.mul_one, Nat.mul_left_comm q 2 t]
    omega
  have hiEnds : (q+1)*t+1-q*k+((q+1)*t+q+q*k) = (q+1)*(2*t+1) := by
    rw [Nat.mul_add (q+1) (2*t) 1, Nat.mul_one, Nat.mul_left_comm (q+1) 2 t]
    omega
  rw [loEnds, Nat.mul_assoc, Nat.mul_left_comm (2*k+1) q (2*t+1),
    Nat.mul_left_comm (q+1) q] at first
  rw [hiEnds, Nat.mul_assoc, Nat.mul_left_comm (2*k+1) (q+1) (2*t+1)] at second
  exact ⟨i,p,im,pm,Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (first.trans second.symm),last⟩

#print axioms twice_run_offsets
#print axioms interval_double_sum
#print axioms extended_runs

end Credit357

