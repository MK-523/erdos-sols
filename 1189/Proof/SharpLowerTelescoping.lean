import SharpLowerPower

/-! # A telescoping estimate for the forbidden-power correction

For each prime below the square root use the smaller of p and
floor(x/(p*p)). The latter is bounded by a first difference of floor(x/p).
Everything here is integral.
-/
namespace E1189.SharpPool
open Finset
set_option maxHeartbeats 1600000
variable {p x d : ℕ}

theorem step_floor (hp : 2 ≤ p) (x : ℕ) :
    x/(p*p) + x/p ≤ x/(p-1) := by
  have pos : 0 < p-1 := by omega
  apply (Nat.le_div_iff_mul_le pos).mpr
  have h : (x/(p*p))*p ≤ x/p := by
    rw [←Nat.div_div_eq_div_mul]
    exact Nat.div_mul_le_self _ _
  have hi := (Nat.mul_le_mul_left (x/(p*p)) (Nat.sub_le p 1)).trans h
  have hy := Nat.le_mul_of_pos_right (x/p) (by omega : 0 < p)
  rw [add_mul,Nat.mul_sub (x/p),mul_one]
  have h₂ := Nat.div_mul_le_self x p
  omega

theorem series_floor (hd : 1 ≤ d) (x n : ℕ) :
    (∑ i ∈ range n, x/((d+1+i)*(d+1+i))) + x/(d+n) ≤ x/d := by
  induction n with
  | zero => simp
  | succ n ih =>
    have s := step_floor (show 2 ≤ d+1+n by omega) x
    rw [show d+1+n-1=d+n by omega,show d+1+n=d+(n+1) by omega] at s
    rw [sum_range_succ,show d+1+n=d+(n+1) by omega]
    omega

theorem tail_floor (hd : 1 ≤ d) (x : ℕ) :
    (∑ i ∈ Ico (d+1) (x+1),x/(i*i)) ≤ x/d := by
  rw [sum_Ico_eq_sum_range]
  exact (Nat.le_add_right _ _).trans (series_floor hd x _)

theorem small_ban (hp : p.Prime) : x / ban x p ≤ p := by
  have lim := ban_gt x hp
  rw [mul_comm] at lim
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (hp.pos.trans_le (ban_large x hp))).mpr lim)

theorem power_ban (hp : p.Prime) (lt : p < x.sqrt) :
    x / ban x p ≤ x/(p*p) := by
  have bound : p*(p+1) ≤ x :=
    (Nat.mul_le_mul lt.le lt).trans (Nat.sqrt_le x)
  have aux : p ≤ x/(p+1) := (Nat.le_div_iff_mul_le (by omega)).mpr bound
  have logpos := Nat.log_pos hp.one_lt aux
  apply Nat.div_le_div_left _ (Nat.mul_pos hp.pos hp.pos)
  rw [←pow_two]
  exact Nat.pow_le_pow_right hp.pos (by omega)

theorem below_sqrt {A : Finset ℕ} (hd : 1 ≤ d)
    (hA : ∀ p ∈ A,p.Prime ∧ p < x.sqrt) :
    (∑ p ∈ A,x/ban x p) ≤ d*(d+1)/2 + x/d := by
  rw [←sum_filter_add_sum_filter_not A (fun p => p ≤ d)]
  apply Nat.add_le_add
  · have sub : (A.filter (· ≤ d)) ⊆ range (d+1) :=
      fun _ hp => mem_range.mpr (Nat.lt_succ_iff.mpr (mem_filter.mp hp).2)
    have id : (∑ p ∈ range (d+1), p) = d*(d+1)/2 := by
      rw [Finset.sum_range_id,Nat.add_sub_cancel,mul_comm]
    rw [←id]
    apply le_trans _ (sum_le_sum_of_subset sub)
    exact sum_le_sum (fun _ h => small_ban (hA _ (mem_filter.mp h).1).1)
  · have sub : (A.filter (fun p => ¬ p ≤ d)) ⊆ Ico (d+1) (x+1) := by
      intro p hp
      obtain ⟨m,lo⟩ := mem_filter.mp hp
      have h := (hA p m).2.trans_le (Nat.sqrt_le_self _)
      exact mem_Ico.mpr (by omega)
    apply le_trans _ (tail_floor hd x)
    apply le_trans _ (sum_le_sum_of_subset sub)
    exact sum_le_sum (fun _ h => (power_ban (hA _ (mem_filter.mp h).1).1
      (hA _ (mem_filter.mp h).1).2))

end E1189.SharpPool
