import SharpLowerTelescoping
import LowerNextGain

/-! # The exact growth exponent of the correction to the large-prime sieve -/
namespace E1189.SharpPool
open Finset
set_option maxHeartbeats 2000000
variable {x d t : ℕ}

theorem tail_explicit (hd : 1 ≤ d) (x : ℕ) :
    lost x ≤ (∑ p ∈ largePrimes x,x/p) + d*(d+1)/2 + x/d + x.sqrt := by
  let A := (primes x).filter (fun p => p < x.sqrt)
  let B := (primes x).filter (fun p => x.sqrt < p)
  have eq : B = largePrimes x := by
    ext p
    simp only [B,primes,largePrimes,mem_filter,Nat.sqrt_lt,and_assoc]
  have sm := below_sqrt (A:=A) (x:=x) hd (fun p hp =>
    ⟨(mem_primes.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩)
  calc
    lost x ≤ ∑ p ∈ primes x, ((if p < x.sqrt then x/ban x p else 0) +
        (if x.sqrt < p then x/p else 0) + (if p = x.sqrt then x.sqrt else 0)) := by
      apply sum_le_sum
      intro p hp
      have pr := (mem_primes.mp hp).1
      rcases lt_trichotomy p x.sqrt with lt|e|gt
      · rw [if_pos lt]; omega
      · rw [if_pos e]
        have := small_ban (x:=x) pr
        omega
      · rw [if_pos gt]
        have : x / ban x p ≤ x / p := Nat.div_le_div_left (ban_large x pr) pr.pos
        exact le_trans this (by omega)
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,
        sum_ite_eq' (primes x) x.sqrt (fun _ => x.sqrt)]
      rw [←eq]
      change (∑ p ∈ A,x/ban x p) + (∑ p ∈ B,x/p) + _ ≤ _
      split <;> omega

private theorem cube_step (h : 64 ≤ d) : 8*(d+1)^3 ≤ 9*d^3 := by
  have m := Nat.pow_le_pow_left (by omega : 64*(d+1) ≤ 65*d) 3
  rw [mul_pow,mul_pow] at m
  norm_num at m
  omega

private theorem small_square (h : 64 ≤ d) (hx : 8*x ≤ 9*d^3) :
    4*x.sqrt ≤ d^2 := by
  have a : 18*d^3 ≤ d^4 := (Nat.mul_le_mul_right (d^3) (show 18 ≤ d by omega)).trans
    (pow_succ' d 3).symm.le
  have b : (4*x.sqrt)^2 ≤ (d^2)^2 := by
    rw [mul_pow,←pow_mul]
    have := Nat.sqrt_le x
    rw [←pow_two] at this
    norm_num
    omega
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp b

theorem tail_cube (hx : 64^3 ≤ x) :
    (lost x - ∑ p ∈ largePrimes x,x/p)^3 ≤ 8*x^2 := by
  let P := fun i : ℕ => i^3 ≤ x
  let d := Nat.findGreatest P x
  have low : 64 ≤ d := Nat.le_findGreatest (P:=P) (by omega : 64 ≤ x) hx
  have le : d^3 ≤ x := Nat.findGreatest_spec (P:=P) (by omega : 64 ≤ x) hx
  have lt : x < (d+1)^3 := by
    apply Nat.lt_of_not_ge
    intro contra
    have lim := (Nat.le_self_pow (show 3 ≠ 0 by decide) _).trans contra
    exact Nat.findGreatest_is_greatest (P:=P) (Nat.lt_succ_self d) lim contra
  have high := (Nat.mul_le_mul_left 8 lt.le).trans (cube_step low)
  have squ := small_square low high
  have div : 8*(x/d) ≤ 9*d^2 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < d by omega)
    rw [Nat.mul_assoc,Nat.mul_assoc,←pow_succ]
    exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)).trans high
  have first : 8*(d*(d+1)/2) ≤ 5*d^2 := by
    rw [Nat.mul_add,Nat.mul_one,←pow_two]
    have h : 4*d ≤ d^2 :=
      (Nat.mul_le_mul_right d (by omega)).trans (pow_two d).symm.le
    omega
  have total := tail_explicit (d:=d) (by omega) x
  apply (Nat.pow_le_pow_left (show lost x - (∑ p ∈ largePrimes x,x/p) ≤ 2*d^2 by omega) 3).trans
  rw [mul_pow,Nat.pow_right_comm d]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)

theorem correction_exponent (ht : 2 ≤ t) (hx : max (64^3) (threshold t) ≤ x) :
    x^(4*t-4) ≤ (lost x - ∑ p ∈ largePrimes x,x/p)^(6*t) ∧
      (lost x - ∑ p ∈ largePrimes x,x/p)^3 ≤ 8*x^2 :=
  ⟨correction ht (by omega),tail_cube (by omega)⟩

#print axioms tail_explicit
#print axioms tail_cube
#print axioms correction_exponent
end E1189.SharpPool
