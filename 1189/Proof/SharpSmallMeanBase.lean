import SharpLowerPower

/-! # An integral bound on the product of the small-prime parts

For every prime p≤y compare p-adic valuations of x! and y!.
A constant 3 suffices uniformly, even for y=3 and p=2.
-/
namespace E1189.SmallMean
open Finset SharpPool FactorialSieve
set_option maxHeartbeats 2400000
variable {x y n p : ℕ}

def part (y n : ℕ) := ∏ p ∈ primes y, p ^ n.factorization p

theorem part_pos (y n : ℕ) : 0 < part y n :=
  Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr (fun _ hp =>
    (Nat.pow_pos (mem_primes.mp hp).1.pos).ne'))

private theorem telescope (x : ℕ) (hp : 2 ≤ p) (t : ℕ) :
    (p-1) * (∑ i ∈ Ico 1 (t+1),x/p^i) + x/p^t ≤ x := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h : p * (x/p^(t+1)) ≤ x/p^t := by
      rw [pow_succ,←Nat.div_div_eq_div_mul]
      exact Nat.mul_div_le _ _
    have he : (p-1)*(x/p^(t+1)) + x/p^(t+1) = p*(x/p^(t+1)) := by
      rw [←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
    rw [sum_Ico_succ_top (by omega : 1 ≤ t+1),Nat.mul_add,Nat.add_assoc,he]
    exact le_trans (Nat.add_le_add_left h _) ih

theorem factorial_val (hp : p.Prime) (x : ℕ) :
    (p-1) * x.factorial.factorization p ≤ x := by
  rw [factorialSum hp (Nat.lt_pow_succ_log_self hp.one_lt x)]
  exact (Nat.le_add_right _ _).trans (telescope x hp.two_le (Nat.log p x))

theorem factorial_floor (hp : p.Prime) (y : ℕ) :
    y / p ≤ y.factorial.factorization p := by
  have lt := Nat.lt_pow_succ_log_self hp.one_lt y
  have bound := lt.trans_le (Nat.pow_le_pow_right hp.pos (Nat.le_succ _))
  rw [factorialSum hp bound]
  exact (show y / p ≤ y / p^1 by simp).trans
    (single_le_sum (f:=fun i => y / p^i) (fun _ _ => Nat.zero_le _)
      (show 1 ∈ Ico 1 (Nat.log p y+1+1) by simp))

theorem compare (hp : p.Prime) (hy : p ≤ y) (x : ℕ) :
    y * x.factorial.factorization p ≤ 3*x * y.factorial.factorization p := by
  have lim : y ≤ 3*(p-1)*(y/p) := by
    have big : 1 ≤ y / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa)
    have two := hp.two_le
    have a := Nat.le_mul_of_pos_right (p-1) big
    have b := Nat.mul_le_mul_right (y/p) (by omega : p ≤ 2*(p-1))
    have lt := Nat.lt_mul_div_succ y hp.pos
    rw [Nat.mul_succ] at lt
    rw [Nat.mul_assoc]
    rw [Nat.mul_assoc] at b
    omega
  calc
    _ ≤ 3*(p-1)*(y/p) * x.factorial.factorization p := Nat.mul_le_mul_right _ lim
    _ = 3*((p-1)*x.factorial.factorization p)*(y/p) := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (factorial_val hp x)) (factorial_floor hp y)

theorem factorial_total (x p : ℕ) :
    (∑ n ∈ Icc 1 x, n.factorization p) = x.factorial.factorization p := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ x+1),ih,Nat.factorial_succ,
      Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _),Finsupp.add_apply,Nat.add_comm]

theorem product_le (x : ℕ) (hy : 1 ≤ y) :
    (∏ n ∈ Icc 1 x, part y n) ≤ y^(3*x) := by
  have core : (∏ n ∈ Icc 1 x,part y n) =
      ∏ p ∈ primes y,p ^ x.factorial.factorization p := by
    unfold part
    rw [prod_comm]
    apply prod_congr rfl
    intro p _
    rw [prod_pow_eq_pow_sum,factorial_total]
  have sub : primes y ⊆ y.factorial.primeFactors := by
    intro p hp
    obtain ⟨hpr,le⟩ := mem_primes.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hpr,Nat.dvd_factorial hpr.pos le,Nat.factorial_ne_zero _⟩
  apply (Nat.pow_le_pow_iff_left (by omega : y ≠ 0)).mp
  rw [core,Nat.pow_right_comm y]
  have bound : (∏ p ∈ primes y,p ^ y.factorial.factorization p) ≤ y^y := by
    apply le_trans _ (Nat.factorial_le_pow y)
    have id : (∏ p ∈ y.factorial.primeFactors,p ^ y.factorial.factorization p) =
        y.factorial := Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero _)
    exact (prod_le_prod_of_subset_of_one_le' sub (fun p hp _ =>
      Nat.pow_pos (Nat.prime_of_mem_primeFactors hp).pos)).trans id.le
  apply le_trans _ (Nat.pow_le_pow_left bound (3*x))
  rw [←prod_pow,←prod_pow]
  apply prod_le_prod'
  intro p hp
  obtain ⟨pr,lim⟩ := mem_primes.mp hp
  rw [←pow_mul,←pow_mul,Nat.mul_comm _ y,Nat.mul_comm _ (3*x)]
  exact Nat.pow_le_pow_right pr.pos (compare pr lim x)

#print axioms product_le
end E1189.SmallMean
