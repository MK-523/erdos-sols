import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Value25
namespace E1189.FactorialSieve
open Finset
set_option maxHeartbeats 2000000

/-- Legendre's sum, derived from the count of powers dividing an integer. -/
theorem factorialSum {p : ℕ} (hp : p.Prime) {n b : ℕ} (hb : n < p^b) :
    n.factorial.factorization p = ∑ i ∈ Ico 1 b, n / p^i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _),
      Finsupp.add_apply, ih (by omega),
      Nat.factorization_eq_card_pow_dvd_of_lt hp (Nat.succ_pos _) hb]
    simp [Nat.succ_div, sum_add_distrib, sum_boole, Nat.add_comm]

theorem ratioFloor (n L d : ℕ) (hd : 0 < d) :
    L * (n/d) ≤ n * (L/d+1) := by
  apply Nat.le_of_mul_le_mul_right _ hd
  calc
    L * (n/d) * d = L * (n/d*d) := Nat.mul_assoc _ _ _
    _ ≤ L * n := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ ≤ d * (L/d+1) * n := Nat.mul_le_mul_right _ (Nat.lt_mul_div_succ L hd).le
    _ = n * (L/d+1) * d := by ring

theorem valBound {n L p : ℕ} (hp : p.Prime) (hL : L ≤ n) :
    L * n.factorial.factorization p ≤
      n * L.factorial.factorization p + Nat.log p n * n := by
  have upper := Nat.lt_pow_succ_log_self hp.one_lt n
  rw [factorialSum hp upper, factorialSum hp (hL.trans_lt upper)]
  have h := sum_le_sum (s:=Ico 1 (Nat.log p n + 1))
    (fun i _ => ratioFloor n L (p^i) (Nat.pow_pos hp.pos))
  simpa only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Nat.card_Ico, Nat.add_sub_cancel, smul_eq_mul, Nat.mul_one, Nat.mul_add, Nat.mul_comm n (Nat.log p n)] using h

theorem valPowBound {n L p : ℕ} (hp : p.Prime) (hn : 0 < n) (hL : L ≤ n) :
    (p ^ n.factorial.factorization p) ^ L ≤
      (p ^ L.factorial.factorization p) ^ n * n ^ n := by
  calc
    _ = p ^ (L * n.factorial.factorization p) := by rw [Nat.mul_comm, Nat.pow_mul]
    _ ≤ p ^ (n * L.factorial.factorization p + Nat.log p n * n) :=
      Nat.pow_le_pow_right hp.pos (valBound hp hL)
    _ = (p ^ L.factorial.factorization p) ^ n * (p ^ Nat.log p n) ^ n := by
      rw [Nat.pow_add, Nat.mul_comm n, Nat.pow_mul, Nat.pow_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_log_le_self p hn.ne') n)

theorem primeFactor_le {p n : ℕ} (hp : p.Prime) (hd : p ∣ n.factorial) : p ≤ n := by
  induction n with
  | zero => exact (hp.not_dvd_one hd).elim
  | succ n ih =>
    rw [Nat.factorial_succ] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · exact Nat.le_of_dvd (Nat.succ_pos _) h
    · exact (ih h).trans (Nat.le_succ n)

theorem valLarge {n p : ℕ} (hp : p.Prime) (h : n < p*p) :
    n.factorial.factorization p = n / p := by
  have h2 : n < p^2 := by rwa [pow_two]
  rw [factorialSum hp h2]
  simp [show Ico 1 2 = ({1} : Finset ℕ) by decide]

theorem smallProd {n L : ℕ} (hn : 0 < n) (ht : n.sqrt ≤ L) (hL : L ≤ n) :
    (∏ p ∈ n.factorial.primeFactors with p ≤ n.sqrt, p ^ n.factorial.factorization p)^L ≤
      L.factorial^n * (n^n)^n.sqrt := by
  let A := n.factorial.primeFactors.filter (· ≤ n.sqrt)
  have sub : A ⊆ L.factorial.primeFactors := by
    intro p hp
    obtain ⟨mem,hp⟩ := mem_filter.mp hp
    have prime := Nat.prime_of_mem_primeFactors mem
    exact Nat.mem_primeFactors.mpr ⟨prime,Nat.dvd_factorial prime.pos (hp.trans ht),Nat.factorial_ne_zero _⟩
  have cnt : A.card ≤ n.sqrt := by
    have bound : A ⊆ Ico 1 (n.sqrt + 1) := by
      intro p hp
      obtain ⟨mem,hp⟩ := mem_filter.mp hp
      exact mem_Ico.mpr ⟨(Nat.prime_of_mem_primeFactors mem).pos,Nat.lt_succ_of_le hp⟩
    simpa using card_le_card bound
  have lim : (∏ p ∈ A, p ^ L.factorial.factorization p) ≤ L.factorial := by
    have id : (∏ p ∈ L.factorial.primeFactors, p ^ L.factorial.factorization p) = L.factorial :=
      Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero L)
    apply le_trans _ id.le
    exact prod_le_prod_of_subset_of_one_le' sub
      (fun p hp _ => Nat.pow_pos (Nat.prime_of_mem_primeFactors hp).pos)
  rw [← prod_pow]
  calc
    _ ≤ ∏ p ∈ A, (p ^ L.factorial.factorization p) ^ n * n ^ n := by
      apply prod_le_prod'
      intro p hp
      exact valPowBound (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1) hn hL
    _ ≤ _ := by
      rw [prod_mul_distrib,prod_pow,prod_const]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left lim _) (Nat.pow_le_pow_right (Nat.pow_pos hn) cnt)

theorem largeProd {n : ℕ} :
    (∏ p ∈ n.factorial.primeFactors with ¬ p ≤ n.sqrt, p ^ n.factorial.factorization p) ≤
      n^(∑ p ∈ largePrimes n,n/p) := by
  let D := n.factorial.primeFactors.filter (fun p => ¬ p ≤ n.sqrt)
  have sub : D ⊆ largePrimes n := by
    intro p hp
    obtain ⟨mem,hp⟩ := mem_filter.mp hp
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp mem
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (primeFactor_le pr dv)),pr,
      Nat.gt_of_not_le (fun h => hp (Nat.le_sqrt.mpr h))⟩
  calc
    _ ≤ ∏ p ∈ largePrimes n, p ^ n.factorial.factorization p :=
      prod_le_prod_of_subset_of_one_le' sub (fun p hp _ => Nat.pow_pos (mem_filter.mp hp).2.1.pos)
    _ ≤ ∏ p ∈ largePrimes n, n ^ (n/p) := by
      apply prod_le_prod'
      intro p hp
      obtain ⟨bound,pr,hi⟩ := mem_filter.mp hp
      rw [valLarge pr hi]
      exact Nat.pow_le_pow_left (Nat.le_of_lt_succ (mem_range.mp bound)) _
    _ = _ := prod_pow_eq_pow_sum _ _ _

theorem factorialBound {n L : ℕ} (hn : 0 < n) (ht : n.sqrt ≤ L) (hL : L ≤ n) :
    n.factorial^L ≤ (L^L)^n * (n^n)^n.sqrt * (n^(∑ p ∈ largePrimes n,n/p))^L := by
  have split : (∏ p ∈ n.factorial.primeFactors, p ^ n.factorial.factorization p) = n.factorial :=
    Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero n)
  rw [← prod_filter_mul_prod_filter_not _ (fun p => p ≤ n.sqrt)] at split
  calc
    _ = _ := congrArg (fun y => y^L) split.symm
    _ ≤ _ := by
      rw [Nat.mul_pow]
      exact Nat.mul_le_mul ((smallProd hn ht hL).trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.factorial_le_pow L) _)))
        (Nat.pow_le_pow_left largeProd _)
end E1189.FactorialSieve
