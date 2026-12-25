import Linear
import Mathlib.Tactic.Linarith

/-!
# Recovering unweighted counts from weighted prime prefixes

Each bucket records multiples of primes above the square root whose
base-b digit length belongs to the indicated interval. The bounds use
only integer and rational arithmetic.
-/

namespace E1189.FactorialSieve
open Finset
set_option maxHeartbeats 2000000

def band (b r p : ℕ) := (Nat.log b (p-1)+1)-r
def bucket (n b r j : ℕ) : ℕ :=
  ∑ p ∈ largePrimes n, if band b r p = j then n/p else 0

theorem bucket_total (n b r : ℕ) :
    (∑ j ∈ Icc 1 r, bucket n b r j) ≤ ∑ p ∈ largePrimes n, n/p := by
  simp only [bucket]
  rw [sum_comm]
  refine sum_le_sum fun p _ => ?_
  rw [sum_ite_eq (Icc 1 r) (band b r p) (fun _ => n/p)]
  split
  · exact le_rfl
  · exact Nat.zero_le _

def primesAt (n y : ℕ) :=
  n.factorial.primeFactors.filter (fun p => n.sqrt < p ∧ p ≤ y)

theorem band_info {b r i n p : ℕ} (hb : 2 ≤ b) (hN : b^(2*r) ≤ n)
    (hp : p ∈ primesAt n (b^(r+i))) :
    p ∈ largePrimes n ∧ band b r p ∈ Icc 1 i ∧ r+band b r p = Nat.log b (p-1)+1 := by
  obtain ⟨hmem,hp1,hp2⟩ := mem_filter.mp hp
  have prime := Nat.prime_of_mem_primeFactors hmem
  have pos := prime.one_lt
  have hhi := Nat.log_lt_of_lt_pow (by omega : p-1 ≠ 0) (by omega : p-1 < b^(r+i))
  have hs : b^r ≤ n.sqrt :=
    Nat.le_sqrt.mpr (by rw [← pow_two, ← pow_mul, Nat.mul_comm r]; exact hN)
  have hlo : r < Nat.log b (p-1)+1 := by
    by_contra! bad
    have lim := Nat.pow_le_pow_right (by omega : 0 < b) bad
    have q : p-1 < b^(Nat.log b (p-1)+1) := Nat.lt_pow_succ_log_self hb (p-1)
    omega
  exact ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
    (primeFactor_le prime (Nat.dvd_of_mem_primeFactors hmem))), prime, Nat.sqrt_lt.mp hp1⟩,
    mem_Icc.mpr (by unfold band; omega),by unfold band; omega⟩

theorem weight_lift {b r i n : ℕ} (hb : 2 ≤ b) (hN : b^(2*r) ≤ n) (hir : i ≤ r) :
    b^(r-i) * (∑ p ∈ primesAt n (b^(r+i)), (Nat.log b (p-1)+1) * (b^(r+i)/p))
      ≤ ∑ j ∈ Icc 1 i, (r+j)*bucket n b r j := by
  simp only [bucket, mul_sum]
  rw [sum_comm (s := Icc 1 i)]
  have sub : primesAt n (b^(r+i)) ⊆ largePrimes n := fun _ hp => (band_info hb hN hp).1
  refine le_trans ?_ (sum_le_sum_of_subset sub)
  refine sum_le_sum fun p hp => ?_
  obtain ⟨_,hj,he⟩ := band_info hb hN hp
  apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) hj)
  rw [if_pos rfl, he, Nat.mul_left_comm]
  apply Nat.mul_le_mul_left
  have pos := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  rw [Nat.le_div_iff_mul_le pos.pos, Nat.mul_assoc]
  calc
    _ ≤ b^(r-i) * b^(r+i) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ = b^(2*r) := by rw [← Nat.pow_add, show r-i+(r+i) = 2*r by omega]
    _ ≤ n := hN

theorem combine {b r s i n : ℕ} (hb : 2 ≤ b) (hs : 2 ≤ s) (hir : i ≤ r)
    (hN : b^(2*r) ≤ n) (hn : (s-1)*n ≤ s*b^(2*r))
    (h : s*i*b^(r+i) ≤ 8*r*b^(r+i) + s*(∑ p ∈ primesAt n (b^(r+i)),
      (Nat.log b (p-1)+1) * (b^(r+i)/p))) :
    s*n*i ≤ 9*r*n + s*(∑ j ∈ Icc 1 i, (r+j)*bucket n b r j) := by
  have lift := weight_lift hb hN hir
  have hmul : b^(r-i) * b^(r+i) = b^(2*r) := by
    rw [← Nat.pow_add, show r-i+(r+i) = 2*r by omega]
  have mid := Nat.mul_le_mul_left (b^(r-i)) h
  rw [Nat.mul_add, Nat.mul_left_comm _ (s*i), hmul, Nat.mul_left_comm _ (8*r),
    hmul, Nat.mul_left_comm _ s] at mid
  calc
    s*n*i = (s-1)*n*i + i*n := by
      have t : (s-1)*n+n = s*n := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ s)]
      rw [← t, Nat.add_mul, Nat.mul_comm n i]
    _ ≤ s*b^(2*r)*i + r*n := Nat.add_le_add (Nat.mul_le_mul_right _ hn) (Nat.mul_le_mul_right _ hir)
    _ = s*i*b^(2*r) + r*n := by ring
    _ ≤ _ := by
      have pm := Nat.mul_le_mul_left (8*r) hN
      have pl := Nat.mul_le_mul_left s lift
      rw [show 9*r*n = 8*r*n + r*n by ring]
      omega

end E1189.FactorialSieve
