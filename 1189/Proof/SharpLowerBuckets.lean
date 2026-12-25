import Sieve
import SharpLowerReverse
namespace E1189.FactorialSieve
open Finset
set_option maxHeartbeats 3000000
variable {b i r n p y : ℕ}

/-- An aggregate upper bound on the weighted count of primes above the
square root and below a geometric cutoff. -/
theorem weighted_upper (hr : 2 ≤ r) (hb : 2*r+1 ≤ b)
    (hn : b^(2*r) ≤ n) (hi : i ≤ r+1) :
    (∑ j ∈ Icc 1 i, (r+j)*bucket n b r j) ≤ (i+5)*n := by
  let L := b^(r+i)
  let y := b^(r+i+1)
  let A := (largePrimes n).filter (fun p => p ≤ L)
  let d := fun p => Nat.log b (p-1)
  have pb : 0 < b := by omega
  have py : 0 < y := Nat.pow_pos pb
  have yl : L ≤ y := Nat.pow_le_pow_right pb (by omega)
  have pos : 0 < n := (Nat.pow_pos pb).trans_le hn
  have lim := pool_size_bound pos
  have mem (p : ℕ) (hp : p ∈ A) : p.Prime ∧ b^r < p ∧ p ≤ y := by
    obtain ⟨m,hL⟩ := mem_filter.mp hp
    obtain ⟨_,prime,big⟩ := mem_filter.mp m
    have sq : b^r ≤ n.sqrt :=
      Nat.le_sqrt.mpr (by rw [←pow_two,←pow_mul,Nat.mul_comm r];exact hn)
    exact ⟨prime,sq.trans_lt (Nat.sqrt_lt.mpr big),hL.trans yl⟩
  have step (p : ℕ) (hp : p ∈ largePrimes n) : b^r < p := by
    have sq : b^r ≤ n.sqrt :=
      Nat.le_sqrt.mpr (by rw [←pow_two,←pow_mul,Nat.mul_comm r];exact hn)
    exact sq.trans_lt (Nat.sqrt_lt.mpr (mem_filter.mp hp).2.2)
  have basic : (∑ j ∈ Icc 1 i, (r+j)*bucket n b r j) ≤
      (∑ p ∈ A, d p*(n/p)) + ∑ p ∈ largePrimes n,n/p := by
    unfold A
    simp only [bucket,Finset.mul_sum]
    rw [sum_comm, sum_filter,←sum_add_distrib]
    apply sum_le_sum
    intro p hp
    have pr := (mem_filter.mp hp).2.1
    have high := step p hp
    have big : r < d p+1 := by
      change r < depth b r p
      exact Nat.lt_of_not_ge (fun h => high.not_ge ((depth_le_iff r r (by omega) pr.one_lt).mp h))
    have eq : r + band b r p = d p + 1 := by unfold d at big ⊢; unfold band;omega
    simp only [mul_ite,mul_zero]
    rw [sum_ite_eq (Icc 1 i) (band b r p) (fun j => (r+j)*(n/p))]
    by_cases bc : band b r p ∈ Icc 1 i
    · have hhi := (mem_Icc.mp bc).2
      have lt : p ≤ L := (depth_le_iff r (r+i) (by omega) pr.one_lt).mp
        (show d p + 1 ≤ r+i by omega)
      rw [if_pos bc,if_pos lt,eq,add_mul,one_mul]
    · rw [if_neg bc]
      exact Nat.zero_le _
  have ct : (∑ p ∈ A, d p) ≤ y := by
    have sub : A ⊆ Icc 1 L := by
      intro p hp
      exact mem_Icc.mpr ⟨(mem p hp).1.pos,(mem_filter.mp hp).2⟩
    have num : A.card ≤ L := (card_le_card sub).trans (by rw [Nat.card_Icc];omega)
    have h := sum_le_card_nsmul A d (r+i) (by
      intro p hp
      have hh : d p+1 ≤ r+i := (depth_le_iff r (r+i) (by omega)
        (mem p hp).1.one_lt).mpr (mem_filter.mp hp).2
      omega)
    rw [smul_eq_mul] at h
    exact h.trans ((Nat.mul_le_mul num (show r+i ≤ b by omega)).trans (pow_succ b (r+i)).symm.le)
  have first : (∑ p ∈ A, d p*(n/p)) ≤ (i+4)*n := by
    have w : (∑ p ∈ A, d p*(y/p)) ≤ (i+3)*y := weighted_cap hr (by omega) rfl A mem
    apply Nat.le_of_mul_le_mul_left _ py
    calc
      _ ≤ n * ((∑ p ∈ A, d p*(y/p)) + ∑ p ∈ A,d p) := by
        rw [←sum_add_distrib,mul_sum,mul_sum]
        apply sum_le_sum
        intro p hp
        rw [Nat.mul_left_comm y, ← Nat.mul_succ, Nat.mul_left_comm n]
        exact Nat.mul_le_mul_left _ (ratioFloor n y p (mem p hp).1.pos)
      _ ≤ n*((i+3)*y+y) := Nat.mul_le_mul_left _ (Nat.add_le_add w ct)
      _ = _ := by ring
  exact (basic.trans (Nat.add_le_add first (show (∑ p ∈ largePrimes n,n/p) ≤ n by omega))).trans
    (by ring_nf; exact le_rfl)
end E1189.FactorialSieve
