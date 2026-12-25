import DenseRetain

/-! # Admissible large-prime supports and rounding to the grid -/
noncomputable section
namespace E1189.Dense
open Finset SharpTail
open scoped Classical
set_option maxHeartbeats 2100000
variable {t b x n p : ℕ} {s : Scale t} {E M : Finset ℕ} {S U : Finset ℕ}

def support (b : ℕ) (P : Finset ℕ) := P.image (group b)

structure Allowed (s : Scale t) (S : Finset ℕ) : Prop where
  sub : S ⊆ indices s
  many : 2 ≤ S.card
  size : S.card ≤ s.D
  low : 2*s.r ≤ (∑ i ∈ S, i) + 2*s.B
  high : (∑ i ∈ S, i) + S.card + s.β ≤ 2*s.r
  last : ∃ i ∈ S, 4*s.B < i

theorem Allowed.common (u : Allowed s U) (h : Allowed s S) (sub : U ⊆ S)
    {j : ℕ} (m : j ∈ S) (top : ∀ i ∈ S, i ≤ j) : j ∈ U := by
  by_contra ne
  obtain ⟨i,hi,lt⟩ := h.last
  have sub' : insert j U ⊆ S := insert_subset m sub
  have sum := sum_le_sum_of_subset (f:=fun i => i) sub'
  rw [sum_insert ne] at sum
  have := u.low
  have := h.high
  have := top i hi
  omega

theorem support_bounds (hb : 2 ≤ b) (P : Finset ℕ) (pr : ∀ p ∈ P, Nat.Prime p)
    (inj : Set.InjOn (group b) ↑P) :
    b^(∑ i ∈ support b P, i) ≤ (∏ p ∈ P,p) ∧
      (∏ p ∈ P,p) ≤ b^((∑ i ∈ support b P, i) + (support b P).card) := by
  unfold support
  rw [sum_image inj,card_image_of_injOn inj]
  constructor
  · rw [←prod_pow_eq_pow_sum]
    apply prod_le_prod' 
    intro p hp
    exact (mem_Ioc.mp (mem_filter.mp (bin_range hb (pr p hp))).1).1.le
  · have e : ∑ p ∈ P, (group b p + 1) = (∑ p ∈ P, group b p) + P.card := by
      simp [sum_add_distrib]
    rw [←e,←prod_pow_eq_pow_sum]
    apply prod_le_prod'
    intro p hp
    exact (mem_Ioc.mp (mem_filter.mp (bin_range hb (pr p hp))).1).2

theorem Scale.At.count {i d : ℕ} (h : s.At b x) (mem : n ∈ Icc 1 x)
    (bound : 2*s.r < i*d) : (outer n (b^i)).card ≤ d := by
  by_contra! hc
  have u := outer_size (y:=b^i) mem
  have z := Nat.pow_le_pow_left (Nat.le_succ (b^i)) (outer n (b^i)).card
  rw [←pow_mul] at z
  have e := (Nat.pow_le_pow_iff_right (show 1 < b from h.base)).mp (z.trans (u.trans h.top))
  have l := Nat.mul_le_mul_left i hc
  rw [Nat.mul_succ] at l
  have : 0 < i := Nat.pos_of_mul_pos_right (by omega : 0 < i*d)
  omega

namespace Retained

theorem last (h : Retained s b x E M n) :
    ∃ i ∈ support b (outer n (b^s.c)), 4*s.B < i := by
  have := s.bounds
  by_contra! no
  have all : n.primeFactors.filter (· ≤ b^(5*s.B)) = n.primeFactors := by
    apply filter_true_of_mem
    intro p hp
    by_contra! gt
    have low : b^s.c < p := lt_of_le_of_lt (Nat.pow_le_pow_right h.base.pos (by omega)) gt
    have mem : p ∈ outer n (b^s.c) := mem_filter.mpr ⟨hp,low⟩
    have cut := no _ (mem_image_of_mem (group b) mem)
    exact gt.not_ge ((group_lt _ h.base.base (Nat.prime_of_mem_primeFactors hp)).mp (by omega))
  have small := h.largest
  unfold smooth at small
  rw [all, ←Nat.prod_primeFactors_pow_factorization (by have := (mem_Icc.mp h.mem).1;omega : n ≠ 0)]
    at small
  exact h.lower.not_gt small

theorem allowed (h : Retained s b x E M n) :
    Allowed s (support b (outer n (b^s.c))) := by
  let P := outer n (b^s.c)
  let S := support b P
  have sub : S ⊆ indices s := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact (h.large_bin hp).1
  have count : S.card ≤ s.D :=
    card_image_le.trans (h.base.count h.mem s.size)
  have ⟨lo,hi⟩ := support_bounds h.base.base P
    (fun _ hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1) h.large_inj
  have hp : 1 < b := h.base.base
  have := s.depth
  have := s.bounds
  have low : 2*s.r ≤ (∑ i ∈ S, i) + 2*s.B := by
    have hz := h.lower.trans (h.decomp.le.trans (Nat.mul_le_mul h.light.le hi))
    rw [←pow_add] at hz
    have zz : 2*s.r-1 ≤ s.B + ((∑ i ∈ S, i) + S.card) :=
      (Nat.pow_le_pow_iff_right hp).mp hz
    omega
  have high : (∑ i ∈ S, i) + S.card + s.β ≤ 2*s.r := by
    have hz := (Nat.mul_le_mul h.heavy.le lo).trans
      (h.decomp.ge.trans ((mem_Icc.mp h.mem).2.trans h.base.top))
    rw [←pow_add] at hz
    have zz : 2*s.β + (∑ i ∈ S, i) ≤ 2*s.r+1 :=
      (Nat.pow_le_pow_iff_right hp).mp hz
    omega
  refine ⟨sub,?_,count,low,high,h.last⟩
  change 2 ≤ S.card
  by_contra! ht
  have val : (∑ i ∈ S, i) ≤ ∑ _i ∈ S,s.r := by
    apply sum_le_sum
    intro i hi
    have := (mem_Ico.mp (sub hi)).2
    omega
  rw [sum_const,smul_eq_mul] at val
  have sz := Nat.mul_le_mul_right s.r (show S.card ≤ 1 by omega)
  omega
#print axioms allowed
#print axioms Allowed.common
end Retained
end E1189.Dense
