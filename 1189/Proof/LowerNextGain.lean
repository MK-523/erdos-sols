import LowerNextBand

noncomputable section
namespace E1189.SharpPool
open Finset
open scoped Classical
set_option maxHeartbeats 1500000

variable {x d p q : ℕ}


open E1189.Simple
variable {u s r k t : ℕ}

theorem paid (ht : 2 ≤ t) (hs : 16*(2*t+1) ≤ s) (hu : 2 ≤ u)
    (su : s^(2*s) ≤ u) (xl : u^(6*t) ≤ x) (xh : x ≤ 2*u^(6*t)) :
    (∑ p ∈ largePrimes x, x/p) + 2*u^(4*t-4) ≤ lost x := by
  let Q := band u (2*t+1)
  have small (p) (hp : p ∈ Q) := window ht hu xl xh hp
  have big (p) (hp : p ∈ largePrimes x) : p ∈ primes x ∧ ban x p = p := by
    obtain ⟨mem,pr,gt⟩ := mem_filter.mp hp
    have high : x < p^(0+1)*(p+1) := by
      simpa only [zero_add,pow_one] using gt.trans_le (Nat.mul_le_mul_left p (Nat.le_succ _))
    have h := Nat.le_of_dvd (Nat.pow_pos pr.pos) (ban_dvd high)
    refine ⟨mem_primes.mpr ⟨pr,Nat.le_of_lt_succ (mem_range.mp mem)⟩,?_⟩
    exact Nat.le_antisymm (by simpa only [zero_add,pow_one] using h) (ban_large x pr)
  have sub : largePrimes x ∪ Q ⊆ primes x := by
    intro p hp
    rcases mem_union.mp hp with hl|hr
    · exact (big _ hl).1
    · exact (small _ hr).1
  have dis : Disjoint (largePrimes x) Q :=
    disjoint_left.mpr fun p hp hq => (small p hq).2.2 hp
  have qpay : 2*u^(4*t-4) ≤ ∑ p ∈ Q, x / ban x p := by
    have sz := abundant (r:=2*t+1) (by omega) hs hu su
    have gap : 2*u^(2*t) ≤ Q.card := by
      have fund : 2*(2*t+1+1)*2 ≤ u := by
        have := (Nat.le_self_pow (show 2*s ≠ 0 by omega) s).trans su
        omega
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*(2*t+1+1) by omega)
      apply le_trans _ sz
      rw [← Nat.mul_assoc,pow_succ']
      exact Nat.mul_le_mul_right _ fund
    apply le_trans _ (sum_le_sum (s:=Q) (fun p hp => (small _ hp).2.1))
    rw [sum_const,smul_eq_mul]
    apply le_trans _ (Nat.mul_le_mul_right _ gap)
    rw [Nat.mul_assoc, ← pow_add, show 2*t+(2*t-4) = 4*t-4 by omega]
  have eq : (∑ p ∈ largePrimes x, x / ban x p) = ∑ p ∈ largePrimes x, x/p := by
    apply sum_congr rfl
    intro p hp
    rw [(big p hp).2]
  have count := sum_le_sum_of_subset (f:=fun p => x / ban x p) sub
  rw [sum_union dis,eq] at count
  exact (Nat.add_le_add_left qpay _).trans count

def threshold (t : ℕ) :=
  let s := 16*(2*t+1)
  (s^(2*s) + 6*t*s + 2)^(6*t)

theorem correction (ht : 2 ≤ t) (hx : threshold t ≤ x) :
    x^(4*t-4) ≤ (lost x - ∑ p ∈ largePrimes x, x/p)^(6*t) := by
  let s := 16*(2*t+1)
  have hs : 2 ≤ s := by unfold s; omega
  have lim : (s^(2*s) + 2*(3*t)*s + 2)^(2*(3*t)) ≤ x := by
    rw [← Nat.mul_assoc 2 3]
    exact hx
  obtain ⟨u,hu,su,xl,_,scale⟩ := Root.approx hs (by omega : 1 ≤ 3*t) lim
  rw [← Nat.mul_assoc 2 3] at xl scale
  have xh : x ≤ 2*u^(6*t) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < s-1 by omega)
    apply scale.trans
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)

  have count := paid ht (show 16*(2*t+1) ≤ s from le_rfl) hu su xl xh
  have sub : 2*u^(4*t-4) ≤ lost x - ∑ p ∈ largePrimes x, x/p := by omega
  apply le_trans (Nat.pow_le_pow_left xh _)
  apply le_trans _ (Nat.pow_le_pow_left sub (6*t))
  rw [mul_pow,mul_pow,Nat.pow_right_comm u]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem improved {v : ℕ} (ht : 2 ≤ t) (hx : threshold t ≤ x) (hk : 26 ≤ k)
    (hv : v ∈ Largest k) (vx : v ≤ x) :
    x^(4*t-4) ≤ (x - (k+4+∑ p ∈ largePrimes x, x/p))^(6*t) := by
  have base := SharpPool.lower hk hv vx
  exact (correction ht hx).trans (Nat.pow_le_pow_left (by omega) _)

#print axioms correction
#print axioms improved
end E1189.SharpPool
