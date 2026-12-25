import SharpSmallMean
import SharpTailCount

/-! # Quantitative control on the low tail of the smooth part

The factorial sieve supplies one quarter of reciprocal mass in each
interval (u,u²] for all u above a fixed explicit threshold.
-/
namespace E1189.SharpTail
open Finset
set_option maxHeartbeats 2200000
variable {b x y z t n : ℕ}

theorem smooth_eq_part (y n : ℕ) : smooth y n = SmallMean.part y n := by
  unfold smooth SmallMean.part
  apply Finset.prod_subset
  · intro p hp
    obtain ⟨pr,le⟩ := mem_filter.mp hp
    exact SharpPool.mem_primes.mpr ⟨Nat.prime_of_mem_primeFactors pr,le⟩
  · intro p hp hn
    have out : p ∉ n.primeFactors := fun h => hn
      (mem_filter.mpr ⟨h,(SharpPool.mem_primes.mp hp).2⟩)
    have eq : n.factorization p = 0 := by
      by_contra ne
      exact out (by simpa using (Finsupp.mem_support_iff.mpr ne))
    rw [eq,pow_zero]

theorem block_mass (hx : FactorialSieve.threshold 1 36 ≤ x) :
    (1:ℚ) / 4 ≤ mu (largePrimes x) := by
  have xp : 0 < x := (show 0 < FactorialSieve.threshold 1 36 by
    exact lt_of_lt_of_le (by decide : 0 < 26) (le_max_left _ _)).trans_le hx
  have s := FactorialSieve.sieve (n:=x) (show 1 ≤ 1 from le_rfl) (show 2 ≤ 36 by decide)
    ((le_max_right _ _).trans hx)
  have cmp : (↑(∑ p ∈ largePrimes x,x/p):ℚ) ≤ (x:ℚ)*mu (largePrimes x) := by
    rw [Nat.cast_sum,mu,mul_sum]
    apply sum_le_sum
    intro p hp
    rw [←mul_div_assoc,mul_one]
    exact floor_upper x (mem_filter.mp hp).2.1.pos
  rw [show FactorialSieve.harmonicBlock 1 = (1:ℚ)/2 by decide +kernel] at s
  norm_num only [Nat.cast_ofNat] at s
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr xp : 0 < (x:ℚ))
  linarith only [cmp,s]

theorem square_mass (hb : FactorialSieve.threshold 1 36 ≤ b) :
    (1:ℚ) / 4 ≤ mu (band b (b^2)) := by
  have eq : band b (b^2) = largePrimes (b^2) := by
    ext p
    simp only [band,largePrimes,mem_filter,mem_range,Nat.lt_succ_iff,mem_Ioc]
    rw [←Nat.sqrt_lt,Nat.sqrt_eq']
    tauto
  rw [eq]
  exact block_mass (hb.trans (Nat.le_self_pow (by decide) _))

theorem mass_add (h₁ : b ≤ y) (h₂ : y ≤ z) :
    mu (band b z) = mu (band b y) + mu (band y z) := by
  have e : band b z = band b y ∪ band y z := by
    ext p
    simp only [band,mem_filter,mem_Ioc,mem_union]
    by_cases h : p ≤ y
    · simp [h,h.trans h₂,not_lt_of_ge h]
    · have gt := lt_of_not_ge h
      simp [h,gt,h₁.trans_lt gt]
  have dis : Disjoint (band b y) (band y z) := by
    apply disjoint_left.mpr
    intro p hp hq
    exact ((mem_Ioc.mp (mem_filter.mp hq).1).1).not_ge (mem_Ioc.mp (mem_filter.mp hp).1).2
  rw [e,mu,sum_union dis]
  rfl

theorem dyadic_mass (hb : FactorialSieve.threshold 1 36 ≤ b) (t : ℕ) :
    (t:ℚ) / 4 ≤ mu (band b (b^(2^t))) := by
  induction t with
  | zero => simpa using mu_nn (band b b)
  | succ t ih =>
    have le : b ≤ b^(2^t) := Nat.le_self_pow (by positivity) _
    rw [pow_succ, pow_mul,mass_add le (Nat.le_self_pow (by decide : 2 ≠ 0) _)]
    push_cast
    linarith only [ih,square_mass (hb.trans le)]

#print axioms smooth_eq_part
#print axioms dyadic_mass
end E1189.SharpTail
