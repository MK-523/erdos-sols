import Slope
import Mathlib.Data.Nat.Factorization.Basic

/-! # Exact first and second moments for distinct prime divisors -/
namespace E1189.SharpTail
open Finset
set_option maxHeartbeats 1500000
variable {P : Finset ℕ} {x A B p q : ℕ}

/-- Reciprocal mass and number of primes of P dividing n. -/
def mu (P : Finset ℕ) : ℚ := ∑ p ∈ P, 1 / (p:ℚ)

def indicator (p n : ℕ) : ℚ := if p ∣ n then 1 else 0

def count (P : Finset ℕ) (n : ℕ) : ℚ := ∑ p ∈ P, indicator p n

theorem mu_nn (P : Finset ℕ) : 0 ≤ mu P :=
  sum_nonneg fun _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _)

theorem mu_pos (prime : ∀ p ∈ P, Nat.Prime p) (ne : P.Nonempty) : 0 < mu P :=
  sum_pos (fun p hp => div_pos zero_lt_one (Nat.cast_pos.mpr (prime p hp).pos)) ne

theorem multiples (x p : ℕ) :
    (∑ n ∈ Icc 1 x, indicator p n) = ((x / p : ℕ) : ℚ) := by
  unfold indicator
  rw [sum_boole,← Nat.card_multiples' x p]
  have eq : (Icc 1 x).filter (p ∣ ·) = (range x.succ).filter (fun n => n ≠ 0 ∧ p ∣ n) := by
    ext n
    simp only [mem_filter,mem_Icc,mem_range]
    omega
  rw [eq]

theorem pair (hp : Nat.Prime p) (hq : Nat.Prime q) (ne : p ≠ q) (x : ℕ) :
    (∑ n ∈ Icc 1 x, indicator p n * indicator q n) = ((x / (p*q) : ℕ) : ℚ) := by
  rw [← multiples]
  apply sum_congr rfl
  intro n _
  have eq : p*q ∣ n ↔ p ∣ n ∧ q ∣ n := by
    refine ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h,dvd_trans (dvd_mul_left _ _) h⟩,?_⟩
    exact fun h => ((Nat.coprime_primes hp hq).mpr ne).mul_dvd_of_dvd_of_dvd h.1 h.2
  simp only [indicator,eq]
  split_ifs <;> simp_all

theorem diagonal (p x : ℕ) :
    (∑ n ∈ Icc 1 x, indicator p n * indicator p n) = ((x / p : ℕ) : ℚ) := by
  rw [← multiples]
  apply sum_congr rfl
  intro n _
  unfold indicator
  split <;> simp

theorem first (x : ℕ) (P : Finset ℕ) :
    (∑ n ∈ Icc 1 x, count P n) = ∑ p ∈ P, ((x / p : ℕ) : ℚ) := by
  unfold count
  rw [sum_comm]
  exact sum_congr rfl fun p _ => multiples x p

theorem second (x : ℕ) (prime : ∀ p ∈ P, Nat.Prime p) :
    (∑ n ∈ Icc 1 x, (count P n)^2) =
      ∑ p ∈ P, ∑ q ∈ P,
        if p = q then ((x / p : ℕ) : ℚ) else ((x / (p*q) : ℕ) : ℚ) := by
  simp only [count,pow_two,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  rw [sum_comm]
  apply sum_congr rfl
  intro q hq
  by_cases e : p = q
  · subst q
    simp [diagonal]
  · rw [if_neg e,mul_comm p q]
    exact pair (prime q hq) (prime p hp) (Ne.symm e) x

theorem floor_upper (x : ℕ) (hp : 0 < p) :
    ((x / p : ℕ) : ℚ) ≤ (x:ℚ) / p := by
  apply (le_div_iff₀ (Nat.cast_pos.mpr hp)).mpr
  exact_mod_cast Nat.div_mul_le_self x p

theorem floor_lower (x : ℕ) (hp : 0 < p) :
    (x:ℚ) / p ≤ ((x / p : ℕ) : ℚ) + 1 := by
  apply (div_le_iff₀ (Nat.cast_pos.mpr hp)).mpr
  exact_mod_cast (Nat.lt_mul_div_succ x hp).le.trans (mul_comm p _).le

#print axioms first
#print axioms second
end E1189.SharpTail
