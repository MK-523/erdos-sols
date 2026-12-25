import Scale
import Mathlib.Data.Nat.Choose.Factorization

namespace E1189.Scale
open Finset Real Filter Topology Envelope
noncomputable section
set_option maxHeartbeats 2400000

theorem many_primes (m : ℕ) (hm : 4 ≤ m) :
    (2:ℕ)^m ≤ (2*m)^(primes (2*m)).card := by
  have h : 2^m ≤ m.centralBinom := by
    have t := Nat.four_pow_lt_mul_centralBinom m hm
    rw [show 4=2*2 by decide,mul_pow] at t
    have l := Nat.mul_le_mul_right m.centralBinom (Nat.lt_two_pow_self (n:=m)).le
    exact le_of_mul_le_mul_left (t.le.trans l) (by positivity)
  have eq : (∏ p ∈ primes (2*m), p ^ m.centralBinom.factorization p) = m.centralBinom := by
    refine Eq.trans ?_ (Nat.prod_pow_factorization_centralBinom m)
    apply prod_subset (filter_subset _ _)
    intro p hp ho
    have np : ¬ p.Prime := fun hh => ho (mem_filter.mpr ⟨hp,hh⟩)
    rw [Nat.factorization_eq_zero_of_not_prime _ np, pow_zero]
  apply h.trans
  conv_lhs => rw [← eq]
  rw [← Finset.prod_const]
  apply prod_le_prod'
  intro p hp
  rw [Nat.centralBinom_eq_two_mul_choose]
  exact Nat.pow_factorization_choose_le (by omega)

theorem cheap_primes {n m : ℕ} (hm : 4 ≤ m) (ht : 2*m ≤ n.sqrt) :
    ((primes (2*m)).card : ℝ) * log 2 ≤ value (n+1) n + log ((n:ℝ)+2) := by
  have c : ∑ p ∈ primes (2*m), (p-1)*1 ≤ n := by
    calc
      _ ≤ ∑ _p ∈ primes (2*m), (2*m-1) := by
        exact sum_le_sum fun p hp => by have := (prime_mem.mp hp).2; omega
      _ = (primes (2*m)).card * (2*m-1) := by simp
      _ ≤ (2*m+1) * (2*m-1) := Nat.mul_le_mul_right _ (by
        simpa [primes] using (card_le_card (filter_subset Nat.Prime (range (2*m+1)))))
      _ ≤ (2*m)*(2*m) := by
        have e : 2*m-1+1 = 2*m := by omega
        nlinarith
      _ ≤ _ := (Nat.mul_le_mul ht ht).trans (Nat.sqrt_le n)
  have h := logs_bound (n+1) 1 n (primes (2*m)) (fun _ => 1) (by omega)
    (fun p hp => ⟨(prime_mem.mp hp).1,(prime_mem.mp hp).2.trans
      (ht.trans ((Nat.sqrt_le_self _).trans (Nat.le_succ _)))⟩)
    (fun _ _ => by omega) c
  norm_num [Envelope.error,add_assoc] at h
  exact h

theorem growth {n : ℕ} (hn : 100 ≤ n) :
    √(n:ℝ) ≤ 16 * (value (n+1) n + log ((n:ℝ)+2)) * log n := by
  let m := n.sqrt/2
  have hm : 4 ≤ m := by
    have : 10 ≤ n.sqrt := by
      by_contra! hc
      have := Nat.sqrt_lt.mp hc
      omega
    omega
  have ht : 2*m ≤ n.sqrt := Nat.mul_div_le _ _
  have r : √(n:ℝ) ≤ 4*(m:ℝ) := by
    have s : n.sqrt.succ ≤ 4*m := by omega
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    exact_mod_cast ((Nat.lt_succ_sqrt' n).le.trans (Nat.pow_le_pow_left s 2))
  have two : (1:ℝ)/2 ≤ log 2 := by
    have l := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at l
    linarith
  let a := (primes (2*m)).card
  have e := Real.log_le_log (show 0 < (2:ℝ)^m by positivity)
    (show (2:ℝ)^m ≤ (n:ℝ)^a by
      exact_mod_cast ((many_primes m hm).trans (Nat.pow_le_pow_left
        (ht.trans (Nat.sqrt_le_self n)) a)))
  rw [log_pow,log_pow] at e
  have f : (a:ℝ) * log 2 ≤ value (n+1) n + log ((n:ℝ)+2) := cheap_primes hm ht
  have t : (a:ℝ) ≤ 2 * (value (n+1) n + log ((n:ℝ)+2)) := by
    linarith only [f, mul_le_mul_of_nonneg_left two (Nat.cast_nonneg a)]
  have ll : 0 ≤ log n := le_trans zero_le_one (logs (by omega : 10 ≤ n)).1
  linarith only [r,e,mul_le_mul_of_nonneg_left two (Nat.cast_nonneg m),
    mul_le_mul_of_nonneg_right t ll]


lemma eventual_absorb (a : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    ∀ᶠ n : ℕ in atTop, c * (log (n:ℝ))^a ≤ √(n:ℝ) := by
  have lim : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 10, lim.eventually (eventually_ge_atTop
    (c*coeff (a+1)))] with n hn h
  have h1 : 1 < (n:ℝ) := by exact_mod_cast (show 1<n by omega)
  apply le_of_mul_le_mul_right _ (log_pos h1)
  calc
    _ = c * (log n)^(a+1) := by rw [pow_succ,mul_assoc]
    _ ≤ c * (√(n:ℝ) * coeff (a+1)) := mul_le_mul_of_nonneg_left (logpow _ h1) hc
    _ = √(n:ℝ) * (c * coeff (a+1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

theorem eventual_growth :
    ∀ᶠ n : ℕ in atTop, √(n:ℝ) ≤ 32 * value (n+1) n * log n := by
  filter_upwards [eventually_ge_atTop 100,eventual_absorb 2 64 (by norm_num)] with n hn he
  have hl := logs (show 10 ≤ n by omega)
  linarith only [growth hn,he,mul_le_mul_of_nonneg_right hl.2.1 (le_trans zero_le_one hl.1)]

theorem eventual_pos : ∀ᶠ n : ℕ in atTop, 0 < value (n+1) n := by
  filter_upwards [eventually_ge_atTop 100,eventual_growth] with n hn hg
  rcases (value_nonneg (n+1) n).eq_or_lt with e|a
  · rw [← e] at hg
    have np : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
    linarith [Real.sqrt_pos_of_pos np]
  exact a

theorem log_vs_value (a : ℕ) :
    Tendsto (fun n : ℕ => (log (n:ℝ))^a / value (n+1) n) atTop (𝓝 0) := by
  have lim : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply squeeze_zero' _ _ (lim.const_div_atTop 1)
  · filter_upwards [eventually_ge_atTop 10, eventual_pos] with n hn hp
    have hl := (logs hn).1
    exact div_nonneg (pow_nonneg (le_trans zero_le_one hl) _) hp.le
  filter_upwards [eventually_ge_atTop 10, eventual_pos, eventual_growth,
    eventual_absorb (a+2) 32 (by norm_num)] with n hn hp hg ht
  have hl : 0 < log n := lt_of_lt_of_le zero_lt_one (logs hn).1
  rw [div_le_div_iff₀ hp hl]
  apply le_of_mul_le_mul_right _ (show 0 < 32 * log n by positivity)
  rw [pow_add] at ht
  linarith only [hg,ht]

#print axioms growth
#print axioms eventual_growth
#print axioms log_vs_value
end
end E1189.Scale
