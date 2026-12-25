import HyperTable
import ScaleGrowth

/-! # Size of the untruncated period table

Every squarefree product of primes at most twice the integer part of
half the square root of n belongs to the period table. -/
namespace E1189.Hyper
open Finset Real Filter Topology Envelope
noncomputable section
set_option maxHeartbeats 2400000

theorem squarefree_charge {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) :
    (∏ p ∈ P, p) ≠ 0 ∧ charge (∏ p ∈ P, p) = ∑ p ∈ P, (p-1) := by
  induction P using Finset.induction_on with
  | empty => simp [charge]
  | @insert p P h ih =>
    have prime := hp p (mem_insert_self _ _)
    obtain ⟨ne,eq⟩ := ih (fun q hq => hp _ (mem_insert_of_mem hq))
    rw [prod_insert h,sum_insert h]
    refine ⟨mul_ne_zero prime.ne_zero ne,?_⟩
    have e := ((Nat.perm_primeFactorsList_mul prime.ne_zero ne).map (fun q => q-1)).sum_eq
    rw [←eq]
    simpa [charge,Nat.primeFactorsList_prime prime] using e

theorem small_prime_product {n m : ℕ} (hm : 4 ≤ m) (ht : 2*m ≤ n.sqrt)
    {P : Finset ℕ} (sub : P ⊆ primes (2*m)) : (∏ p ∈ P, p) ∈ periods n := by
  obtain ⟨ne,eq⟩ := squarefree_charge (P:=P) (fun _ hp => (prime_mem.mp (sub hp)).1)
  apply periods_spec.mpr
  refine ⟨ne,?_⟩
  rw [eq]
  calc
    _ ≤ ∑ _p ∈ P, (2*m-1) := by
      exact sum_le_sum fun _ hp => by have := (prime_mem.mp (sub hp)).2; omega
    _ = P.card * (2*m-1) := by simp
    _ ≤ (2*m+1) * (2*m-1) := Nat.mul_le_mul_right _ (by
      apply (card_le_card sub).trans
      simpa [primes] using (card_le_card (filter_subset Nat.Prime (range (2*m+1)))))
    _ ≤ (2*m)*(2*m) := by
      have e : 2*m-1+1 = 2*m := by omega
      nlinarith
    _ ≤ _ := (Nat.mul_le_mul ht ht).trans (Nat.sqrt_le n)

theorem squarefree_count {n m : ℕ} (hm : 4 ≤ m) (ht : 2*m ≤ n.sqrt) :
    2^(primes (2*m)).card ≤ (periods n).card := by
  let A := (primes (2*m)).powerset
  let f := fun P : Finset ℕ => ∏ p ∈ P, p
  have prime (P : Finset ℕ) (h : P ∈ A) (p : ℕ) (hp : p ∈ P) : Nat.Prime p :=
    (prime_mem.mp ((mem_powerset.mp h) hp)).1
  have inj : Set.InjOn f ↑A :=
    fun P hP Q hQ eq => BaseDense.prime_product_inj (prime P hP) (prime Q hQ) eq
  have sub : A.image f ⊆ periods n := by
    intro N hN
    obtain ⟨P,hP,rfl⟩ := mem_image.mp hN
    exact small_prime_product hm ht (mem_powerset.mp hP)
  have bound := card_le_card sub
  rw [card_image_of_injOn inj,show A = (primes (2*m)).powerset from rfl,card_powerset] at bound
  exact bound

theorem period_growth {n : ℕ} (hn : 100 ≤ n) :
    √(n:ℝ) ≤ 16 * log ((periods n).card:ℝ) * log n := by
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
      exact_mod_cast ((Scale.many_primes m hm).trans (Nat.pow_le_pow_left
        (ht.trans (Nat.sqrt_le_self n)) a)))
  rw [log_pow,log_pow] at e
  have f := Real.log_le_log (show 0 < (2:ℝ)^a by positivity)
    (show (2:ℝ)^a ≤ ((periods n).card:ℝ) by exact_mod_cast squarefree_count hm ht)
  rw [log_pow] at f
  have t : (a:ℝ) ≤ 2 * log ((periods n).card:ℝ) := by
    linarith only [f, mul_le_mul_of_nonneg_left two (Nat.cast_nonneg a)]
  have ll : 0 ≤ log n := le_trans zero_le_one (Scale.logs (by omega : 10 ≤ n)).1
  linarith only [r,e,mul_le_mul_of_nonneg_left two (Nat.cast_nonneg m),
    mul_le_mul_of_nonneg_right t ll]

#print axioms squarefree_count
#print axioms period_growth
end
end E1189.Hyper
