import SharpSmoothProfile

/-! # Two inverse counting bounds for the least largest modulus -/
noncomputable section
namespace E1189.SharpPool
open Finset
set_option maxHeartbeats 1500000
variable {k x : ℕ}

/-- First endpoint with at least k integers having no prime factor above its square root. -/
def primeInv (k : ℕ) := sInf {y : ℕ | k ≤ profile y}

/-- First endpoint with at least k candidates surviving the pruning algorithm. -/
def poolInv (k : ℕ) := sInf {y : ℕ | k ≤ (pool y).card}

theorem pool_le_profile (x : ℕ) : (pool x).card ≤ profile x := by
  obtain rfl|pos := Nat.eq_zero_or_pos x
  · rw [show (pool 0).card = 0 by decide]
    exact Nat.zero_le _
  have h := pool_size_bound pos
  unfold profile toll
  omega

theorem pool_inv_spec (hk : 5 ≤ k) :
    IsLeast {x : ℕ | k ≤ (pool x).card} (poolInv k) := by
  have h : k ≤ (pool (leastModulus k)).card := Nat.le.intro (payment k hk)
  exact ⟨Nat.sInf_mem (s:={x : ℕ | k ≤ (pool x).card}) ⟨leastModulus k,h⟩,
    fun _ h => Nat.sInf_le h⟩

theorem prime_spec (hk : 5 ≤ k) :
    IsLeast {y : ℕ | k ≤ profile y} (primeInv k) := by
  have h : k ≤ (pool (poolInv k)).card := (pool_inv_spec hk).1
  exact ⟨Nat.sInf_mem (s:={y : ℕ | k ≤ profile y}) ⟨poolInv k,h.trans (pool_le_profile _)⟩,
    fun _ h => Nat.sInf_le h⟩

theorem inv_order (hk : 5 ≤ k) :
    k ≤ primeInv k ∧ primeInv k ≤ poolInv k ∧ poolInv k ≤ leastModulus k := by
  have h : k ≤ (pool (poolInv k)).card := (pool_inv_spec hk).1
  have l : k ≤ profile (primeInv k) := (prime_spec hk).1
  exact ⟨l.trans (Nat.sub_le _ _), (prime_spec hk).2 (h.trans (pool_le_profile _)),
    (pool_inv_spec hk).2 (Nat.le.intro (payment k hk))⟩

#print axioms prime_spec
#print axioms pool_inv_spec
#print axioms inv_order
end E1189.SharpPool
