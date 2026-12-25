import Enumerator

/-!
# The unrestricted reciprocal maximum by a second specialization

One common period clears all denominators. The leading radix exponent
of the second evaluation equals the desired maximum times that period.
-/
namespace E1189.Contraction
open Finset
set_option maxHeartbeats 3200000

def L (k : ℕ) : ℕ := period (elems (pool (maxValue k)))
def ticks (k : ℕ) (S : Finset ℕ) := ∑ d ∈ S, L k / d
def encodedMass (k : ℕ) :=
  weighted k (fun _ => 1) (fun d => (radix k)^(L k / d))
def directMass (k : ℕ) : ℚ :=
  (Nat.log (radix k) (encodedMass k) : ℚ) / L k

theorem L_pos (k : ℕ) : 0 < L k :=
  period_pos _ (fun d hd => pool_valid _ d (mem_elems.mp hd))

theorem mass_sum (k : ℕ) :
    encodedMass k = ∑ S ∈ familyAt k (maxValue k), (radix k)^(ticks k S) := by
  rw [encodedMass, weighted_eq]
  apply sum_congr rfl
  intro S _
  rw [wt, one_mul, ticks, prod_pow_eq_pow_sum]

theorem to_ticks (k : ℕ) {S : Finset ℕ} (hi : Irred S) (hc : S.card = k) :
    (ticks k S : ℚ) = reciprocal S * L k := by
  have hs := (pool_spec hi).mpr (universal_bound k S hi hc)
  rw [ticks, Nat.cast_sum, reciprocal, sum_mul]
  refine sum_congr rfl (fun d hd => ?_)
  have dvd : d ∣ L k := dvd_period (mem_elems.mpr (hs hd))
  have hp : (0:ℚ) < d := Nat.cast_pos.mpr (Nat.lt_trans (by decide) (hi.1 d hd))
  rw [one_div, ← div_eq_inv_mul, eq_div_iff hp.ne', ← Nat.cast_mul, Nat.div_mul_cancel dvd]

theorem direct_mass (k : ℕ) (hk : 5 ≤ k) :
    IsGreatest (massValues k) (directMass k) := by
  have h := exact_mass k hk
  obtain ⟨A,ha,ca,ma⟩ := h.1
  have ha' := familyAt_spec.mpr ⟨ha,ca,universal_bound k A ha ca⟩
  have high (S) (hs : S ∈ familyAt k (maxValue k)) : ticks k S ≤ ticks k A := by
    obtain ⟨hi,hc,_⟩ := familyAt_spec.mp hs
    apply (Nat.cast_le (α:=ℚ)).mp
    rw [to_ticks k hi hc,to_ticks k ha ca,ma]
    exact mul_le_mul_of_nonneg_right (h.2 ⟨S,hi,hc,rfl⟩) (Nat.cast_nonneg _)
  have hp := radix_pos k
  have log : Nat.log (radix k) (encodedMass k) = ticks k A := by
    rw [mass_sum]
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · exact single_le_sum (f:=fun S : Finset ℕ => (radix k)^(ticks k S))
        (fun _ _ => Nat.zero_le _) ha'
    · have d : (familyAt k (maxValue k)).card < radix k := by
        have t := radix_large k
        omega
      calc
        _ ≤ (familyAt k (maxValue k)).card • (radix k)^(ticks k A) :=
          sum_le_card_nsmul _ _ _ (fun S hs => Nat.pow_le_pow_right (by omega) (high S hs))
        _ < _ := by
          rw [smul_eq_mul, pow_succ']
          exact Nat.mul_lt_mul_of_pos_right d (Nat.pow_pos (by omega))
  have hL : (0:ℚ) < L k := Nat.cast_pos.mpr (L_pos k)
  rw [directMass, log, to_ticks k ha ca, ma, mul_div_cancel_right₀ _ hL.ne']
  exact h

theorem all_values (k : ℕ) (hk : 5 ≤ k) :
    IsLeast (Largest k) (directMinimum k) ∧ IsGreatest (Largest k) (maxValue k) ∧
    IsGreatest (massValues k) (directMass k) ∧
    directCount k = {S : Finset ℕ | Irred S ∧ S.card = k}.ncard :=
  ⟨direct_minimum k hk,exact_maximum k hk,direct_mass k hk,direct_count k⟩

#check all_values
#print axioms direct_mass
#print axioms all_values
#print axioms infinitely_many_divisors
end E1189.Contraction

