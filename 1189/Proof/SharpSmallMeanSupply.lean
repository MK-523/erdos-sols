import SharpSmallMeanUpper

/-! # Prime choices from disjoint exponent intervals -/
noncomputable section
namespace E1189.SharpTail
open Finset
set_option maxHeartbeats 1700000
variable {b r i : ℕ}

theorem band_supply (hr : 1 ≤ r) (hi : 1 ≤ i) (hir : i ≤ r)
    (hb : (16*r)^(2*(16*r)) ≤ b) :
    b^r * i ≤ 2 * (r+i) * (band (b^r) (b^(r+i))).card := by
  let A := band (b^r) (b^(r+i))
  have lo := mass_lower hr hi hir hb
  have br : (0:ℚ) ≤ b^r := by positivity
  have high : (b:ℚ)^r * mu A ≤ A.card := by
    rw [mu,mul_sum]
    calc
      _ ≤ ∑ _p ∈ A, (1:ℚ) := by
        refine sum_le_sum fun p hp => ?_
        rw [←mul_div_assoc,mul_one]
        apply (div_le_iff₀ (Nat.cast_pos.mpr (band_prime hp).pos)).mpr
        rw [one_mul]
        exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).1.le
      _ = _ := by simp
  have a : (1:ℚ) ≤ i := by exact_mod_cast hi
  have h : (b:ℚ)^r * i ≤ 2 * (r+(i:ℚ)) * A.card := by
    have p : (0:ℚ) < r+(i:ℚ) := by positivity
    have d : (i:ℚ)-1/2 ≤ mu A * (r+(i:ℚ)) := (div_le_iff₀ p).mp lo
    linarith only [mul_le_mul_of_nonneg_left high p.le,mul_le_mul_of_nonneg_left d br,
      mul_le_mul_of_nonneg_left a br]
  exact_mod_cast h

def primesAt (b r : ℕ) := band (b^r) (b^(r+1))

theorem primesAt_card (hr : 1 ≤ r) (hb : (16*r)^(2*(16*r)) ≤ b) :
    b^(r-1) ≤ (primesAt b r).card := by
  have g := (Nat.le_self_pow (by omega : 2*(16*r) ≠ 0) _).trans hb
  have h := band_supply hr (i:=1) le_rfl hr hb
  rw [mul_one] at h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < b by omega)
  rw [←pow_succ', Nat.sub_add_cancel hr]
  exact h.trans (Nat.mul_le_mul_right _ (by omega : 2 * (r+1) ≤ b))

abbrev PrimeTuple (b : ℕ) (I : Finset ℕ) := ∀ i : I, ↥(primesAt b i)

theorem tuple_supply (I : Finset ℕ) (hr : ∀ i ∈ I, 1 ≤ i)
    (hb : ∀ i ∈ I, (16*i)^(2*(16*i)) ≤ b) :
    b^(∑ i ∈ I, (i-1)) ≤ Fintype.card (PrimeTuple b I) := by
  rw [Fintype.card_pi,←prod_pow_eq_pow_sum]
  simp only [Fintype.card_coe]
  rw [←prod_attach I (fun i => b^(i-1))]
  exact prod_le_prod' fun i _ => primesAt_card (hr i i.property) (hb i i.property)

#print axioms band_supply
#print axioms tuple_supply
end E1189.SharpTail
