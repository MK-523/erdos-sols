import WideInstance
import Certificate

/-! # Mass of a base prime row after removing the auxiliary primes -/
noncomputable section
namespace E1189.Wide
open Finset Construct Construct.Data Chain Chain.Digits
open scoped Classical
set_option exponentiation.threshold 3500
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {u r k n : ℕ}

open Construct.Data.WideBase
variable (a : Choice u) {z : ℕ}

theorem transfer_linear (c : ℚ) (z : ℕ) :
    transfer (fun j => c * (j:ℚ)) z = c * harmonic z := by
  induction z with
  | zero => simp [Digits.transfer,harmonic]
  | succ z ih =>
    rw [transfer_step,ih,Nat.cast_succ]
    have e : harmonic (z+1) = harmonic z + 1 / ((z:ℚ)+1) := by
      rw [harmonic,harmonic,sum_range_succ]
    rw [e]
    ring

theorem row_supply (hn : n ≤ u^800) (hz : z < n) :
    (995/1000:ℚ) * z ≤
      ((available (expo (u^800)) ((ns a.E (u^800)).filter (· < n)) z).card:ℚ) := by
  have sub : available (expo (u^800)) (ns a.E (u^800)) z ⊆
      available (expo (u^800)) ((ns a.E (u^800)).filter (· < n)) z := by
    intro v hv
    obtain ⟨pos,sz,dv⟩ := mem_available.mp hv
    refine mem_available.mpr ⟨pos,sz,?_⟩
    apply dvd_aux pos (by omega)
    intro p hp pd
    have small : p < n := ((Nat.le_of_dvd pos pd).trans sz).trans_lt hz
    have ex : p ∉ a.E := by
      intro h
      have notdv : ¬ p ∣ D (expo (u^800)) (ns a.E (u^800)) := by
        have c : p.Coprime (D (expo (u^800)) (ns a.E (u^800))) := by
          apply cop_D
          intro m hm
          have := mem_ns.mp hm
          exact (Nat.coprime_primes hp this.1).mpr (by rintro rfl; exact this.2.2 h)
        exact fun pv => hp.ne_one (c.eq_one_of_dvd pv)
      exact notdv (dvd_trans pd dv)
    exact List.mem_filter.mpr ⟨mem_ns.mpr ⟨hp,small.le.trans hn,ex⟩,decide_eq_true small⟩
  refine le_trans ?_ (Nat.cast_le.mpr (card_le_card sub))
  have h := supply a.E_card a.E_large (hz.le.trans hn)
  have hc : 995*z ≤ 1000 * (available (expo (u^800)) (ns a.E (u^800)) z).card := by omega
  rw [div_mul_eq_mul_div,div_le_iff₀ (by decide : (0:ℚ) < 1000),mul_comm _ 1000]
  exact_mod_cast hc

theorem row_mass (hn : n ≤ u^800) (hz : z < n) :
    (995/1000:ℚ) * harmonic z ≤
      reciprocal (prefixSet (expo (u^800)) (ns a.E (u^800)) n) := by
  rw [← transfer_linear,prefix_eq _ _ (by omega)]
  refine le_trans (mass_bound _ _ (fun j hj => row_supply a hn (hj.trans_lt hz))) ?_
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => div_nonneg zero_le_one (Nat.cast_nonneg i))
  intro v hv
  obtain ⟨pos,le,dv⟩ := mem_available.mp hv
  exact mem_available.mpr ⟨pos,by omega,dv⟩

#print axioms row_mass
end E1189.Wide
