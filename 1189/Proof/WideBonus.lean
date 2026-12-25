import WideMass
import WideAssembly
noncomputable section
namespace E1189.Wide
open Finset Construct Construct.Data Chain
open scoped Classical
set_option exponentiation.threshold 5000
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
variable {u r w k s : ℕ}

open Chain.Digits Construct.Data.WideBase

theorem full_supply (h : Huge u) (a : Choice u) :
    795 * harmonic u ≤ reciprocal (available (expo (u^800)) (ns a.E (u^800)) (u^800)) := by
  have t : (995/1000:ℚ) * harmonic (u^800) ≤
      reciprocal (available (expo (u^800)) (ns a.E (u^800)) (u^800)) := by
    rw [← transfer_linear]
    apply mass_bound
    intro z hz
    have := supply a.E_card a.E_large hz
    have hc : 995*z ≤ 1000 * (available (expo (u^800)) (ns a.E (u^800)) z).card := by omega
    rw [div_mul_eq_mul_div,div_le_iff₀ (by decide : (0:ℚ) < 1000),mul_comm _ 1000]
    exact_mod_cast hc
  have l := harmonic_band h 800
  norm_num only [Nat.cast_ofNat] at l
  linarith only [t,l,harm_nonneg u]

theorem pool_weight (h : Huge u) (hs : 10000000000 ≤ s) (su : s^(2*s) ≤ u) :
    (396/1000:ℚ) ≤ ∑ p ∈ pool u, 1/(p:ℚ) := by
  have sc : 396912560 * u^1200 ≤ 2000000000 * ∑ p ∈ pool u, cap u p := by
    rw [sum_subtype (pool u) (p:=fun p => p ∈ pool u) (fun p => Iff.rfl)]
    · simpa [total_score] using budget h hs su (fun _ => True)
    · infer_instance
  have scq : 396912560 * (u^1200:ℚ) ≤ 2000000000 * ∑ p ∈ pool u, (cap u p:ℚ) := by
    exact_mod_cast sc
  have eq : 2 * (∑ p ∈ pool u, (cap u p:ℚ)) ≤
      (u^1200:ℚ) * (∑ p ∈ pool u, 1/(p:ℚ)) := by
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro p hp
    have e := prime_range h ⟨p,hp⟩
    rw [← mul_div_assoc,mul_one]
    apply (le_div_iff₀ (Nat.cast_pos.mpr e.1.pos)).mpr
    exact_mod_cast (cap_good h e.2.1 e.2.2).2.2
  have hu : 0 < (u^1200:ℚ) := pow_pos (Nat.cast_pos.mpr h.pos) _
  apply le_of_mul_le_mul_left _ hu
  linarith only [hu,eq,scq]

def cut (u r : ℕ) := if r ∈ pool u then u^800 else 0

theorem bonus {L : Type} [Fintype L] (q : L → ℕ) (pin : ℕ)
    (h : Huge u) (hs : 10000000000 ≤ s) (su : s^(2*s) ≤ u) (a : Choice u)
    (sub : pool u ⊆ rows q) :
    312 * harmonic u ≤ requiredMass q (mandatory (expo (u^800)) (ns a.E (u^800)) (cut u) pin) := by
  let F := available (expo (u^800)) (ns a.E (u^800)) (u^800)
  have t : 312 * harmonic u ≤ reciprocal F * (∑ p ∈ pool u, 1/(p:ℚ)) := by
    have a1 := mul_le_mul_of_nonneg_left (pool_weight h hs su)
      (mul_nonneg (by norm_num : (0:ℚ) ≤ 795) (harm_nonneg u))
    have a2 := mul_le_mul_of_nonneg_right (show 795 * harmonic u ≤ reciprocal F from full_supply h a)
      (show (0:ℚ) ≤ ∑ p ∈ pool u, 1/(p:ℚ) from sum_nonneg (fun _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _)))
    linarith only [a1,a2,harm_nonneg u]
  unfold requiredMass
  refine t.trans (le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sum_nonneg (fun _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _)))))
  rw [mul_sum]
  apply sum_le_sum
  intro r hr
  rw [← mul_div_assoc,mul_one,reciprocal,div_eq_mul_inv,sum_mul]
  have incl : F ⊆ mandatory (expo (u^800)) (ns a.E (u^800)) (cut u) pin r := by
    unfold mandatory
    rw [cut,if_pos hr]
    exact subset_union_left
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _)))
  apply sum_le_sum
  intro m _
  rw [Nat.cast_mul,div_mul_eq_div_div,div_eq_mul_inv (1 / (m:ℚ))]

#print axioms bonus
end E1189.Wide
