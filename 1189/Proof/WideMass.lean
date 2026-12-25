import WideMassSum
import WideMassSteps
import WideMassPrefix
import WideWeighted
import SimpleHarm
noncomputable section
namespace E1189.Wide
open Finset Construct Construct.Data Chain
open scoped Classical
set_option exponentiation.threshold 5000
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
variable {u r w k s : ℕ}

set_option maxRecDepth 12000
open Chain.Digits
theorem band_weight (h : Huge u) (hs : 10000000000 ≤ s) (su : s^(2*s) ≤ u)
    (lo : 60 ≤ r) (hi : r ≤ 799) :
    983 * u^(r+1) ≤ 1000 * r * ∑ p ∈ band u r, u^(r+1)/p := by
  have base := exact_band_mass h hs su (r:=r) (by omega) (by omega)
  have rat : (1000000*(r+1)) * 983 ≤ 1000*r * 999999 := by
    have t : 983000000 ≤ 16999000*r := (show 983000000 ≤ 16999000*60 by decide).trans
      (Nat.mul_le_mul_left 16999000 lo)
    calc
      _ = 983000000*r + 983000000 := by ring
      _ ≤ 983000000*r + 16999000*r := Nat.add_le_add_left t _
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 1000000*(r+1) by omega)
  calc
    _ = 1000000*(r+1)*983*u^(r+1) := by ac_rfl
    _ ≤ 1000*r * (999999 * u^(r+1)) :=
      (Nat.mul_le_mul_right _ rat).trans_eq (Nat.mul_assoc _ _ _)
    _ ≤ _ := (Nat.mul_le_mul_left (1000*r) base).trans_eq (Nat.mul_left_comm _ _ _)

theorem baseline_strong (h : Huge u) (hs : 10000000000 ≤ s) (su : s^(2*s) ≤ u)
    (a : Choice u) : 720 * harmonic u ≤
    baseline (WideBase.expo (u^800)) (WideBase.ns a.E (u^800)) := by
  apply mass_sum h a
  intro r lo hi
  let W := fun p => reciprocal (prefixSet (WideBase.expo (u^800)) (WideBase.ns a.E (u^800)) p)
  apply band_transfer (W:=W) (Nat.pow_pos h.pos)
    (harm_nonneg u) (fun p hp => (mem_band.mp hp).1.pos) (band_weight h hs su lo hi)
  intro p hp
  obtain ⟨_,h1,h2⟩ := mem_band.mp hp
  have le := h2.trans (Nat.pow_le_pow_right h.pos (show r+1 ≤ 800 by omega))
  exact (mul_le_mul_of_nonneg_left (harmonic_band h r) (by norm_num : (0:ℚ) ≤ 995/1000)).trans
    (row_mass a le h1)

theorem harm_top (hk : k ≤ u^2400) : harmonic k ≤ 2400 * harmonic u := by
  apply (Simple.harmonic_mono hk).trans
  simpa only [show (↑(2399+1 : ℕ) : ℚ) = 2400 by norm_num] using Simple.harmonic_pow u 2399

#print axioms baseline_strong
end E1189.Wide
