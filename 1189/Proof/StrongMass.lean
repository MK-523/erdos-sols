import SimpleMassBand
import SimpleMassSteps
import SimpleMassPrefix
import SimpleMassSum
import SimpleHarm
import Weighted
noncomputable section
namespace E1189.Simple
open Finset Construct Construct.Data Chain
open scoped Classical
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {u r w k : ℕ}

open Chain.Digits

theorem baseline_strong (h : Huge u) (a : Choice u) :
    30 * harmonic u ≤ baseline (SimpleBase.expo (u^46)) (SimpleBase.ns a.E (u^46)) := by
  apply mass_sum h a
  intro r lo hi
  let W := fun p => reciprocal (prefixSet (SimpleBase.expo (u^46)) (SimpleBase.ns a.E (u^46)) p)
  apply band_transfer (W:=W) (Nat.pow_pos h.pos)
    (harmonic_nonneg u) (fun p hp => (mem_band.mp hp).1.pos) (band_weight h lo hi)
  intro p hp
  obtain ⟨_,h1,h2⟩ := mem_band.mp hp
  have le := h2.trans (Nat.pow_le_pow_right h.pos (show r+1 ≤ 46 by omega))
  exact (mul_le_mul_of_nonneg_left (harmonic_band h r) (by norm_num : (0:ℚ) ≤ 95/100)).trans
    (row_mass a le h1)

theorem baseline_fraction (h : Huge u) (a : Choice u) (hk : k ≤ u^200) :
    3/20 * harmonic k ≤ baseline (SimpleBase.expo (u^46)) (SimpleBase.ns a.E (u^46)) := by
  linarith only [baseline_strong h a,harmonic_bound hk]

#print axioms baseline_fraction
end E1189.Simple
