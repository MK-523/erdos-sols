import WidePools
noncomputable section
namespace E1189.Wide
open Finset Construct Construct.Data Chain
open scoped Classical
set_option exponentiation.threshold 5000
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
variable {u r w k s : ℕ}


def points (r : ℕ) := 999998000 / (r+1)

set_option maxRecDepth 12000 in
theorem total_score : (∑ r ∈ indices, points r) = 396912560 := by decide +kernel

theorem high_score (hr : r ∈ indices) : points r ≤ 1246000 := by
  have hl := (mem_Ico.mp hr).1
  exact (Nat.div_le_div_left (Nat.succ_le_succ hl) (by decide)).trans (by decide)

theorem outside_score (i : Fin 17) :
    368000000 ≤ ∑ r ∈ indices with groupIx r ≠ i, points r := by
  let A := indices.filter fun r => groupIx r = i
  have sub : A ⊆ Ico (802+23*i.val) (802+23*i.val+23) := by
    intro r hr
    obtain ⟨hi,eq⟩ := mem_filter.mp hr
    have lv := group_index hi
    rw [eq] at lv
    have := (mem_Ico.mp hi).1
    apply mem_Ico.mpr
    omega
  have est : A.card ≤ 23 := by
    simpa only [Nat.card_Ico,Nat.add_sub_cancel_left] using card_le_card sub
  have b : (∑ r ∈ A, points r) ≤ 23 * 1246000 := by
    have m := sum_le_card_nsmul A points 1246000 (fun r hr => high_score (mem_filter.mp hr).1)
    rw [smul_eq_mul] at m
    exact m.trans (Nat.mul_le_mul_right _ est)
  have e := sum_filter_add_sum_filter_not indices (fun r => groupIx r = i) points
  rw [total_score] at e
  unfold A at b
  change (∑ r ∈ indices with groupIx r = i, points r) +
    (∑ r ∈ indices with groupIx r ≠ i, points r) = 396912560 at e
  omega

theorem band_budget (h : Huge u) (hs : 10000000000 ≤ s) (su : s^(2*s) ≤ u)
    (hr : r ∈ indices) :
    points r * u^1200 ≤ 2000000000 * ∑ p ∈ band u r, cap u p := by
  obtain ⟨lo,hi⟩ := mem_Ico.mp hr
  have bound := exact_cap h hs su (r:=r) (by omega) (by omega)
  have cost := Nat.mul_le_mul_left 1000 bound
  have m := Nat.mul_le_mul_right (u^1200) (Nat.div_mul_le_self 999998000 (r+1))
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos r)
  calc
    _ = 999998000 / (r+1) * (r+1) * u^1200 := by unfold points; ac_rfl
    _ ≤ 999998000 * u^1200 := m
    _ ≤ _ := by
      rw [← Nat.mul_assoc 1000,← Nat.mul_assoc 1000,← Nat.mul_assoc 1000] at cost
      rw [Nat.mul_left_comm (r+1),← Nat.mul_assoc 2000000000]
      exact cost
#print axioms total_score
#print axioms band_budget
end E1189.Wide
