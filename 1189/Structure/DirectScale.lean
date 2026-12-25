import DirectPeriods
import SparseLimit
namespace E1189.Direct
open Finset Real Filter Topology Envelope
set_option maxHeartbeats 1200000

private theorem sixteen {k m : ℕ} {r : ℝ} (hk : k^16 ≤ m)
    (hr : 0 ≤ r) (he : r^8 = (m:ℝ)) : (k:ℝ) ≤ √r := by
  apply Real.le_sqrt_of_sq_le
  by_contra! v
  have c := pow_lt_pow_left₀ v hr (by decide : 8 ≠ 0)
  rw [he,← pow_mul] at c
  exact c.not_ge (by exact_mod_cast hk)

lemma root_bound (n : ℕ) : (root n:ℝ) ≤ √(roundedRadius n) := by
  have nv : 0 ≤ roundedRadius n := by unfold roundedRadius root8; positivity
  have hw : (roundedRadius n)^8 = (threshold n:ℝ) := by
    rw [rounded_power]
    unfold threshold
    push_cast
    norm_num
  exact sixteen ((root_iff _ _).mp le_rfl) nv hw

theorem accessible_size (n : ℕ) :
    (codes n).card ≤ ((n+2)^2 + 1)^(2 * (⌈√(roundedRadius n)⌉₊+1)) := by
  apply (size n).trans
  have u := (root_bound n).trans (Nat.le_ceil _)
  have h : root n ≤ ⌈√(roundedRadius n)⌉₊ := Nat.cast_le.mp u
  apply Nat.pow_le_pow_right (by omega)
  unfold budget
  omega
#print axioms accessible_size
end E1189.Direct
