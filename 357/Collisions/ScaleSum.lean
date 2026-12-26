import CollisionCount
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Credit357
open Finset

/-- Each dyadic interval of indices contributes at least `L * L`.
The denominator bound is required only on the intervals used. -/
theorem dyadic_sum_bins {L K s : ℕ} (a : ℕ → ℕ)
    (hd : ∀ j < s, 2^j ∣ L)
    (ha : ∀ j < s, ∀ i, 2^j * L ≤ i → i < 2^(j+1) * L →
      0 < a i ∧ a i ≤ K * (2^(j+1) * L)) :
    s * L * L ≤ ∑ i ∈ range (2^s * L), min (i+1) (2*K*L*L / a i) := by
  induction s with
  | zero => simp
  | succ j ih =>
    have first := ih (fun r hr => hd r (Nat.lt_succ_of_lt hr))
      (fun r hr => ha r (Nat.lt_succ_of_lt hr))
    have dv := hd j (Nat.lt_succ_self j)
    have split : 2^(j+1) * L = 2^j * L + 2^j * L := by
      rw [Nat.pow_succ, Nat.mul_two, Nat.add_mul]
    rw [split, sum_range_add, Nat.succ_mul, Nat.add_mul]
    refine Nat.add_le_add first ?_
    calc
      L * L = ∑ _i ∈ range (2^j * L), L / 2^j := by
        rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_id,
          Nat.mul_right_comm, Nat.mul_div_cancel' dv]
      _ ≤ _ := by
        apply sum_le_sum
        intro r hr
        have lt : 2^j * L + r < 2^(j+1) * L := by
          rw [split]
          exact Nat.add_lt_add_left (mem_range.mp hr) _
        obtain ⟨pos, bound⟩ := ha j (Nat.lt_succ_self j) _
          (Nat.le_add_right _ r) lt
        refine le_min ?_ ((Nat.le_div_iff_mul_le pos).mpr ?_)
        · have h := Nat.le_mul_of_pos_left L (Nat.pow_pos (n := j) (show 0 < 2 by decide))
          exact (Nat.div_le_self L (2^j)).trans (h.trans (by omega))
        · refine (Nat.mul_le_mul_left (L / 2^j) bound).trans ?_
          rw [Nat.pow_succ]
          calc
            L / 2^j * (K * (2^j * 2 * L)) =
                2 * K * (L / 2^j * 2^j) * L := by ac_rfl
            _ ≤ 2 * K * L * L := by rw [Nat.div_mul_cancel dv]

private lemma scale_at {K L h t i x : ℕ} (pos : 0 < x) (first : t ≤ i+1)
    (bound : x ≤ K * (h*L)) (weight : t*h ≤ 2*L) :
    t ≤ min (i+1) (2*K*L*L / x) := by
  refine le_min first ((Nat.le_div_iff_mul_le pos).mpr ?_)
  calc
    t*x ≤ t * (K * (h*L)) := Nat.mul_le_mul_left t bound
    _ = (t*h) * (K*L) := by ac_rfl
    _ ≤ (2*L) * (K*L) := Nat.mul_le_mul_right _ weight
    _ = 2*K*L*L := by ac_rfl

/-- Without divisibility, write `L = d*k + r`. The first `r*L` positions
give at least `k+1` each, and the rest give at least `k` each. -/
theorem scale_bin {L K d : ℕ} (a : ℕ → ℕ) (pd : 0 < d) (dl : d ≤ L)
    (ha : ∀ i, d*L ≤ i → i < d*L + d*L → 0 < a i ∧ a i ≤ K * (i+1)) :
    L*L ≤ ∑ i ∈ range (d*L), min (d*L+i+1) (2*K*L*L / a (d*L+i)) := by
  let k := L / d
  let r := L % d
  have pk : 0 < k := Nat.div_pos dl pd
  have kl : k ≤ L := Nat.div_le_self _ _
  have rd : r < d := Nat.mod_lt _ pd
  have decomp : d*k+r = L := Nat.div_add_mod L d
  have ld : L ≤ d*L := Nat.le_mul_of_pos_left _ pd
  have high : (k+1)*(d+r) ≤ 2*L := by
    have extra := Nat.le_mul_of_pos_right (d-r) pk
    rw [Nat.sub_mul] at extra
    rw [Nat.mul_comm, Nat.mul_succ, Nat.add_mul]
    omega
  have low : k*(2*d) ≤ 2*L := by
    rw [Nat.mul_left_comm, Nat.mul_comm k d]
    omega
  have split : d*L = r*L + (d-r)*L := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' rd.le]
  have cost : L*L = r*L*(k+1) + (d-r)*L*k := by
    calc
      L*L = (d*k+r)*L := by rw [decomp]
      _ = d*L*k + r*L := by rw [Nat.add_mul, Nat.mul_right_comm d k L]
      _ = _ := by
        rw [split, Nat.add_mul, Nat.mul_succ]
        omega
  rw [cost, show range (d*L) = range (r*L + (d-r)*L) from congrArg range split,
    sum_range_add]
  apply Nat.add_le_add
  · calc
      r*L*(k+1) = ∑ _i ∈ range (r*L), (k+1) := by
        rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_id]
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        have u := mem_range.mp hi
        obtain ⟨pos, bound⟩ := ha (d*L+i) (by omega) (by omega)
        exact scale_at pos (by omega) (bound.trans (Nat.mul_le_mul_left K
          (show d*L+i+1 ≤ (d+r)*L by rw [Nat.add_mul]; omega))) high
  · calc
      (d-r)*L*k = ∑ _i ∈ range ((d-r)*L), k := by
        rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_id]
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        have u := mem_range.mp hi
        obtain ⟨pos, bound⟩ := ha (d*L+(r*L+i)) (by omega) (by omega)
        exact scale_at pos (by omega) (bound.trans (Nat.mul_le_mul_left K
          (show d*L+(r*L+i)+1 ≤ 2*d*L by rw [Nat.mul_assoc]; omega))) low

/-- Pointwise control only needs the largest bin parameter to be at most `L`. -/
theorem dyadic_sum_of_le {L K s : ℕ} (a : ℕ → ℕ) (hd : 2^(s-1) ≤ L)
    (ha : ∀ i < 2^s * L, 0 < a i ∧ a i ≤ K * (i+1)) :
    s * L * L ≤ ∑ i ∈ range (2^s * L), min (i+1) (2*K*L*L / a i) := by
  induction s with
  | zero => simp
  | succ j ih =>
    have bound : 2^j ≤ L := hd
    have split : 2^(j+1) * L = 2^j * L + 2^j * L := by
      rw [Nat.pow_succ, Nat.mul_two, Nat.add_mul]
    rw [split] at ha
    rw [split, sum_range_add, Nat.succ_mul, Nat.add_mul]
    apply Nat.add_le_add
    · exact ih ((Nat.pow_le_pow_right (by decide) (Nat.sub_le j 1)).trans bound)
        (fun i hi => ha i (by omega))
    · exact scale_bin a (Nat.pow_pos (by decide)) bound (fun i _ hi => ha i hi)

/-- The divisibility hypothesis implies the size condition. -/
theorem dyadic_sum {L K s : ℕ} (a : ℕ → ℕ) (_hK : 0 < K) (_hL : 0 < L)
    (hd : 2^s ∣ L)
    (ha : ∀ i < 2^s * L, 0 < a i ∧ a i ≤ K * (i+1)) :
    s * L * L ≤ ∑ i ∈ range (2^s * L), min (i+1) (2*K*L*L / a i) := by
  exact dyadic_sum_of_le a ((Nat.pow_le_pow_right (by decide) (Nat.sub_le s 1)).trans
    (Nat.le_of_dvd _hL hd)) ha

#print axioms dyadic_sum_bins
#print axioms scale_bin
#print axioms dyadic_sum_of_le
#print axioms dyadic_sum
end Credit357
