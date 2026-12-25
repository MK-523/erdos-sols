import PackedTuple
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Base conversion lemmas for packed integer expressions. -/

namespace E1189.Packed
open Finset
set_option maxHeartbeats 600000

theorem pack_sum_lt {N Q : ℕ} {f : ℕ → ℕ} (_hQ : 1 < Q)
    (fit : ∀ j < N, f j < Q) :
    (∑ j ∈ range N, f j * Q^j) < Q^N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, pow_succ']
    have A := ih fun j hj => fit j (by omega)
    have B := Nat.mul_le_mul_right (Q^N) (fit N (by omega))
    rw [Nat.succ_mul] at B
    omega

theorem digit_mod_pack {Q X i N : ℕ} (hi : i < N) :
    digit Q (X % Q^N) i = digit Q X i := by
  have dvd : Q^i * Q ∣ Q^N := by rw [← pow_succ]; exact Nat.pow_dvd_pow Q hi
  unfold digit
  rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ dvd, Nat.mod_mul_right_div_self]

theorem digit_sum {N Q i : ℕ} {f : ℕ → ℕ} (hQ : 1 < Q) (hi : i < N)
    (fit : ∀ j < N, f j < Q) :
    digit Q (∑ j ∈ range N, f j * Q^j) i = f i := by
  induction N with
  | zero => omega
  | succ N ih =>
    have H : ∀ j < N, f j < Q := fun j hj => fit j (by omega)
    have L := pack_sum_lt hQ H
    rw [sum_range_succ]
    by_cases ht : i < N
    · rw [← digit_mod_pack ht, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt L]
      exact ih ht H
    have e : i = N := by omega
    subst i
    rw [digit, Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega : 0 < Q)),
      Nat.div_eq_of_lt L, zero_add, Nat.mod_eq_of_lt (fit N (by omega))]

theorem sum_digit_mod {N Q X : ℕ} (_hQ : 1 < Q) :
    (∑ j ∈ range N, digit Q X j * Q^j) = X % Q^N := by
  have E : (∑ j ∈ range N, digit Q X j * Q^j) + Q^N * (X / Q^N) = X := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, add_assoc, digit, pow_succ, ← Nat.div_div_eq_div_mul,
        Nat.mul_comm (X / Q^N % Q), Nat.mul_assoc, ← Nat.mul_add, Nat.mod_add_div]
      exact ih
  exact Nat.add_right_cancel (E.trans (Nat.mod_add_div X (Q^N)).symm)

theorem sum_digit {N Q X : ℕ} (hQ : 1 < Q) (hx : X < Q^N) :
    (∑ j ∈ range N, digit Q X j * Q^j) = X := by
  rw [sum_digit_mod hQ, Nat.mod_eq_of_lt hx]

theorem geo_sum {N Q : ℕ} (hQ : 1 < Q) :
    (Q^N - 1)/(Q - 1) = ∑ j ∈ range N, Q^j := by
  have E : (∑ j ∈ range N, Q^j) * (Q-1) + 1 = Q^N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, Nat.add_mul, Nat.mul_sub (Q^N) Q 1, Nat.mul_one, pow_succ]
      have := Nat.mul_le_mul_left (Q^N) (show 1 ≤ Q by omega)
      rw [Nat.mul_one] at this
      omega
  exact Nat.div_eq_of_eq_mul_left (by omega) (by omega)

#print axioms digit_sum
#print axioms sum_digit
#print axioms geo_sum

end E1189.Packed
