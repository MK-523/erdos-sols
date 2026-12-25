import PackedLaneDigit
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Reading distinct powers in a sparse positional expansion. -/
namespace E1189.Packed
open Finset
set_option maxHeartbeats 1200000

theorem lane_bit (w X i j : ℕ) :
    (digit (2^w) X i).testBit j = (decide (j < w) && X.testBit (j+w*i)) := by
  rw [digit,←pow_mul,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]

theorem lane_and (w X Y i : ℕ) :
    digit (2^w) (X &&& Y) i = (digit (2^w) X i &&& digit (2^w) Y i) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [lane_bit,Nat.testBit_and]
  cases decide (j < w) <;> simp

theorem lane_ext {w X Y : ℕ} (hw : 0 < w)
    (e : ∀ i, digit (2^w) X i = digit (2^w) Y i) : X = Y := by
  apply Nat.eq_of_testBit_eq
  intro j
  have h := congrArg (fun a : ℕ => a.testBit (j % w)) (e (j/w))
  rwa [lane_bit,lane_bit,decide_eq_true (Nat.mod_lt _ hw),Bool.true_and,Bool.true_and,
    Nat.mod_add_div] at h

namespace Convolution
variable {α : Type} {S : Finset α} {f a : α → ℕ} {Q : ℕ}

def coeff (S : Finset α) (f a : α → ℕ) (j : ℕ) :=
  ∑ x ∈ S, if f x = j then a x else 0

theorem coeff_hit (u : Set.InjOn f ↑S) {x : α} (hx : x ∈ S) :
    coeff S f a (f x) = a x := by
  unfold coeff
  rw [sum_eq_single_of_mem x hx,if_pos rfl]
  intro y hy h
  exact if_neg (fun e => h (u hy hx e))

theorem coeff_miss {j : ℕ} (miss : ∀ x ∈ S, f x ≠ j) :
    coeff S f a j = 0 := by
  apply sum_eq_zero
  exact fun x hx => if_neg (miss x hx)

theorem sparse_digit (hQ : 1 < Q) (u : Set.InjOn f ↑S)
    (fit : ∀ x ∈ S, a x < Q) (j : ℕ) :
    digit Q (∑ x ∈ S, a x * Q^(f x)) j = coeff S f a j := by
  let M := (S.sup f) + j + 1
  have g (x : α) (hx : x ∈ S) : f x < M := by
    have : f x ≤ S.sup f := Finset.le_sup hx
    unfold M
    omega
  have bound (t : ℕ) (_ : t < M) : coeff S f a t < Q := by
    by_cases h : ∃ x ∈ S, f x = t
    · obtain ⟨x,hx,rfl⟩ := h
      rw [coeff_hit u hx]
      exact fit x hx
    push Not at h
    rw [coeff_miss h]
    omega
  suffices eq : (∑ x ∈ S, a x * Q^(f x)) =
      (∑ r ∈ range M, coeff S f a r * Q^r) by
    rw [eq,digit_sum hQ (show j < M by unfold M; omega) bound]
  simp only [coeff,sum_mul]
  rw [sum_comm (s := range M)]
  refine sum_congr rfl (fun x hx => ?_)
  rw [sum_eq_single_of_mem (f x) (mem_range.mpr (g x hx)),if_pos rfl]
  intro t _ h
  rw [if_neg (Ne.symm h),zero_mul]

theorem sparse_hit (hQ : 1 < Q) (u : Set.InjOn f ↑S)
    (fit : ∀ x ∈ S, a x < Q) {x : α} (hx : x ∈ S) :
    digit Q (∑ y ∈ S, a y * Q^(f y)) (f x) = a x :=
  (sparse_digit hQ u fit _).trans (coeff_hit u hx)

end Convolution
end E1189.Packed
