import PureDef
import PureVal
import PackedLaneDigit
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
namespace E1189.Pure
open Finset

/-- At base 2^(m+1) the binomial expansion has no carries. -/
theorem binomial_digit {m j : ℕ} (hj : j ≤ m) :
    let Q := 2^(m+1)
    (Q+1)^m / Q^j % Q = m.choose j := by
  let Q := 2^(m+1)
  have fit (i : ℕ) (_ : i < m+1) : m.choose i < Q :=
    (Nat.choose_le_two_pow m i).trans_lt
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self m))
  have e : (Q+1)^m = ∑ i ∈ range (m+1), m.choose i * Q^i := by
    rw [add_pow]
    refine sum_congr rfl fun i _ => ?_
    rw [one_pow,mul_one,Nat.cast_id,Nat.mul_comm]
  change Packed.digit Q ((Q+1)^m) j = m.choose j
  rw [e]
  exact Packed.digit_sum (f:=m.choose) (Nat.one_lt_two_pow (Nat.succ_ne_zero _)) (by omega) fit

private theorem pop_shift (n : ℕ) : pop (n+n) = pop n := by
  by_cases h : n = 0
  · simp [h]
  rw [←two_mul,pop,Nat.digits_base_mul (by decide) (Nat.pos_of_ne_zero h)]
  simp [pop]

/-- Specialize Kummer's identity to the central binomial coefficient. -/
theorem pop_central (n : ℕ) : padicValNat 2 ((n+n).choose n) = pop n := by
  have e := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p:=2) (n:=n) (k:=n)
  change (2-1) * padicValNat 2 ((n+n).choose n) = pop n + pop n - pop (n+n) at e
  rw [pop_shift,Nat.add_sub_cancel,show 2-1=(1:ℕ) by decide,one_mul] at e
  exact e

theorem ar_central {f : ℕ → ℕ} (hf : Arith f) :
    Arith (fun k => (f k + f k).choose (f k)) := by
  have hm := Arith.add hf hf
  have hQ := Arith.pow (Arith.lit 2) (Arith.add hm (Arith.lit 1))
  have z := Arith.mod (Arith.div (Arith.pow (Arith.add hQ (Arith.lit 1)) hm)
    (Arith.pow hQ hf)) hQ
  have eq (n : ℕ) :
      (2^(n+n+1)+1)^(n+n) / (2^(n+n+1))^n % 2^(n+n+1) = (n+n).choose n :=
    binomial_digit (Nat.le_add_right n n)
  simpa only [eq] using z

theorem ar_pop {f : ℕ → ℕ} (hf : Arith f) : Arith (fun k => pop (f k)) := by
  simpa only [pop_central] using ar_val (ar_central hf)

#print axioms ar_pop
end E1189.Pure
