import PackedBlocks
import PackedTuple

/-! Pointwise equality, addition, and truncation of packed unsigned integers. -/
namespace E1189.Packed
set_option maxHeartbeats 1200000
variable {N w X Y i j u r : ℕ}

theorem laneBit (w X i j : ℕ) :
    (digit (2^w) X i).testBit j = (decide (j<w) && X.testBit (i*w+j)) := by
  rw [digit,←pow_mul,Nat.mul_comm w i,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,
    Nat.add_comm j]

def equalLane (N w X Y : ℕ) := rev (N*w) (anyBit N w (X ^^^ Y))

theorem equalLane_spec (hw : 0 < w) (hi : i < N) :
    (equalLane N w X Y).testBit (edge w i) = true ↔ digit (2^w) X i = digit (2^w) Y i := by
  rw [equalLane,rev_spec (edge_lt hw hi),edge,anyBit_spec hw hi]
  simp only [bxor_spec,not_exists,not_and,not_not]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [laneBit,laneBit]
    by_cases hj : j < w
    · rw [h j hj]
    simp [hj]
  intro e j hj
  have a := congrArg (fun a : ℕ => a.testBit j) e
  simpa only [laneBit,decide_eq_true hj,Bool.true_and] using a

theorem sumLane_spec (h : ∀ i < N, digit (2^w) X i + digit (2^w) Y i < 2^w) (hi : i < N) :
    digit (2^w) (X+Y) i = digit (2^w) X i + digit (2^w) Y i := by
  have div (j : ℕ) (hj : j ≤ N) :
      (X+Y)/(2^w)^j = X/(2^w)^j + Y/(2^w)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,
        ih (by omega)]
      exact Nat.add_div_eq_of_add_mod_lt (h j hj)
  rw [digit,div i hi.le,Nat.add_mod]
  exact Nat.mod_eq_of_lt (h i hi)

/-- A repeated low-bit mask, truncated at the end of the last lane. -/
def maskLane (N w r : ℕ) := stripe N w 1 0 * (2^r-1)

theorem maskLane_bit (hr : r ≤ w) (hi : i < N) (hj : j < w) :
    (maskLane N w r).testBit (i*w+j) = decide (j<r) := by
  have hw : 0 < w := by omega
  have small : 2^r-1 < 2^w :=
    (Nat.sub_lt (Nat.two_pow_pos _) (by decide)).trans_le
      (Nat.pow_le_pow_right (by decide) hr)
  induction N generalizing i with
  | zero => omega
  | succ N ih =>
    rw [maskLane,stripe_step N w 1 0 (by decide : 0 < 1) hw]
    simp only [Nat.one_mul,Nat.mul_zero,pow_zero,pow_one,show 2-1 = (1:ℕ) by decide,
      Nat.mul_one,Nat.add_mul,Nat.mul_assoc]
    rw [Nat.testBit_two_pow_mul_add _ small]
    cases i with
    | zero => simp [hj,Nat.testBit_two_pow_sub_one]
    | succ i =>
      rw [Nat.succ_mul,Nat.add_assoc]
      have h : ¬ i*w+(w+j) < w := by omega
      rw [if_neg h,show i*w+(w+j)-w = i*w+j by omega]
      exact ih (by omega)

def cropLane (N w u r X : ℕ) := (X / 2^u) &&& maskLane N w r

theorem cropLane_spec (h : u+r ≤ w) (hi : i < N) :
    digit (2^w) (cropLane N w u r X) i = digit (2^w) X i / 2^u % 2^r := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [laneBit,cropLane,Nat.testBit_and,Nat.testBit_div_two_pow,Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow,laneBit]
  by_cases hj : j < w
  · rw [maskLane_bit (by omega : r ≤ w) hi hj,decide_eq_true hj,Bool.true_and]
    by_cases h' : j < r
    · simp only [decide_eq_true h',decide_eq_true (by omega : j+u < w),Bool.and_true,
        Bool.true_and,Nat.add_assoc]
    simp [h']
  simp [hj,show ¬ j < r by omega]

#print axioms equalLane_spec
#print axioms sumLane_spec
#print axioms cropLane_spec
end E1189.Packed
