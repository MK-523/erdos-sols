import PackedLaneDigit

/-! Closed expressions for words whose lanes read coordinates or decreasing powers. -/
namespace E1189.Packed
open Finset
set_option maxHeartbeats 1000000

/-- Replicate each of the `b` base-`Q^s` digits of Y into `s` adjacent base-Q
lanes, repeat the block, then truncate to the requested length. -/
def laneCycle (N Q s b Y : ℕ) : ℕ :=
  let R := Q^s
  ((Q^s-1)/(Q-1) * Y * (((R^b)^N-1)/(R^b-1))) % Q^N

theorem digit_block {Q X s : ℕ} (hs : 0 < s) (i : ℕ) :
    digit Q X i = digit Q (digit (Q^s) X (i/s)) (i%s) := by
  change _ = digit Q (X / (Q^s)^(i/s) % Q^s) _
  rw [digit_mod_pack (Nat.mod_lt _ hs),digit,digit,Nat.div_div_eq_div_mul,
    ← pow_mul, ← pow_add, Nat.div_add_mod]

theorem cycle_one {Q N c i : ℕ} (hQ : 1 < Q) (hc : c < Q) (hi : i < N) :
    digit Q (c * ((Q^N-1)/(Q-1))) i = c := by
  rw [geo_sum hQ, mul_sum]
  exact digit_sum (f := fun _ => c) hQ hi fun _ _ => hc

theorem laneCycle_spec {N Q s b i : ℕ} {f : ℕ → ℕ} (hs : 0 < s) (hb : 0 < b)
    (hQ : 1 < Q) (fit : ∀ j < b, f j < Q) (hi : i < N) :
    digit Q (laneCycle N Q s b (∑ j ∈ range b, f j * (Q^s)^j)) i = f (i/s%b) := by
  let C := (Q^s-1)/(Q-1)
  have hR : 1 < Q^s := Nat.one_lt_pow hs.ne' hQ
  have fit' : ∀ j < b, C * f j < Q^s := by
    intro j hj
    unfold C
    rw [geo_sum hQ, Nat.mul_comm, mul_sum]
    exact pack_sum_lt (f := fun _ => f j) hQ fun _ _ => fit j hj
  have lt := pack_sum_lt hR fit'
  have hN : i / s / b < N :=
    lt_of_le_of_lt (le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _)) hi
  unfold laneCycle
  dsimp only
  rw [digit_mod_pack hi,digit_block hs,digit_block (Q := Q^s) hb,mul_sum]
  simp_rw [← Nat.mul_assoc]
  rw [cycle_one (Nat.one_lt_pow hb.ne' hR) lt hN,
    digit_sum (f := fun j => C * f j) hR (Nat.mod_lt _ hb) fit',
    Nat.mul_comm C, cycle_one hQ (fit _ (Nat.mod_lt _ hb)) (Nat.mod_lt _ hs)]

def rising (R b : ℕ) : ℕ := (b * R^b - R * ((R^b-1)/(R-1))) / (R-1)

theorem rising_sum {R b : ℕ} (hR : 1 < R) :
    rising R b = ∑ j ∈ range b, j * R^j := by
  have E : (∑ j ∈ range b, j * R^j) * (R-1) + R * (∑ j ∈ range b, R^j) = b * R^b := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [sum_range_succ, sum_range_succ, Nat.add_mul, Nat.mul_add,
        Nat.mul_sub (b*R^b) R 1, Nat.mul_one, pow_succ, Nat.succ_mul,
        ← Nat.mul_assoc b (R^b) R, Nat.mul_comm R (R^b)]
      have h := Nat.mul_le_mul_left (b*R^b) (show 1 ≤ R by omega)
      rw [Nat.mul_one] at h
      omega
  rw [rising, geo_sum hR]
  exact Nat.div_eq_of_eq_mul_left (by omega) (by omega)

/-- The second quotient corrects the case R = B, which is possible only at b = 1. -/
def falling (R b B : ℕ) : ℕ := (R^b-B^b)/(R-B) + 1/(R-B+1)

theorem falling_sum {R b B : ℕ} (hR : 1 < R) (hb : 0 < b) (fit : B^b ≤ R) :
    falling R b B = ∑ j ∈ range b, B^(b-1-j) * R^j := by
  have le := (Nat.le_pow hb).trans fit
  rcases lt_or_eq_of_le le with lt | eq
  · have E (n : ℕ) : (∑ j ∈ range n, B^(n-1-j) * R^j) * (R-B) + B^n = R^n := by
      induction n with
      | zero => simp
      | succ n ih =>
        have shift : (∑ j ∈ range n, B^(n+1-1-(j+1)) * R^(j+1)) =
            R * ∑ j ∈ range n, B^(n-1-j) * R^j := by
          rw [mul_sum]
          refine sum_congr rfl fun j hj => ?_
          rw [show n+1-1-(j+1) = n-1-j by omega, pow_succ]
          ring
        rw [sum_range_succ',shift,Nat.add_sub_cancel,Nat.sub_zero,pow_zero,Nat.mul_one,
          Nat.add_mul,Nat.mul_assoc, Nat.mul_sub (B^n), pow_succ B, pow_succ' R]
        have K := congrArg (R * ·) ih
        rw [Nat.mul_add, Nat.mul_comm R (B^n)] at K
        have L := Nat.mul_le_mul_left (B^n) le
        omega
    have L := E b
    rw [falling,Nat.div_eq_of_lt (show 1 < R-B+1 by omega),Nat.add_zero]
    exact Nat.div_eq_of_eq_mul_left (by omega) (by omega)
  · subst B
    have : b = 1 := by
      have h : R^b ≤ R^1 := by simpa using fit
      have := (Nat.pow_le_pow_iff_right hR).mp h
      omega
    subst b
    simp [falling]

def ladder (N w s b : ℕ) : ℕ := laneCycle N (2^w) s b (rising ((2^w)^s) b)

def ladderPow (N w s b B : ℕ) : ℕ := laneCycle N (2^w) s b (falling ((2^w)^s) b B)

theorem ladder_spec {N w s b i : ℕ} (hs : 0 < s) (hb : 0 < b) (hw : 0 < w)
    (fit : b ≤ 2^w) (hi : i < N) :
    digit (2^w) (ladder N w s b) i = i/s%b := by
  have hQ := Nat.one_lt_two_pow hw.ne'
  rw [ladder,rising_sum (Nat.one_lt_pow hs.ne' hQ)]
  exact laneCycle_spec (f := id) hs hb hQ (fun _ hj => hj.trans_le fit) hi

theorem ladderPow_spec {N w s b B i : ℕ} (hs : 0 < s) (hb : 0 < b) (hw : 0 < w)
    (hB : 0 < B) (fit : B^b ≤ 2^w) (hi : i < N) :
    digit (2^w) (ladderPow N w s b B) i = B^(b-1-i/s%b) := by
  have hQ := Nat.one_lt_two_pow hw.ne'
  rw [ladderPow,falling_sum (Nat.one_lt_pow hs.ne' hQ) hb (fit.trans (Nat.le_pow hs))]
  apply laneCycle_spec (f := fun j => B^(b-1-j)) hs hb hQ _ hi
  intro j hj
  by_cases eq : B = 1
  · subst B
    simpa using hQ
  exact (Nat.pow_lt_pow_right (by omega : 1 < B) (show b-1-j < b by omega)).trans_le fit

theorem ladder_lt (N w s b : ℕ) : ladder N w s b < (2^w)^N :=
  Nat.mod_lt _ (Nat.pow_pos (Nat.two_pow_pos w))

theorem ladderPow_lt (N w s b B : ℕ) : ladderPow N w s b B < (2^w)^N :=
  Nat.mod_lt _ (Nat.pow_pos (Nat.two_pow_pos w))

#print axioms ladder_spec
#print axioms ladderPow_spec
end E1189.Packed
