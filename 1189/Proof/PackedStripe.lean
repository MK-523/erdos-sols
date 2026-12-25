import Exact

/-! Closed arithmetic expressions for periodic binary stripes. -/
namespace E1189.Packed
set_option maxHeartbeats 800000

def stripe (N b s r : ℕ) : ℕ :=
  (2^(s*b*N) - 1) / (2^(s*b) - 1) * ((2^s-1)*2^(s*r))

theorem stripe_geometric {d : ℕ} (hd : 0 < d) (N : ℕ) :
    ((2^(d*N)-1)/(2^d-1)) * (2^d-1) + 1 = 2^(d*N) := by
  have dp : 0 < 2^d-1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow hd.ne')
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ,pow_add]
    let q := (2^(d*N)-1)/(2^d-1)
    have hh : (2^d*q+1)*(2^d-1) + 1 = 2^(d*N)*2^d := by
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.add_assoc,Nat.sub_add_cancel (by omega)]
      rw [←Nat.mul_succ]
      exact (congrArg (2^d * ·) ih).trans (Nat.mul_comm _ _)
    rw [Nat.div_eq_of_eq_mul_left dp (show 2^(d*N)*2^d-1 = (2^d*q+1)*(2^d-1) by omega)]
    exact hh

theorem stripe_step (N b s r : ℕ) (hs : 0 < s) (hb : 0 < b) :
    stripe (N+1) b s r = 2^(s*b)*stripe N b s r + ((2^s-1)*2^(s*r)) := by
  have hd := Nat.mul_pos hs hb
  have dp : 0 < 2^(s*b)-1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow hd.ne')
  let q := (2^(s*b*N)-1)/(2^(s*b)-1)
  have e : 2^(s*b*(N+1))-1 = (2^(s*b)*q+1)*(2^(s*b)-1) := by
    rw [Nat.mul_succ,pow_add,Nat.mul_comm (2^(s*b*N)),←stripe_geometric hd N]
    change 2^(s*b)*(q*(2^(s*b)-1)+1)-1 = _
    rw [Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    omega
  unfold stripe
  rw [Nat.div_eq_of_eq_mul_left dp e,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]

theorem stripe_small {b s r : ℕ} (hr : r < b) :
    (2^s-1)*2^(s*r) < 2^(s*b) := by
  have h := Nat.two_pow_pos s
  have e : s*(r+1) ≤ s*b := Nat.mul_le_mul_left s hr
  refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (show 2^s-1 < 2^s by omega)
    (Nat.two_pow_pos (s*r))) ?_
  rw [←pow_add,Nat.add_comm s]
  exact Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_succ] at e; exact e)

theorem stripe_low {s r t : ℕ} (hs : 0 < s) :
    ((2^s-1)*2^(s*r)).testBit t = true ↔ t/s = r := by
  rw [Nat.testBit_mul_two_pow,Nat.testBit_two_pow_sub_one,Bool.and_eq_true,
    decide_eq_true_eq,decide_eq_true_eq]
  rw [Nat.mul_comm s r]
  constructor
  · rintro ⟨l,h⟩
    exact Nat.div_eq_of_lt_le l (by rw [Nat.succ_mul]; omega)
  intro eq
  have l := (Nat.le_div_iff_mul_le hs).mp eq.ge
  have u := (Nat.div_lt_iff_lt_mul hs).mp (show t/s < r+1 by omega)
  rw [Nat.succ_mul] at u
  omega

theorem stripe_spec {N b s r t : ℕ} (hs : 0 < s) (hb : 0 < b) (hr : r < b) (ht : t < N) :
    (stripe N b s r).testBit t = true ↔ t / s % b = r := by
  induction N generalizing t with
  | zero => omega
  | succ N ih =>
    rw [stripe_step N b s r hs hb,Nat.testBit_two_pow_mul_add _ (stripe_small hr)]
    split
    · next h =>
      have q : t / s < b := (Nat.div_lt_iff_lt_mul hs).mpr (by rw [Nat.mul_comm]; exact h)
      rw [Nat.mod_eq_of_lt q]
      exact stripe_low hs
    next h =>
    have pos := Nat.mul_pos hs hb
    rw [ih (show t - s*b < N by omega)]
    have e := Nat.add_mul_div_left (t-s*b) b hs
    rw [Nat.sub_add_cancel (by omega : s*b ≤ t)] at e
    rw [e,Nat.add_mod_right]

#print axioms stripe_spec
end E1189.Packed
