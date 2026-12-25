import FixedDefs
import PackedLaneDigit

/-! Recover the threshold by summing selected endpoint bits modulo a Mersenne number. -/
namespace E1189.Packed.Fixed
open Finset

def readout (B S V : ℕ) :=
  B - ((((V &&& marker B S) &&& ones (B*S)) / 2^(S-1)) % (2^S-1))

theorem countStripe_spec {S : ℕ} (hs : 0 < S) (L t : ℕ) :
    (stripe L S 1 (S-1)).testBit t = true ↔ t/S < L ∧ t%S = S-1 := by
  induction L generalizing t with
  | zero => simp [stripe]
  | succ L ih =>
    rw [stripe_step _ _ _ _ Nat.one_pos hs, Nat.testBit_two_pow_mul_add _ (stripe_small
      (show S-1 < S by omega)),one_mul]
    split
    · next h =>
      rw [stripe_low Nat.one_pos, Nat.div_one, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
      omega
    next h =>
      have e := Nat.add_div_right (t-S) hs
      have g := Nat.add_mod_right (t-S) S
      rw [Nat.sub_add_cancel (by omega : S ≤ t)] at e g
      rw [ih,e,g]
      omega

theorem countStripe_val {S L : ℕ} (hs : 0 < S) (h : L < 2^S-1) :
    stripe L S 1 (S-1) / 2^(S-1) % (2^S-1) = L := by
  have le : 1 < 2^S := Nat.one_lt_two_pow hs.ne'
  have C : 2^S ≡ 1 [MOD 2^S-1] :=
    ((Nat.modEq_iff_dvd' le.le).mpr (dvd_refl _)).symm
  have M (n : ℕ) : (∑ j ∈ range n, (2^S)^j) ≡ n [MOD 2^S-1] := by
    induction n with
    | zero => simp [Nat.ModEq]
    | succ n ih =>
      rw [sum_range_succ]
      exact ih.add (by simpa using C.pow n)
  rw [stripe,one_mul,one_mul,show 2^1-1 = 1 by decide, one_mul,
    Nat.mul_div_cancel _ (Nat.two_pow_pos _),pow_mul,geo_sum le]
  exact Eq.trans (M L) (Nat.mod_eq_of_lt h)

theorem readout_spec {B S V m : ℕ} (hs : 0 < S) (hb : B < 2^S-1) (hm : m < B)
    (hv : ∀ z < B, V.testBit (edge S z) = true ↔ m+z < B) :
    readout B S V = m := by
  have E : ((V &&& marker B S) &&& ones (B*S)) = stripe (B-m) S 1 (S-1) := by
    refine Nat.eq_of_testBit_eq fun t => Bool.eq_iff_iff.mpr ?_
    rw [band_spec,band_spec,ones,Nat.testBit_two_pow_sub_one,decide_eq_true_eq,
      countStripe_spec hs]
    have lt := Nat.div_lt_iff_lt_mul (x := t) (y := B) hs
    by_cases u : t < B*S
    · rw [marker_spec hs u]
      by_cases v : t%S = S-1
      · have eq : edge S (t/S) = t := by
          rw [edge,←v,Nat.mul_comm (t/S),Nat.div_add_mod]
        have h := hv (t/S) (lt.mpr u)
        rw [eq] at h
        rw [h]
        omega
      simp [v]
    omega
  rw [readout,E,countStripe_val hs (by omega)]
  omega

#print axioms readout_spec
end E1189.Packed.Fixed
