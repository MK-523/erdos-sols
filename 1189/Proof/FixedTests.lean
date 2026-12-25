import FixedDefs
import PackedLaneLogic

/-! Thresholds, distinctness, and witness equations in packed lanes. -/
namespace E1189.Packed.Fixed
set_option maxHeartbeats 1200000

def legality (N w p I H Di Dh Z : ℕ) : ℕ :=
  rev (N*w) (equalLane N w (cropLane N w 1 p Di) 0) &&&
    (equalLane N w (cropLane N w p 1 (Di+Z)) 0 &&&
      (equalLane N w I H ||| rev (N*w) (equalLane N w Di Dh)))

private theorem low {x p : ℕ} (lt : x < 2^p) : x / 2^1 % 2^p ≠ 0 ↔ 1 < x := by
  rw [pow_one,Nat.mod_eq_of_lt ((Nat.div_le_self x 2).trans_lt lt)]
  omega

private theorem high {x p : ℕ} (lt : x < 2^(p+1)) : x / 2^p % 2^1 = 0 ↔ x < 2^p := by
  have pos := Nat.two_pow_pos p
  have sm : x / 2^p < 2^1 := by
    rw [Nat.div_lt_iff_lt_mul pos,mul_comm,←pow_add]
    exact lt
  rw [Nat.mod_eq_of_lt sm]
  exact ⟨fun h => by
    have := (Nat.div_lt_iff_lt_mul pos).mp (show x / 2^p < 1 by omega)
    simpa using this,Nat.div_eq_of_lt⟩

theorem legality_spec {N w p I H Di Dh Z t : ℕ} (hw : p+1 ≤ w) (hi : t < N)
    (hd : ∀ j < N, digit (2^w) Di j < 2^p) (hz : ∀ j < N, digit (2^w) Z j < 2^p) :
    (legality N w p I H Di Dh Z).testBit (edge w t) = true ↔
      1 < digit (2^w) Di t ∧ digit (2^w) Di t + digit (2^w) Z t < 2^p ∧
      (digit (2^w) I t = digit (2^w) H t ∨ digit (2^w) Di t ≠ digit (2^w) Dh t) := by
  have pos : 0 < w := by omega
  have sum (j : ℕ) (hj : j < N) : digit (2^w) Di j + digit (2^w) Z j < 2^(p+1) := by
    rw [pow_succ,mul_two]
    exact Nat.add_lt_add (hd j hj) (hz j hj)
  have fit := fun j hj => (sum j hj).trans_le (Nat.pow_le_pow_right (by decide) hw)
  have zero : digit (2^w) 0 t = 0 := by simp [digit]
  rw [legality,band_spec,rev_spec (edge_lt pos hi),equalLane_spec pos hi,
    cropLane_spec (by omega : 1+p ≤ w) hi,zero,band_spec,equalLane_spec pos hi,
    cropLane_spec hw hi,sumLane_spec fit hi,zero,Nat.testBit_or,Bool.or_eq_true,
    equalLane_spec pos hi,rev_spec (edge_lt pos hi),equalLane_spec pos hi,high (sum t hi)]
  exact and_congr (low (hd t hi)) Iff.rfl

def matchesMask (N w I H M Ai X : ℕ) : ℕ :=
  rev (N*w) (equalLane N w I H) &&& equalLane N w (M+Ai) X

theorem matchesMask_spec {N w I H M Ai X t : ℕ} (hw : 0 < w) (hi : t < N)
    (h : ∀ j < N, digit (2^w) M j + digit (2^w) Ai j < 2^w) :
    (matchesMask N w I H M Ai X).testBit (edge w t) = true ↔
      digit (2^w) I t ≠ digit (2^w) H t ∧
      digit (2^w) M t + digit (2^w) Ai t = digit (2^w) X t := by
  rw [matchesMask,band_spec,rev_spec (edge_lt hw hi),equalLane_spec hw hi,
    equalLane_spec hw hi,sumLane_spec h hi]

#print axioms legality_spec
#print axioms matchesMask_spec
end E1189.Packed.Fixed
