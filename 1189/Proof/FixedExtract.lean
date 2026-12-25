import FixedDefs
import PackedLaneMul
import PackedLaneLogic
/-! Extract a variable digit by moving it to the same position in every lane. -/
namespace E1189.Packed.Fixed
set_option maxHeartbeats 1500000

def extract (N w p r D P : ℕ) := cropLane N w (p*(r-1)) p (pmul' N w D P)

theorem extract_spec {N w p r D P i : ℕ} (hr : 0 < r) (hw : 2*(p*r)+1 ≤ w)
    (hd : ∀ j < N, digit (2^w) D j < (2^p)^r)
    (hp : ∀ j < N, digit (2^w) P j ≤ (2^p)^(r-1))
    (hi : i < N) {u : ℕ} (hu : u < r) (he : digit (2^w) P i = (2^p)^(r-1-u)) :
    digit (2^w) (extract N w p r D P) i = digit (2^p) (digit (2^w) D i) u := by
  have hB := Nat.two_pow_pos p
  have h (a : ℕ) (ha : a < N) (b : ℕ) (hb : b < N) :
      digit (2^w) D a * digit (2^w) P b < 2^w := by
    have ub := (hp b hb).trans (Nat.pow_le_pow_right hB (Nat.sub_le r 1))
    have lim : (2^p)^r * (2^p)^r ≤ (2:ℕ)^w := by
      rw [←pow_mul,←pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact ((Nat.mul_le_mul_left _ ub).trans_lt
      (Nat.mul_lt_mul_of_pos_right (hd a ha) (Nat.pow_pos hB))).trans_le lim
  have cap : p*(r-1)+p ≤ w := by
    rw [←Nat.mul_succ,show (r-1).succ = r by omega]
    omega
  rw [extract,cropLane_spec cap hi,pmul_spec' (by omega : 0 < w) h i hi,
    he,pow_mul,show (2^p : ℕ)^(r-1) = (2^p)^u * (2^p)^(r-1-u) by
      rw [←pow_add,Nat.add_sub_of_le (by omega : u ≤ r-1)],
    Nat.mul_div_mul_right _ _ (Nat.pow_pos hB)]
  rfl

#print axioms extract_spec
end E1189.Packed.Fixed
