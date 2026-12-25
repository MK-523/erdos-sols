import FixedDefs
import PackedLaneField

/-! Mixed-radix decoding of a single word address. -/
namespace E1189.Packed.Fixed

theorem fields {B k z D h a x q i : ℕ}
    (hz : z < B) (hD : D < B^k) (hh : h < k+1)
    (ha : a < B^k) (hx : x < 2^k) (hq : q < 2^k) (hi : i < k) :
    let t := address B k z D h a x q i
    t/1%k=i ∧ t/k%2^k=q ∧ t/(k*2^k)%2^k=x ∧ t/(k*2^k*2^k)%B^k=a ∧
    t/(k*2^k*2^k*B^k)%(k+1)=h ∧ t/(k*2^k*2^k*B^k*(k+1))%B^k=D ∧
    t/(k*2^k*2^k*B^k*(k+1)*B^k)%B=z := by
  have kp : 0 < k := by omega
  have up : 0 < B^k := by omega
  have rp := Nat.two_pow_pos k
  simp only [address, Nat.div_one, ← Nat.div_div_eq_div_mul, row_div kp hi,
    row_div rp hq, row_div rp hx, row_div up ha, row_div (Nat.succ_pos k) hh,
    row_div up hD, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hq,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hh, Nat.mod_eq_of_lt hD,
    Nat.mod_eq_of_lt hz, and_self]

theorem fits {p k : ℕ} (hk : 5 ≤ k) :
    let w := width p k
    0 < w ∧ p+1 ≤ w ∧ 2*(p*(k+1))+1 ≤ w ∧ 2*(p*k)+1 ≤ w ∧ k ≤ 2^w ∧
    k+1 ≤ 2^w ∧ 2^k ≤ 2^w ∧ 2^p ≤ 2^w ∧ (2^p)^k ≤ 2^w ∧ (2^p)^(k+1) ≤ 2^w ∧
    (2^p)*2^k+2^p ≤ 2^w := by
  let w := width p k
  have e : w = 2*(p*k+p+k)+2 := by unfold w width; rw [Nat.mul_succ]
  have g : p*(k+1) = p*k+p := Nat.mul_succ _ _
  have h : k < 2^w := lt_of_le_of_lt (show k ≤ w by omega) Nat.lt_two_pow_self
  dsimp only
  refine ⟨by change 0 < w; omega, by change p+1 ≤ w; omega,
    by change 2*(p*(k+1))+1 ≤ w; omega, by change 2*(p*k)+1 ≤ w; omega, h.le,h,
    Nat.pow_le_pow_right (by decide) (show k ≤ w by omega),
    Nat.pow_le_pow_right (by decide) (show p ≤ w by omega), ?_, ?_, ?_⟩
  · rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (show p*k ≤ w by omega)
  · rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (show p*(k+1) ≤ w by omega)
  · rw [← pow_add]
    have L : 2^p ≤ 2^(p+k) := Nat.pow_le_pow_right (by decide) (by omega)
    refine le_trans (Nat.add_le_add_left L _) ?_
    rw [← Nat.mul_two, ← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (show p+k+1 ≤ w by omega)

#print axioms fields
#print axioms fits
end E1189.Packed.Fixed
