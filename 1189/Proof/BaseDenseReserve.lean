import BaseDenseThin

/-! # One integer cutoff for all local numerical tests -/
namespace E1189.Dense.Numeric
open Finset SharpTail Aux
set_option maxHeartbeats 2400000
variable {t b x K p q a m n A : ℕ} {s : Scale t} {P : Finset ℕ}


def reserve (s : Scale t) := 24*(digits s.r s.c+1)
def lo (s : Scale t) (p : ℕ) := p / reserve s
def power (s : Scale t) := 6 * (2*s.r+1)
def threshold (s : Scale t) (K : ℕ) :=
  max (cutoff s.r s.c t K) (max (2*reserve s + 4*s.D + 1+s.r+2*reserve s*(s.r+4))
    (max (2^(2*reserve s)) (8*(2^s.r+1)^2)))

theorem reserve_pos (s : Scale t) : 0 < reserve s := by unfold reserve;omega

theorem scale_info (s : Scale t) :
    0 < s.D ∧ 1 ≤ s.τ ∧ s.τ*s.D + 1 ≤ s.β ∧
    s.τ + 2 ≤ s.c ∧ 2*s.β+s.D+2 ≤ s.c := by
  have := s.bounds
  have gr := s.gridRoom
  have dp : 0 < s.D := by
    have h := s.size
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0,mul_zero] at h
    omega
  have := s.grid
  have hp := s.tol
  have gap : 4*s.β ≤ s.c := by
    have two := Nat.le_self_pow (by omega : 12*t ≠ 0) 2
    have h := (Nat.mul_le_mul_left (2*s.β) two).trans s.gap
    omega
  have := s.depth
  rw [Nat.mul_assoc,Nat.mul_comm s.D] at gr
  have := Nat.le_mul_of_pos_right s.τ dp
  omega

theorem reserve_bound (hb : threshold s K ≤ b) : 2 * reserve s ≤ b := by
  have := (max_le_iff.mp (max_le_iff.mp hb).2).1;omega

theorem room_bound (hb : threshold s K ≤ b) :
    1+s.r+2*reserve s*(s.r+4) ≤ b ∧ 4*s.D ≤ b := by
  have := (max_le_iff.mp (max_le_iff.mp hb).2).1;omega

theorem lo_lower (hb : threshold s K ≤ b) (hp : b^s.c ≤ p) :
    b^(s.c-1) ≤ lo s p := by
  have := s.bounds
  have cap := reserve_bound hb
  apply (Nat.le_div_iff_mul_le (reserve_pos s)).mpr
  apply (Nat.mul_le_mul_left _ (by omega : reserve s ≤ b)).trans
  rw [←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ s.c)]
  exact hp

theorem wide {e : ℕ} (h : s.At b x) (hb : threshold s K ≤ b) (hp : b^s.c ≤ p)
    (he : e ≤ b*b^s.τ) (ha : p/2/(digits s.r s.c+1) ≤ a) :
    3*(lo s p+e) ≤ 3*b^s.τ+a := by
  have := scale_info s
  have el : e ≤ lo s p := by
    apply he.trans
    rw [←pow_succ']
    exact (Nat.pow_le_pow_right h.pos (by omega : s.τ+1 ≤ s.c-1)).trans (lo_lower hb hp)
  have sm : 6*lo s p ≤ a := by
    apply le_trans _ ha
    rw [Nat.div_div_eq_div_mul]
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    have bound : reserve s * lo s p ≤ p := Nat.mul_div_le _ _
    apply le_trans _ bound
    rw [show 6*lo s p*(2*(digits s.r s.c+1)) = 12*(digits s.r s.c+1)*lo s p by ring]
    exact Nat.mul_le_mul_right _ (by unfold reserve;omega)
  omega

theorem medium_cap (M : Medium b s.d s.c K t x) (hk : 2 ≤ K) (hb : threshold s K ≤ b)
    {i : M.ι} (hi : i ∈ M.I) (hq : q ∈ M.G i)
    (ha : q/2/(digits s.r s.c+1) ≤ a) : 12*(M.G i).card ≤ a := by
  have := s.bounds
  have rc := reserve_bound hb
  have bp : 8 ≤ b := by unfold reserve at rc; omega
  have thin := medium_thin M hk (by omega) bp
    (a:=reserve s) (max_le_iff.mp (max_le_iff.mp (max_le_iff.mp hb).2).2).1 hi hq
  apply le_trans _ ha
  rw [Nat.div_div_eq_div_mul]
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  apply le_trans _ thin
  unfold reserve
  exact le_of_eq (by ring)

#print axioms wide
#print axioms medium_cap
end E1189.Dense.Numeric
