import BaseDenseRoom

/-! # Integral high-moment order and threshold for all medium trials -/
namespace E1189.Dense.Numeric
open Finset SharpTail Aux
set_option maxHeartbeats 2400000
variable {t b x K p q a m n A : ℕ} {s : Scale t} {P : Finset ℕ}


theorem moment_load (hb : threshold s K ≤ b) (ha : A ≤ 2*s.r+1)
    (hj : m ≤ 4*K*(Nat.log 2 (b^s.c)+1)) :
    (((b^s.τ)^s.D:ℕ):ℚ) * (1 + (↑(power s * A):ℚ) + (m:ℚ)*(5/4))^A ≤ (↑(b^s.β):ℚ) := by
  obtain ⟨u,h⟩ := refine_scale (max_le_iff.mp hb).1
  have info := s.bounds
  have ua : 16*Aux.A s.r ≤ u :=
    (Nat.le_self_pow (by have := A_large s.r;omega : 2*(16*Aux.A s.r) ≠ 0) _).trans h.enough
  have up : 0 < u := by have := h.big;omega
  have bp : 0 < b := (Nat.pow_pos up).trans_le h.left
  have a : power s * A ≤ u^2 := by
    unfold Aux.A at ua
    rw [pow_two]
    exact Nat.mul_le_mul (by unfold power;omega) (by omega)
  have m2 : m ≤ u^2 := by
    apply hj.trans
    apply (Nat.mul_le_mul_left _ (h.log_count (by omega))).trans
    rw [←Nat.mul_assoc,pow_two]
    apply Nat.mul_le_mul_right
    have l := h.room
    unfold cost at l
    have := Nat.le_mul_of_pos_right (s.r+4*K*((L s.r+1)*s.c))
      (by unfold digits;omega : 0 < digits s.r s.c)
    omega
  have base : 1 + (↑(power s*A):ℚ) + (m:ℚ)*(5/4) ≤ (u:ℚ)^3 := by
    have cub : 4*u^2 ≤ u^3 := by
      rw [show u^3 = u*u^2 from pow_succ' u 2]
      exact Nat.mul_le_mul_right _ (by have := h.big;omega)
    have q1 : (power s*A:ℕ) ≤ (u:ℚ)^2 := by exact_mod_cast a
    have q2 : (m:ℚ) ≤ (u:ℚ)^2 := by exact_mod_cast m2
    have q3 : 4*(u:ℚ)^2 ≤ (u:ℚ)^3 := by exact_mod_cast cub
    have q4 : (1:ℚ) ≤ (u:ℚ)^2 := by exact_mod_cast (by exact Nat.pow_pos up : 1 ≤ u^2)
    linarith only [q1,q2,q3,q4]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) base A)
    (Nat.cast_nonneg ((b^s.τ)^s.D))).trans
  have e : 3*A ≤ L s.r := by
    unfold L Aux.A
    nlinarith only [ha,Nat.zero_le s.r]
  have num : (b^s.τ)^s.D * (u^3)^A ≤ b^s.β := by
    rw [←pow_mul,←pow_mul]
    apply (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right up e).trans h.left)).trans
    rw [←pow_succ]
    exact Nat.pow_le_pow_right bp (scale_info s).2.2.1
  exact_mod_cast num

theorem moment_order (h : s.At b x) : x^6 ≤ (b^s.β)^(power s) := by
  have := s.bounds
  apply (Nat.pow_le_pow_left h.top 6).trans
  rw [←pow_mul,Nat.mul_comm _ 6]
  exact Nat.pow_le_pow_left (Nat.le_self_pow (by omega : s.β ≠ 0) _) _

#print axioms moment_load
end E1189.Dense.Numeric
