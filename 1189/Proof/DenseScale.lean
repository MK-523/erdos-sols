import SharpSmallMeanSupply
import SharpTailFactor

/-! Integral scales for dense factorizations. The exponents stay fixed. -/
namespace E1189.Dense
open Finset Filter SharpTail
set_option maxHeartbeats 2000000

structure Scale (t : ℕ) where
  r : ℕ
  c : ℕ
  d : ℕ
  a : ℕ
  β : ℕ
  B : ℕ
  τ : ℕ
  D : ℕ
  tol : 2 ≤ t
  floor : 5*t+2 ≤ d
  little : 3*t*d ≤ a
  ad : d ≤ a
  grid : 4*a < τ
  gridRoom : 8*D*τ ≤ β
  small : a ≤ β
  depth : D+1 ≤ β
  beta : 2*β ≤ c
  gap : 2*β * 2^(12*t) ≤ c
  level : 3*t*c ≤ B
  middle : c ≤ B
  ample : 5*B < r
  large : 15*t*B < 2*r
  trim : t*(c+5) ≤ r-c
  bins : 25*t*r ≤ c^2
  size : 2*r < c*D
  stock : 2*(d+3*(r/d)) ≤ c

theorem scales {t : ℕ} (ht : 2 ≤ t) : Nonempty (Scale t) := by
  let H := 60*t*t
  let d := 10*H+5*t+2
  let a := 3*t*d
  let τ := 4*a+1
  let D := 2*H+1
  let β := 8*D*τ+a+D+1
  let c := 2*β * 2^(12*t) + 25*t*H + 2*β + 6
  let B := 3*t*c
  let r := H*c
  have ha : d ≤ a := Nat.le_mul_of_pos_left d (by omega)
  have ha' : a ≤ β := by unfold β; omega
  have hc : 2*β ≤ c := by unfold c; omega
  have hcp : 6 ≤ c := by unfold c; omega
  have hb : c ≤ B := Nat.le_mul_of_pos_left c (by omega)
  have hB : 20*t*B = r := by unfold r H B; ring
  have h5 : 5*B < r := by
    rw [←hB]
    exact Nat.mul_lt_mul_of_pos_right (by omega : 5 < 20*t) (by omega)
  refine ⟨⟨r,c,d,a,β,B,τ,D,ht,by unfold d; omega,le_rfl,ha,?_,?_,ha',?_,hc,?_,le_rfl,hb,
    h5,?_,?_,?_,?_,?_⟩⟩
  · unfold τ; omega
  · unfold β; omega
  · unfold β; omega
  · unfold c; omega
  · rw [←hB]
    have h := Nat.mul_le_mul_right B (show 15*t ≤ 20*t by omega)
    omega
  · have h1 := Nat.mul_le_mul_left t (show c+5 ≤ 2*c by omega)
    have h2 : t*(2*c) ≤ B := by
      rw [Nat.mul_left_comm t 2 c,←Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  · rw [show 25*t*r = 25*t*H*c by unfold r; ring, pow_two]
    exact Nat.mul_le_mul_right _ (by unfold c; omega)
  · rw [show c*D = 2*r+c by unfold D r; ring]
    omega
  · have hd : 10*H ≤ d := by unfold d; omega
    have q : 10*(r/d) ≤ c := by
      apply Nat.le_of_mul_le_mul_left _ (by unfold d; omega : 0 < d)
      rw [Nat.mul_left_comm]
      apply (Nat.mul_le_mul_left 10 (Nat.mul_div_le r d)).trans
      rw [show 10*r = 10*H*c by unfold r; ring]
      exact Nat.mul_le_mul_right _ hd
    have z : 6*d ≤ a := Nat.mul_le_mul_right _ (by omega : 6 ≤ 3*t)
    omega

namespace Scale
variable {t : ℕ} (s : Scale t)
theorem bounds : 2 ≤ s.d ∧ s.d ≤ s.a ∧ s.a ≤ s.β ∧ s.β < s.c ∧
    s.c ≤ s.B ∧ 5*s.B < s.r := by
  have := s.floor
  have := s.ad
  have := s.small
  have := s.beta
  have := s.middle
  have := s.ample
  omega

structure At (s : Scale t) (b x : ℕ) : Prop where
  base : 2 ≤ b
  tol : t ≤ b
  big : s.r+1 ≤ b
  threshold : FactorialSieve.threshold 1 36 ≤ b
  limit : 12 ≤ x
  left : b^(2*s.r) ≤ x
  right : x ≤ 2*b^(2*s.r)

theorem eventually_base (u : ℕ) : ∀ᶠ x : ℕ in atTop, ∃ b, u ≤ b ∧ s.At b x := by
  let m := u+t+s.r+FactorialSieve.threshold 1 36+2
  have hm : 2 ≤ m := by unfold m; omega
  have hr : 1 ≤ s.r := by have := s.ample; omega
  refine eventually_atTop.mpr ⟨max 12 ((m^(2*m)+2*s.r*m+2)^(2*s.r)),fun x hx => ?_⟩
  obtain ⟨b,hb,le,lo,_,hi⟩ := Root.approx hm hr (le_trans (le_max_right _ _) hx)
  have big : m ≤ b := (Nat.le_self_pow (by omega : 2*m ≠ 0) _).trans le
  have top : x ≤ 2*b^(2*s.r) := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < m-1)
    apply hi.trans
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold m at big
  exact ⟨b,by omega,hb,by omega,by omega,by omega,by omega,lo,top⟩
end Scale
#print axioms scales
#print axioms Scale.eventually_base
end E1189.Dense
