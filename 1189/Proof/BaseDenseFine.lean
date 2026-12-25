import BaseDenseScale
import BaseDenseMediumPair

/-! # A fine integral scale for all selector and gate primes

Every selector uses the same number of digits. This avoids stopping a
product at a variable index. The lower bound is large enough even for
the largest group, and the upper bound leaves the required stock margin.
-/
namespace E1189.Dense.Aux
open Finset Chain Chain.Digits Construct.Data Construct.Data.WideBase BaseDense SharpTail
set_option maxHeartbeats 2100000
variable {r c t b x u K : ℕ} {s : Scale t} {I J : Type} [Fintype I] [Fintype J]


def A (r : ℕ) := 4*(r+1)
def L (r : ℕ) := 2 * (A r*(r+1))
def digits (r c : ℕ) := 2*(r+1)*(r-c)+1
abbrev Index (r c : ℕ) (I J : Type) := I ⊕ J × Fin (digits r c)

theorem A_large (r : ℕ) : 4 ≤ A r := by unfold A;omega

theorem L_large (r : ℕ) : A r + 1 ≤ L r := by
  have := Nat.le_mul_of_pos_right (A r) (show 0 < r+1 by omega)
  have := A_large r
  unfold L
  omega

theorem gate_exponent (r : ℕ) : (A r + 1)*r ≤ L r := by
  have h := Nat.mul_le_mul (by have := A_large r; omega : A r + 1 ≤ 2*A r) (Nat.le_succ r)
  rwa [Nat.mul_assoc] at h

theorem digit_lower (r c : ℕ) :
    (L r + 1) * (r-c) + 1 ≤ A r * digits r c := by
  rw [digits,Nat.mul_add, Nat.mul_one,show A r*(2*(r+1)*(r-c)) = L r*(r-c) by unfold L;ring,
    Nat.add_mul,one_mul]
  unfold A
  omega

theorem digit_upper (r c : ℕ) :
    (A r + 1)*digits r c ≤ L r * (r-c+1) := by
  have diff := Nat.sub_le r c
  have h := Nat.mul_le_mul_left (2*(r+1)) diff
  have gap : 2*(r+1)*(r-c)+A r+1 ≤ L r := by
    unfold L A
    nlinarith only [h,Nat.zero_le r]
  rw [digits, Nat.mul_add, Nat.mul_one, Nat.add_mul,one_mul,
    show A r*(2*(r+1)*(r-c)) = L r*(r-c) by unfold L;ring, Nat.mul_add (L r),Nat.mul_one]
  omega

def cost (r c K : ℕ) := r + (r + 4*K*((L r + 1)*c))*digits r c

def minimum (r c t K : ℕ) :=
  32 + t + cost r c K + (16*A r)^(2*(16*A r))

def cutoff (r c t K : ℕ) :=
  let m := minimum r c t K
  (m^(2*m)+L r*m+2)^L r

structure Fine (r c t K b u : ℕ) : Prop where
  big : 32 ≤ u
  tol : t ≤ u
  room : cost r c K ≤ u
  enough : (16*A r)^(2*(16*A r)) ≤ u
  left : u^L r ≤ b
  right : b ≤ u^(L r+1)

theorem refine_scale (hb : cutoff r c t K ≤ b) : ∃ u, Fine r c t K b u := by
  let m := minimum r c t K
  have hm : 2 ≤ m := by unfold m minimum;omega
  have a := A_large r
  have h : 1 ≤ A r*(r+1) := le_trans (by omega : 1 ≤ A r)
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos r))
  obtain ⟨u,hu,um,left,_,right⟩ := Root.approx (r:=A r*(r+1)) (n:=b) hm h hb
  have lim := (Nat.le_self_pow (by omega : 2*m ≠ 0) _).trans um
  have last : b ≤ u^(L r+1) := by
    rw [pow_succ']
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < m-1)
    apply right.trans
    rw [←Nat.mul_assoc (m-1)]
    apply Nat.mul_le_mul_right
    exact lim.trans (Nat.le_mul_of_pos_left _ (by omega))
  unfold m minimum at lim
  exact ⟨u,by omega,by omega,by omega,by omega,left,last⟩

namespace Fine

theorem to_base (h : Fine r c t K b u) : u^2 ≤ b :=
  (Nat.pow_le_pow_right (by have := h.big;omega : 0 < u)
    (by have := L_large r;have := A_large r;omega)).trans h.left

theorem primes (h : Fine r c t K b u) : u^2 ≤ (primesAt u (A r)).card :=
  (Nat.pow_le_pow_right (by have := h.big;omega : 0 < u)
    (by have := A_large r;omega : 2 ≤ A r-1)).trans
    (primesAt_card (r:=A r) (by have := A_large r;omega) h.enough)

theorem log_count (h : Fine r c t K b u) (hc : 0 < c) :
    Nat.log 2 (b^c)+1 ≤ ((L r + 1)*c)*u := by
  have high := Nat.pow_le_pow_left h.right c
  rw [←pow_mul] at high
  rw [Nat.mul_comm]
  exact (Nat.add_le_add_right (Nat.log_mono_right high) 1).trans (by
    simpa [Nat.add_comm] using SharpTail.Dyadic.log_scaled u ((L r+1)*c)
      (by have := h.big;omega) (Nat.mul_pos (Nat.succ_pos _) hc))

theorem count (h : Fine r c t K b u) (hc : 0 < c)
    (hi : Fintype.card I ≤ r)
    (hj : Fintype.card J ≤ r + 4*K*(Nat.log 2 (b^c)+1)) :
    Fintype.card (Index r c I J) ≤ u^2 := by
  have pos : 0 < u := by have := h.big;omega
  have n := hi.trans (Nat.le_mul_of_pos_right r pos)
  have m : Fintype.card J ≤ (r+4*K*((L r+1)*c))*u := by
    rw [Nat.add_mul,Nat.mul_assoc (4*K)]
    exact hj.trans (Nat.add_le_add (Nat.le_mul_of_pos_right r pos)
      (Nat.mul_le_mul_left _ (h.log_count hc)))
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,pow_two]
  apply le_trans _ (Nat.mul_le_mul_right _ h.room)
  unfold cost
  rw [Nat.add_mul,Nat.mul_right_comm _ (digits r c)]
  exact Nat.add_le_add n (Nat.mul_le_mul_right _ m)

#print axioms count
#print axioms refine_scale
end Fine
end E1189.Dense.Aux
