import BaseDenseStock
import DenseLoss

/-! # Base period and row capacities on the integral scales -/
namespace E1189.Dense
open Finset Chain Chain.Digits Construct.Data Construct.Data.WideBase BaseDense
set_option maxHeartbeats 1600000
variable {t x b f j : ℕ} {s : Scale t} {E : Finset ℕ}

namespace Scale.At

theorem base_negligible (h : s.At b x) (E : Finset ℕ) :
    t * Digits.count (expo (b^s.d)) (ns E (b^s.d)) ≤ x := by
  have := s.bounds
  apply (Nat.mul_le_mul_left _ (base_budget E (b^s.d))).trans
  rw [← Nat.mul_assoc,← pow_mul]
  apply (Nat.mul_le_mul (Nat.mul_le_mul h.tol h.base) le_rfl).trans
  rw [←pow_two,←pow_add]
  exact (Nat.pow_le_pow_right h.pos (by omega : 2 + s.d*2 ≤ 2*s.r)).trans h.left

theorem base_foundation (h : s.At b x) (hb : 32 ≤ b)
    (he : E.card ≤ b) (big : ∀ p ∈ E, b^2 ≤ p) :
    Foundation (ns E (b^s.d)) (expo (b^s.d)) (2*b^s.d) x := by
  have := s.bounds
  apply BaseDense.foundation (a:=b^2) _ big
  · rw [←pow_mul]
    apply (Nat.mul_le_mul_right _ (show 8 ≤ b by omega)).trans
    rw [←pow_succ']
    exact (Nat.pow_le_pow_right h.pos (by omega : s.d*2+1 ≤ 2*s.r)).trans h.left
  · have := Nat.mul_le_mul_right b hb
    rw [pow_two]
    omega

theorem auxiliary_loss (h : s.At b x) (he : E.card ≤ b) (big : ∀ p ∈ E, b^2 ≤ p) :
    Budget t x (SharpTail.touched x E) :=
  aux_loss (Nat.pow_pos h.pos) (by rw [pow_two]; exact Nat.mul_le_mul h.tol he) big x

theorem fits_row (h : s.At b x) (hf : f ≤ b^s.r) : b^s.r * f ≤ x := by
  apply (Nat.mul_le_mul_left _ hf).trans
  rw [←pow_add,←two_mul]
  exact h.left

theorem top_stock (h : s.At b x) (hf : 0 < f) (cap : f ≤ b^s.r) :
    pinned E (b^s.d) ⊆ stockAt (expo (b^s.d)) (ns E (b^s.d)) x f := by
  have := s.bounds
  apply pinned_stock hf
  apply le_trans _ (h.fits_row cap)
  apply Nat.mul_le_mul_right
  apply (Nat.mul_le_mul_right _ h.base).trans
  rw [←pow_succ']
  exact Nat.pow_le_pow_right h.pos (by omega)

theorem ordinary_stock (h : s.At b x) (hb : BaseDense.scale s.d s.r ≤ b)
    (he : E.card ≤ b) (hf : 0 < f) (cap : f ≤ b^s.r) :
    b^(s.r - s.c/2) ≤ (stockAt (expo (b^s.d)) (ns E (b^s.d)) x f).card := by
  have := s.floor
  have := s.tol
  have := s.stock
  apply le_trans _ (stock_bound (by omega : 4 ≤ s.d) hb he le_rfl hf (h.fits_row cap))
  exact Nat.pow_le_pow_right h.pos (by omega)

theorem empty_stock (h : s.At b x) (hb : BaseDense.scale s.d s.r ≤ b)
    (he : E.card ≤ b) (hf : 0 < f) (cap : f ≤ b^(2*s.r - s.β)) (hj : j ≤ s.D) :
    (b^s.τ)^j ≤ (stockAt (expo (b^s.d)) (ns E (b^s.d)) x f).card := by
  have := s.bounds
  have := s.tol
  have := s.floor
  have hb' : BaseDense.scale s.d s.β ≤ b :=
    max_le (by have := (max_le_iff.mp hb).1; omega) (max_le_iff.mp hb).2
  have room : b^s.β * f ≤ x := by
    apply (Nat.mul_le_mul_left _ cap).trans
    rw [←pow_add,Nat.add_sub_of_le (by omega : s.β ≤ 2*s.r)]
    exact h.left
  apply le_trans _ (stock_bound (by omega : 4 ≤ s.d) hb' he le_rfl hf room)
  rw [←pow_mul]
  apply Nat.pow_le_pow_right h.pos
  have a := (Nat.mul_le_mul_right (s.β/s.d) (by omega : 12 ≤ s.d)).trans (Nat.mul_div_le _ _)
  have p := s.size
  have dp : 0 < s.D := by by_contra! h; rw [Nat.eq_zero_of_le_zero h,mul_zero] at p;omega
  have room := s.gridRoom
  rw [Nat.mul_assoc,Nat.mul_comm s.D] at room
  have := Nat.le_mul_of_pos_right s.τ dp
  have := Nat.mul_le_mul_left s.τ hj
  have := s.grid
  omega

#print axioms base_foundation
#print axioms ordinary_stock
#print axioms empty_stock
end Scale.At
end E1189.Dense
