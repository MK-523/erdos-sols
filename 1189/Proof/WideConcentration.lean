import WidePools
/-! # The one-medium-prime specialization of the finite load conditions -/
noncomputable section
namespace E1189.Wide
open Finset Construct Construct.Data Chain
open scoped Classical
set_option exponentiation.threshold 3500
set_option maxHeartbeats 2400000

variable {u : ℕ} {d : Data (Fin 17) (Big u) Unit}

private theorem smallA (ht : ∀ p, d.t p () ≤ u^796) (p : Big u) :
    d.A p ≤ u^796 := by simpa [A] using ht p

private theorem degree (h : Huge u) (ht : ∀ p, d.t p () ≤ u^796) :
    Fintype.card (Big u) * (1 + ∑ p, d.A p) * u^60 < 2^(u^2) := by
  have total : ∑ p, d.A p ≤ u^1989 := by
    calc
      _ ≤ ∑ _p : Big u, u^796 := sum_le_sum fun p _ => smallA ht p
      _ = Fintype.card (Big u) * u^796 := by rw [sum_const,card_univ,smul_eq_mul]
      _ ≤ u^1193 * u^796 := Nat.mul_le_mul_right _ (size h)
      _ = _ := by rw [← pow_add]
  have le : 1 + ∑ p, d.A p ≤ u^1990 := by
    have := Bigger h (show 1989 < 1990 by decide)
    have pos : 0 < u^1989 := Nat.pow_pos h.pos
    omega
  have lt : u * 3243 < u^2 := by
    have := Bigger h (show 1 < 2 by decide)
    rw [pow_one] at this
    have := h.pos
    omega
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul (size h) le))
  rw [← pow_add,← pow_add]
  change u^3243 < _
  calc
    _ ≤ (2^u)^3243 := Nat.pow_le_pow_left (Nat.lt_two_pow_self : u < 2^u).le _
    _ = 2^(u*3243) := (pow_mul _ _ _).symm
    _ < 2^(u^2) := Nat.pow_lt_pow_right (by decide) lt

theorem concentrate (h : Huge u) (hh : ∀ p, d.h p = u^801) (ht : ∀ p, d.t p () ≤ u^796)
    (hr : d.r () = 2) (hq : d.q () ≤ u^60) :
    d.MediumBounds (fun _ => 2*u^796) (u^2) (u^60) where
  rpos b := by cases b; rw [hr]; decide
  hi b := by cases b; exact hq
  width p b := by cases b; rw [hr]; exact Nat.mul_le_mul_left _ (ht p)
  mp := Nat.pow_pos h.pos
  dp := Nat.pow_pos h.pos
  bp _ := Nat.mul_pos (by decide) (Nat.pow_pos h.pos)
  scale p := by
    rw [hh,Nat.mul_left_comm (u^2) 2,← pow_add]
    have ht' := (smallA ht p).trans (Nat.pow_le_pow_right h.pos (show 796 ≤ 2+796 by decide))
    have := Bigger h (show 2+796 < 801 by decide)
    omega
  degree := degree h ht

theorem fit (h : Huge u) (hh : ∀ p, d.h p = u^801) (ht : ∀ p, d.t p () ≤ u^796)
    (hr : d.r () = 2) (hq : 2 ≤ d.q ()) (hH : ∀ i, u^1194 ≤ d.H i)
    (hp : ∀ p, u^802 < d.p p) (hR : ∀ p, d.R p ≤ u^398) : d.Fits where
  selector i := by
    have j : d.J i ≤ Fintype.card (Big u) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    exact j.trans ((size h).trans ((Nat.pow_le_pow_right h.pos (show 1193 ≤ 1194 by decide)).trans (hH i)))
  medium b := by cases b; rw [hr]; exact hq
  large p := by
    rw [hh]
    have aa := (smallA ht p).trans (Nat.pow_le_pow_right h.pos (show 796 ≤ 801 by decide))
    have rr := (hR p).trans (Nat.pow_le_pow_right h.pos (show 398 ≤ 801 by decide))
    have := Bigger h (show 801 < 802 by decide)
    have := hp p
    omega

#print axioms concentrate
#print axioms fit
end E1189.Wide
