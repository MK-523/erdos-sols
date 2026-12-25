import Construct
import ForceBase

/-! # Room for noneligible coordinates with no prime-sum estimate

For each large prime p, disjointly charge R p integers p, 2p, ..., R p * p.
The charges of all primes fit below N, so their sum is at most N. This
eliminates the reciprocal-prime estimate from the room criterion.
-/
namespace E1189.Construct
open Finset
variable {P : Type} [Fintype P] {p R : P → ℕ} {N U t : ℕ}

/-- N is the large-prime scale, U a common upper bound on R. -/
structure Packing (p R : P → ℕ) (N U : ℕ) : Prop where
  cop : ∀ i j, i ≠ j → (p i).Coprime (p j)
  sep : ∀ i, U < p i
  big : ∀ i, R i ≤ U
  slots : ∀ i, p i * R i ≤ N

namespace Packing
variable (h : Packing p R N U)
include h

theorem charge : ∑ i, R i ≤ N := by
  classical
  let f : (Σ i, Fin (R i)) → Fin N := fun ⟨i,k⟩ =>
    ⟨p i * (k.val + 1) - 1,by
      have lo : 0 < p i * (k.val + 1) :=
        Nat.mul_pos (Nat.zero_lt_of_lt (h.sep i)) (Nat.succ_pos _)
      have upper := (Nat.mul_le_mul_left (p i) k.isLt).trans (h.slots i)
      exact (Nat.pred_lt lo.ne').trans_le upper⟩
  have inj : Function.Injective f := by
    rintro ⟨i,k⟩ ⟨j,l⟩ eq
    have val : p i * (k.val + 1) - 1 = p j * (l.val + 1) - 1 := congrArg Fin.val eq
    have hi := Nat.zero_lt_of_lt (h.sep i)
    have hj := Nat.zero_lt_of_lt (h.sep j)
    have pos₁ := Nat.mul_pos hi (Nat.succ_pos k.val)
    have pos₂ := Nat.mul_pos hj (Nat.succ_pos l.val)
    have same : p i * (k.val + 1) = p j * (l.val + 1) := by
      exact (Nat.sub_add_cancel pos₁).symm.trans
        ((congrArg (· + 1) val).trans (Nat.sub_add_cancel pos₂))
    have group : i = j := by
      by_contra ne
      have dv : p i ∣ l.val + 1 := (h.cop i j ne).dvd_of_dvd_mul_left
        (by rw [← same]; exact dvd_mul_right _ _)
      have lower := Nat.le_of_dvd (Nat.succ_pos _) dv
      have cap := h.big j
      have sep := h.sep i
      omega
    subst j
    have valEq := Nat.mul_left_cancel hi same
    have keq : k = l := Fin.ext (Nat.succ.inj valEq)
    rw [keq]
  simpa only [Fintype.card_sigma,Fintype.card_fin] using Fintype.card_le_of_injective f inj

theorem small (pos : 0 < t) (fit : 4 * U * N ≤ t * t) (i : P) :
    4 * (R i : ℚ) * (∑ j, (R j : ℚ) / (t : ℚ)) ≤ t := by
  have each : 4 * R i * (∑ j, R j) ≤ t * t :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (h.big i)) h.charge).trans fit
  have eq : (∑ j, (R j : ℚ) / t) = (↑(∑ j, R j) : ℚ) / t := by
    simp only [div_eq_mul_inv,← sum_mul,Nat.cast_sum]
  rw [eq, ← mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr pos)]
  exact_mod_cast each

omit [Fintype P] in
theorem margin {w : P → ℕ} {i : P} (fit : 100 * (t + U * (2 * U)) ≤  w i) :
    100 * (t + R i * (2 * U)) ≤ w i := by
  exact (Nat.mul_le_mul_left 100 (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (h.big i)) _)).trans fit

#print axioms charge
#print axioms small
#print axioms margin
end Packing
end E1189.Construct

