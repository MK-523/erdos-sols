import Slices
import SpanSum
import Piece
import PieceArithmetic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Arbitrarily many disjoint arithmetic stretches with unrelated steps.
Neither their total span nor their internal collisions are charged twice. -/
namespace Credit357
open Finset
set_option maxHeartbeats 3500000
variable {S : ℕ → ℕ} {m n L : ℕ} {U : Finset ℕ} {w : ℕ → ℕ}

/-- At each selected starting index l, the next w(l)+2 terms form an
arithmetic progression. Starting values and steps may differ between pieces. -/
def ArithmeticPieces (S : ℕ → ℕ) (m : ℕ) (U : Finset ℕ) (w : ℕ → ℕ) : Prop :=
  (∀ l ∈ U, l+w l+2 ≤ m) ∧
  (∀ l ∈ U, ∀ k ∈ U, l < k → l+w l+2 ≤ k) ∧
  ∀ l ∈ U, ∃ c d : ℕ, 0 < d ∧ ∀ i ≤ w l+1, termAt S (l+i) = c+d*i

theorem pieces_square_sum (g : Increasing S m n) (pieces : ArithmeticPieces S m U w)
    (sq : 6400*n ≤ L*L) :
    ∑ l ∈ U, w l*w l ≤ L*(2*n+(collisions S m).card) := by
  obtain ⟨inside,apart,progressions⟩ := pieces
  let span := fun l => termAt S (l+w l+1) - termAt S l
  let localT := fun l => (collisions (slice S l) (w l+2)).card
  have per (l : ℕ) (hl : l ∈ U) : w l*w l ≤ L*(2*span l+localT l) := by
    obtain ⟨c,d,dp,eqs⟩ := progressions l hl
    have wm : l+(w l+2) ≤ m := by have := inside l hl; omega
    have prog : ∀ i ≤ w l+1, slice S l (i+1)-slice S l i = c+d*i := by
      intro i hi
      rw [slice_diff g (by omega) (by omega), ← Nat.add_assoc]
      exact eqs i hi
    obtain ⟨a,b,cub⟩ := piece_cubic (slice_increasing g wm) le_rfl dp prog
    have last := eqs (w l+1) le_rfl
    have first := eqs 0 (by omega)
    rw [← Nat.add_assoc,Nat.mul_succ] at last
    rw [Nat.add_zero,Nat.mul_zero] at first
    have wd := Nat.le_mul_of_pos_left (w l) dp
    refine (piece_arithmetic dp b sq cub).trans (Nat.mul_le_mul_left L ?_)
    change w l+d*w l+localT l ≤ _
    unfold span
    omega
  have spanle : ∑ l ∈ U, span l ≤ n := span_sum g U w inside apart
  have locle : ∑ l ∈ U, localT l ≤ (collisions S m).card :=
    slice_budget g U (fun l => w l+2)
      (fun l hl => by have := inside l hl; omega)
      (fun l hl k hk h => by have := apart l hl k hk h; omega)
  have bound := sum_le_sum per
  rw [← mul_sum,sum_add_distrib,← mul_sum] at bound
  exact bound.trans (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ spanle) locle))

theorem pieces_mass (g : Increasing S m n) (pieces : ArithmeticPieces S m U w)
    (sq : 6400*n ≤ L*L) :
    (∑ l ∈ U, w l)^2 ≤ U.card*(L*(2*n+(collisions S m).card)) := by
  have cs := sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℕ)) w
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,
    Nat.pow_two] at cs
  rw [Nat.pow_two]
  exact cs.trans (Nat.mul_le_mul_left _ (pieces_square_sum g pieces sq))

theorem pieces_half (g : Increasing S m n) (pieces : ArithmeticPieces S m U w)
    (sq : 6400*n ≤ L*L)
    (mass : U.card*(L*(4*n+m+1)) < 2*(∑ l ∈ U, w l)^2) :
    m+1 < 2*(collisions S m).card := by
  by_contra! few
  apply Nat.not_lt_of_ge _ mass
  calc
    _ ≤ 2*(U.card*(L*(2*n+(collisions S m).card))) :=
      Nat.mul_le_mul_left _ (pieces_mass g pieces sq)
    _ = U.card*(L*(2*(2*n+(collisions S m).card))) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))

#print axioms pieces_square_sum
#print axioms pieces_mass
#print axioms pieces_half
end Credit357
