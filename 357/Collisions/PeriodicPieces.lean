import Periodic
import Pieces

/-! An aligned stretch with periodic first differences becomes an arithmetic
progression of block sums. All counts below refer to the original list. -/
namespace Credit357
open Finset
set_option maxHeartbeats 2800000
variable {S : ℕ → ℕ} {m n L h : ℕ} {U : Finset ℕ} {w : ℕ → ℕ}

def PeriodicPieces (S : ℕ → ℕ) (m h : ℕ) (U : Finset ℕ) (w : ℕ → ℕ) : Prop :=
  (∀ l ∈ U, l+w l+2 ≤ m/h) ∧
  (∀ l ∈ U, ∀ k ∈ U, l < k → l+w l+2 ≤ k) ∧
  ∀ l ∈ U, ∃ D : ℕ, 0 < D ∧ ∀ j, h*l ≤ j → j+h < h*(l+w l+2) →
    termAt S (j+h) = termAt S j + D

theorem periodic_mass (g : Increasing S m n) (hp : 0 < h)
    (pieces : PeriodicPieces S m h U w) (sq : 6400*(h*n) ≤ L*L) :
    (∑ l ∈ U, w l)^2 ≤ U.card*(L*(2*(h*n)+(collisions S m).card)) := by
  obtain ⟨inside,apart,period⟩ := pieces
  have grouped : ArithmeticPieces (stride S h) (m/h) U w := by
    refine ⟨inside,apart,?_⟩
    intro l hl
    obtain ⟨D,dp,step⟩ := period l hl
    exact ⟨_,_,Nat.mul_pos hp dp,periodic_group g hp (inside l hl) step⟩
  exact (pieces_mass (stride_increasing g hp) grouped sq).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add (le_refl _) (stride_bound g hp))))

theorem periodic_half (g : Increasing S m n) (hp : 0 < h)
    (pieces : PeriodicPieces S m h U w) (sq : 6400*(h*n) ≤ L*L)
    (mass : U.card*(L*(4*(h*n)+m+1)) < 2*(∑ l ∈ U, w l)^2) :
    m+1 < 2*(collisions S m).card := by
  by_contra! few
  apply Nat.not_lt_of_ge _ mass
  calc
    _ ≤ 2*(U.card*(L*(2*(h*n)+(collisions S m).card))) :=
      Nat.mul_le_mul_left _ (periodic_mass g hp pieces sq)
    _ = U.card*(L*(2*(2*(h*n)+(collisions S m).card))) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))

#print axioms periodic_mass
#print axioms periodic_half
end Credit357
