import Shape
namespace E1189.Seven
open Finset Zones

def A : Finset ℕ := {2,3,4}
def V := A ∪ F ∪ {24}
def Z : Finset ℕ := {7,14,21,28,35,42,56}
def M (r s t : ℕ) : Finset ℕ :=
  (range 24).filter fun x => x%2 ≠ r ∧ x%3 ≠ s ∧ x%4 ≠ t
def bad (r s t e u v w n : ℕ) :=
  (M r s t).filter fun x => score e u v w x < n

set_option maxHeartbeats 200000000
set_option maxRecDepth 60000

theorem cBase : ∀ r ∈ range 3, ∀ s ∈ range 4, ∀ t ∈ range 5,
    (M r s t).card ≤ 5 → r < 2 ∧ s < 3 ∧ t < 4 := by decide +kernel

theorem cScore : ∀ u ∈ range 2, ∀ v ∈ range 4, ∀ w ∈ range 6,
    ((range 24).filter fun x => 5 ≤ score 0 u v w x).card ≤ 3 := by decide +kernel

theorem cSeventeen : ∀ e ∈ insert 0 F, ∀ u ∈ range 2, ∀ v ∈ range 4, ∀ w ∈ range 6,
    ∀ r ∈ range 2, ∀ s ∈ range 3, ∀ t ∈ range 4,
    (bad r s t e u v w 5).card ≤ 2 → (bad r s t e u v w 4).card ≤ 1 →
      e = 0 ∧ 2 ≤ (bad r s t e u v w 5).card := by decide +kernel

end E1189.Seven
