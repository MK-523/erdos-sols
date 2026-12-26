import PosSelect

namespace E552.Thin

/-- No link to be deleted by the first selection is required by the second. -/
def NoConflict (G : Rows) (L : List Nat) (X Y Z W : Nat → Nat) : Prop :=
  ∀ i ∈ L, ∀ j ∈ L,
    (X i ≠ Y j ∨ mid G (X i) (Z i) ≠ mid G (Y j) (W j)) ∧
    (X i ≠ mid G (Y j) (W j) ∨ mid G (X i) (Z i) ≠ Y j) ∧
    (X i ≠ W j ∨ mid G (X i) (Z i) ≠ mid G (Y j) (W j)) ∧
    (X i ≠ mid G (Y j) (W j) ∨ mid G (X i) (Z i) ≠ W j)

end E552.Thin
