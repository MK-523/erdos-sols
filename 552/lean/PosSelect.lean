import ThinPathsBase

namespace E552.Thin

/-- Simultaneous paths whose first links can be deleted while keeping the
last two links. Internal vertices have bounded multiplicity in each role. -/
structure Selection (N : Nat) (G : Rows) (L : List Nat) (X Y Z : Nat → Nat) : Prop where
  path : ∀ i ∈ L, Z i ∈ paths N G (X i) (Y i)
  lower : ∀ v, (L.filter (fun i => decide (mid G (X i) (Z i) = v))).length ≤ 64
  upper : ∀ v, (L.filter (fun i => decide (mid G (Y i) (Z i) = v))).length ≤ 64
  center : ∀ v, (L.filter (fun i => decide (Z i = v))).length ≤ 64
  apart : ∀ i ∈ L, ∀ j ∈ L,
    (X i ≠ Y j ∨ mid G (X i) (Z i) ≠ mid G (Y j) (Z j)) ∧
    (X i ≠ mid G (Y j) (Z j) ∨ mid G (X i) (Z i) ≠ Y j) ∧
    (X i ≠ Z j ∨ mid G (X i) (Z i) ≠ mid G (Y j) (Z j)) ∧
    (X i ≠ mid G (Y j) (Z j) ∨ mid G (X i) (Z i) ≠ Z j)

end E552.Thin
