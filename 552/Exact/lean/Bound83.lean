import Ramsey
import Upper
import W83

namespace E552

/-- The 92-vertex construction refutes the forcing property for 83 leaves. -/
theorem lowerBound83 : ¬ Forces 92 83 := fun h => forces_iff.mp h lower83

theorem forces94 : Forces 94 83 := by
  apply forces_iff.mpr
  rintro ⟨G, h⟩
  have lo := h.high 0 (by decide)
  have hi := twoStep h (d := 11) rfl 0 (by decide)
  omega

/-- The discrete residual problem is deliberately stated independently of Avoid. -/
def NoRegular93 : Prop :=
  ¬ ∃ G : Rows, Simple 93 G ∧ UniqueCommon 93 G ∧
    ∀ x, x < 93 → (G x).length = 10

theorem reduce83 : RamseyEq 83 93 ↔ NoRegular93 := by
  constructor
  · intro e
    rintro ⟨G,g,u,d⟩
    apply forces_iff.mp e.1
    refine ⟨G,g,u,?_⟩
    intro x hx
    rw [d x hx]
    decide
  · intro no
    apply sandwich lower83
    rintro ⟨G,h⟩
    apply no
    refine ⟨G,h.toSimple,h.unique,?_⟩
    intro x hx
    have lo := h.high x hx
    have hi := twoStep h (d := 10) rfl x hx
    omega

theorem range83 : RamseyEq 83 93 ∨ RamseyEq 83 94 := by
  by_cases h : ExistsAvoid 93 83
  · exact .inr (sandwich h (forces_iff.mp forces94))
  · exact .inl (sandwich lower83 h)

end E552

