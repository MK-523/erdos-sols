import Ten02
import Ten04
import Ten24
import Ten45
import Erdos778.Openings
import Erdos778.ExecAgree

namespace Erdos778
theorem not_aliceWinsClique_ten : ¬ AliceWinsClique 10 := by
  apply Bits.openings
  · apply Bits.opening_sound (a := witness02)
    rw [← fast_iff]
    exact accepted02
  · apply Bits.opening_sound (a := witness04)
    rw [← fast_iff]
    exact accepted04
  · apply Bits.opening_sound (a := witness24)
    rw [← fast_iff]
    exact accepted24
  · apply Bits.opening_sound (a := witness45)
    rw [← fast_iff]
    exact accepted45

#print axioms not_aliceWinsClique_ten
end Erdos778
