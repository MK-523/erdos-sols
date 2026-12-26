import Erdos778.StrongTen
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

theorem ten_four_both :
    Force (boardEdges 10).card false (boardEdges 10)
      (fun b r => 4 ≤ score b ∧ score r ≤ 4) := by
  apply Bits.strong_ten (a02 := witness02) (a04 := witness04)
    (a24 := witness24) (a45 := witness45)
  · rw [← fast_iff]
    exact accepted02
  · rw [← fast_iff]
    exact accepted04
  · rw [← fast_iff]
    exact accepted24
  · rw [← fast_iff]
    exact accepted45

theorem build_four_ten :
    Force (boardEdges 10).card false (boardEdges 10)
      (fun b _ => 4 ≤ score b) := by
  refine adapt rfl ?_ ten_four_both
  intro b r _ _ h
  exact h.1

#print axioms ten_four_both
#print axioms not_aliceWinsClique_ten
end Erdos778
