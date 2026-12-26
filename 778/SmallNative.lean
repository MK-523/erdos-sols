import Erdos778.Replay

/-! Generate the six data files with Small/generate.js first.
Each native_decide invocation uses the compiler to evaluate one table. -/
namespace Erdos778
open Replay
set_option maxHeartbeats 0
set_option maxRecDepth 10000

private def witness3 : Rows 3 := parseRows 3 (include_str "Small/k3.txt")

theorem not_aliceWinsClique_3 : ¬ AliceWinsClique 3 := by
  apply replay_sound (t := witness3)
  native_decide

private def witness4 : Rows 4 := parseRows 4 (include_str "Small/k4.txt")

theorem not_aliceWinsClique_4 : ¬ AliceWinsClique 4 := by
  apply replay_sound (t := witness4)
  native_decide

private def witness5 : Rows 5 := parseRows 5 (include_str "Small/k5.txt")

theorem not_aliceWinsClique_5 : ¬ AliceWinsClique 5 := by
  apply replay_sound (t := witness5)
  native_decide

private def witness6 : Rows 6 := parseRows 6 (include_str "Small/k6.txt")

theorem not_aliceWinsClique_6 : ¬ AliceWinsClique 6 := by
  apply replay_sound (t := witness6)
  native_decide

private def witness7 : Rows 7 := parseRows 7 (include_str "Small/k7.txt")

theorem not_aliceWinsClique_7 : ¬ AliceWinsClique 7 := by
  apply replay_sound (t := witness7)
  native_decide

private def witness8 : Rows 8 := parseRows 8 (include_str "Small/k8.txt")

theorem not_aliceWinsClique_8 : ¬ AliceWinsClique 8 := by
  apply replay_sound (t := witness8)
  native_decide

theorem three_through_eight (n : ℕ) (lo : 3 ≤ n) (hi : n ≤ 8) : ¬ AliceWinsClique n := by
  have h : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_aliceWinsClique_3
  · exact not_aliceWinsClique_4
  · exact not_aliceWinsClique_5
  · exact not_aliceWinsClique_6
  · exact not_aliceWinsClique_7
  · exact not_aliceWinsClique_8

#print axioms three_through_eight
end Erdos778
