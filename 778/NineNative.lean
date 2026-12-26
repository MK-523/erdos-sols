import Erdos778.BlockNine

/-!
Run node Weak/generate.js > Weak/k9.txt from the project root first.
The finite Boolean equality uses Lean's native evaluator, which adds
a compiler-trust axiom. The general soundness theorem is independent
of that computation and is checked separately in Audit.lean.
-/
namespace Erdos778
open Replay
set_option maxHeartbeats 0
set_option maxRecDepth 10000

private def witness : Rows 9 := parseRows 9 (include_str "Weak/k9.txt")

private theorem accepted : check witness = true := by native_decide

theorem not_aliceWinsClique_nine : ¬ AliceWinsClique 9 :=
  replay_sound accepted

theorem block_four_nine :
    Force (boardEdges 9).card false (boardEdges 9) (fun _ red => score red ≤ 3) :=
  replay_blocks_four (n := 9) le_rfl accepted

#print axioms not_aliceWinsClique_nine
#print axioms block_four_nine
end Erdos778
