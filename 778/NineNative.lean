import Erdos778.Replay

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

theorem not_aliceWinsClique_nine : ¬ AliceWinsClique 9 := by
  apply replay_sound (t := witness)
  native_decide

#print axioms not_aliceWinsClique_nine
end Erdos778
