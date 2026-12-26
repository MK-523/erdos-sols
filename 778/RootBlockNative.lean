import Erdos778.ExactRoot

namespace Erdos778.Rooted
set_option maxHeartbeats 0
set_option maxRecDepth 10000

private def witness := Replay.parseRows 11 (include_str "Rooted/block.txt")
private theorem accepted : RootBlock.accept witness = true := by native_decide

theorem rooted_four_second {n : ℕ} (y : Fin n) :
    CanForce y false ↔ 12 ≤ n := second_iff_of_check accepted y

theorem rooted_four_first {n : ℕ} (y : Fin n) :
    CanForce y true ↔ 11 ≤ n := first_iff_of_check accepted y

#print axioms rooted_four_second
#print axioms rooted_four_first
end Erdos778.Rooted
