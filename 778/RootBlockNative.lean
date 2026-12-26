import Erdos778.RootBlock

namespace Erdos778.RootBlock
set_option maxHeartbeats 0
set_option maxRecDepth 10000

private def witness := Replay.parseRows 11 (include_str "Rooted/block.txt")
theorem block_eleven :
    Force (boardEdges 11).card true (boardEdges 11) (fun a _ => Hits a) := by
  apply sound (t := witness)
  native_decide

#print axioms block_eleven
end Erdos778.RootBlock
