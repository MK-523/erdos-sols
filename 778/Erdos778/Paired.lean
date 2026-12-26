import Erdos778.BlockNine
import Erdos778.Reverse
import Erdos778.ColorNine

/-! # Alice defeats the core-first paired-spoke rule at eleven vertices

The unrestricted game is left open. The constrained game has Bob open
the nine-vertex core. Alice stays in that core while possible, then uses
the coloring to orient the remaining pairs after Bob's first spare move. -/
namespace Erdos778.Jump
open Finset

theorem shadow_of_block_nine (hb : Force (boardEdges 9).card false (boardEdges 9) (fun _ red => score red ≤ 3)) :
    Force (boardEdges 9).card false (boardEdges 9) Shadow := by
  refine adapt rfl ?_ hb
  intro a b hu hd h
  change score b ≤ 3 at h
  have hr := ramsey34 hd.symm ((union_comm b a).trans hu)
  have ha : 3 ≤ score a := by omega
  by_cases hlt : score b < score a
  · exact Or.inl hlt
  · exact Or.inr ⟨by omega,separates_nine hu hd (by omega) (by omega)⟩

theorem defeats_pairs_of_check {t : Replay.Rows 9} (hc : Replay.check t = true)
    {u v : Fin 11} {f : Fin 9 → Fin 11} (h : Core u v f) :
    Force (boardEdges 9).card false (boardEdges 9) (BeatsPairs u v f) :=
  (core_first_iff h (by decide)).mpr (shadow_of_block_nine (Replay.replay_blocks_four le_rfl hc))

end Erdos778.Jump
