import Erdos778.RootBlock
import Erdos778.RootedEmbed
import Erdos778.FinishRoot

/-! # Exact size thresholds for a four-clique at a designated vertex
The lower bound is conditional only on the certificate checker returning true.
See RootBlockNative.lean for its finite evaluation. -/
namespace Erdos778.Rooted
open Finset
variable {n : ℕ} {t : Replay.Rows 11}

def CanForce (y : Fin n) (first : Bool) : Prop :=
  Force (boardEdges n).card first (boardEdges n) (fun b _ => HasRoot y b)

theorem block_of_check (h : RootBlock.accept t = true) :
    Force (boardEdges 11).card true (boardEdges 11)
      (fun _ b => ¬ HasRoot RootBlock.root b) := by
  refine adapt rfl ?_ (RootBlock.sound h)
  intro a b _ hd hits hroot
  obtain ⟨U,hu,hc,hs⟩ := hroot
  exact hits U hu hc (hd.symm.mono_left hs)

theorem second_iff_of_check (h : RootBlock.accept t = true) (y : Fin n) :
    CanForce y false ↔ 12 ≤ n := by
  refine ⟨?_,fun hn => build_rooted_four hn y⟩
  intro g
  by_contra hn
  have no : Force (boardEdges n).card true (boardEdges n) (fun _ b => ¬ HasRoot y b) :=
    restrict (show n ≤ 11 by omega) (block_of_check h)
  exact (dual (t := false) (P := fun b _ => HasRoot y b)).mpr no g

theorem first_iff_of_check (h : RootBlock.accept t = true) (y : Fin n) :
    CanForce y true ↔ 11 ≤ n := by
  refine ⟨?_,fun hn => can_build_first hn (finish_root y)⟩
  intro g
  by_contra hn
  have no : Force (boardEdges n).card false (boardEdges n) (fun _ b => ¬ HasRoot y b) :=
    restrict_first (show n + 1 ≤ 11 by omega) (block_of_check h)
  exact (dual (t := true) (P := fun b _ => HasRoot y b)).mpr no g

end Erdos778.Rooted
