import SmallNative
import NineNative
import TenNative
import Erdos778.FourThreshold

/-! # The finite interval in 778(i) and the unrooted four-clique threshold -/
namespace Erdos778

theorem three_through_ten (n : ℕ) (lo : 3 ≤ n) (hi : n ≤ 10) :
    ¬ AliceWinsClique n := by
  have h : n ≤ 8 ∨ n = 9 ∨ n = 10 := by omega
  rcases h with h | rfl | rfl
  · exact three_through_eight n lo h
  · exact not_aliceWinsClique_nine
  · exact not_aliceWinsClique_ten

theorem unrooted_four (n : ℕ) (turn : Bool) :
    Force (boardEdges n).card turn (boardEdges n) (fun r _ => 4 ≤ score r) ↔
      10 ≤ n :=
  Rooted.four_threshold block_four_nine build_four_ten

#print axioms three_through_ten
#print axioms unrooted_four
end Erdos778
