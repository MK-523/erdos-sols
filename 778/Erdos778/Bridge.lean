/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Erdos778.Game
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! Adapted from FormalConjectures/ErdosProblems/778.lean at ba098c2f3af17e98e35a4a5f0ed8f207ef4be685.
The definitions below through BiasedFirstWins and the board cardinality proof
are from that file. We specialize the game and prove the translation to Force. -/
namespace Erdos778

/-- The edges of the complete graph $K_n$ on `Fin n`. -/
abbrev boardEdges (n : ℕ) : Finset (Sym2 (Fin n)) := (⊤ : SimpleGraph (Fin n)).edgeFinset

theorem card_boardEdges (n : ℕ) : (boardEdges n).card = n.choose 2 := by
  rw [boardEdges, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

/--
`FirstWins n p q win fuel firstToMove red blue` says that the first player can force
`win red' blue'`, where `red'` and `blue'` are the final edge sets of the first and the second
player, starting from the position in which they have claimed `red` and `blue`.

On a turn of the first player (`firstToMove = true`) the first player chooses `min p k` of the
`k` unclaimed edges; on a turn of the second player they choose `min q k` of them. The first
player needs one choice that works, and must win against every choice of the second player.
The game ends when every edge is claimed. Starting with `fuel` equal to the number of edges is
enough when `1 ≤ p` and `1 ≤ q`, because every move then claims at least one edge.

The second player wins exactly when `FirstWins` fails: the game is finite, so the second player
then has a strategy that forces `¬ win red' blue'`.
-/
def FirstWins (n p q : ℕ) (win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop) :
    ℕ → Bool → Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop
  | 0, _, red, blue => win red blue
  | fuel + 1, firstToMove, red, blue =>
    let free := boardEdges n \ (red ∪ blue)
    if free = ∅ then win red blue
    else if firstToMove then
      ∃ S ⊆ free, S.card = min p free.card ∧ FirstWins n p q win fuel false (red ∪ S) blue
    else
      ∀ S ⊆ free, S.card = min q free.card → FirstWins n p q win fuel true red (blue ∪ S)

/-- The first player wins the biased game on $K_n$ with `p` edges per first-player turn, `q`
edges per second-player turn, and winning condition `win` for the first player. -/
def BiasedFirstWins (n p q : ℕ)
    (win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop) : Prop :=
  FirstWins n p q win (boardEdges n).card true ∅ ∅


open Finset

abbrev Edge (n : ℕ) := Sym2 (Fin n)
variable {n : ℕ}

def after (w : Goal (Edge n)) (r b : Finset (Edge n)) : Goal (Edge n) :=
  fun a c => w (r ∪ a) (b ∪ c)

theorem firstWins_iff (w : Goal (Edge n)) (k : ℕ) (turn : Bool)
    (r b : Finset (Edge n)) (hs : (boardEdges n \ (r ∪ b)).card = k) :
    FirstWins n 1 1 w k turn r b ↔ Force k turn (boardEdges n \ (r ∪ b)) (after w r b) := by
  induction k generalizing turn r b with
  | zero => simp [FirstWins, Force, after]
  | succ k ih =>
    let U := boardEdges n \ (r ∪ b)
    have ne : U ≠ ∅ := (card_pos.mp (show 0 < U.card by unfold U; omega)).ne_empty
    have size (x : Edge n) (hx : x ∈ U) : (U.erase x).card = k := by
      rw [card_erase_of_mem hx]
      unfold U
      omega
    rw [FirstWins]
    rw [if_neg ne]
    cases turn with
    | true =>
      simp only [↓reduceIte, hs, Nat.min_eq_left (Nat.succ_pos k), Force]
      have eq (x : Edge n) (hx : x ∈ U) :
          FirstWins n 1 1 w k false (r ∪ {x}) b ↔
            Force k false (U.erase x) (takeL (after w r b) x) := by
        have he : boardEdges n \ (r ∪ {x} ∪ b) = U.erase x := by
          ext y; simp [U]; grind
        have hp : after w (r ∪ {x}) b = takeL (after w r b) x := by
          funext a c
          simp [after, takeL]
        rw [ih false _ _ (by rw [he]; exact size x hx), he, hp]
      constructor
      · rintro ⟨S, hS, hcard, h⟩
        obtain ⟨x,rfl⟩ := card_eq_one.mp hcard
        exact ⟨x,singleton_subset_iff.mp hS,(eq x (singleton_subset_iff.mp hS)).mp h⟩
      · rintro ⟨x,hx,h⟩
        exact ⟨{x}, singleton_subset_iff.mpr hx, card_singleton _, (eq x hx).mpr h⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, hs, Nat.min_eq_left (Nat.succ_pos k), Force]
      have eq (x : Edge n) (hx : x ∈ U) :
          FirstWins n 1 1 w k true r (b ∪ {x}) ↔
            Force k true (U.erase x) (takeR (after w r b) x) := by
        have he : boardEdges n \ (r ∪ (b ∪ {x})) = U.erase x := by
          ext y; simp [U]; grind
        have hp : after w r (b ∪ {x}) = takeR (after w r b) x := by
          funext a c
          simp [after, takeR]
        rw [ih true _ _ (by rw [he]; exact size x hx), he, hp]
      constructor
      · intro h x hx
        exact (eq x hx).mp (h {x} (singleton_subset_iff.mpr hx) (card_singleton x))
      · intro h S hS hcard
        obtain ⟨x,rfl⟩ := card_eq_one.mp hcard
        exact (eq x (singleton_subset_iff.mp hS)).mpr (h x (singleton_subset_iff.mp hS))

theorem unbiased_iff (w : Goal (Edge n)) :
    BiasedFirstWins n 1 1 w ↔ Force (boardEdges n).card true (boardEdges n) w := by
  have h := firstWins_iff w (boardEdges n).card true ∅ ∅ (by simp)
  have hz : after w ∅ ∅ = w := by funext a b; simp [after]
  rw [hz] at h
  simpa only [BiasedFirstWins, empty_union, sdiff_empty] using h

end Erdos778

