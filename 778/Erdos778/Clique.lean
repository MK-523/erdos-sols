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
import Erdos778.Bridge
import Erdos778.Pivot
import Erdos778.Dual

/-! The definition AliceWinsClique is taken from Formal Conjectures,
ErdosProblems/778.lean. The goal is recorded as a proposition. -/
namespace Erdos778
open Finset

/-- Alice wins the clique game `Clique(n)`: one edge per turn each, and Alice wins if her
clique number is strictly larger than Bob's. -/
def AliceWinsClique (n : ℕ) : Prop :=
  BiasedFirstWins n 1 1 fun red blue ↦ (graphOf blue).cliqueNum < (graphOf red).cliqueNum

def Question : Prop := ∀ n ≥ 3, ¬ AliceWinsClique n

theorem no_two_clique_lead (n : ℕ) :
    ¬ BiasedFirstWins n 1 1 (fun r b => (graphOf b).cliqueNum + 1 < (graphOf r).cliqueNum) := by
  rw [unbiased_iff]
  exact no_margin_two (boardEdges n) score (fun _ _ h => score_mono h) score_step

variable {n : ℕ}

/-- A possible loss for Bob in which transferring the opening edge
would reverse the strict inequality. Both larger cliques use that edge. -/
def Critical (e : Edge n) (a b : Finset (Edge n)) : Prop :=
  score a = score b ∧ score (insert e a) = score a + 1 ∧
    score (insert e b) = score b + 1 ∧ 2 * score a ≤ n ∧
    ∃ S T : Finset (Fin n), (graphOf (insert e a)).IsNClique (score a + 1) S ∧
      (graphOf (insert e b)).IsNClique (score b + 1) T ∧
      ∃ x y : Fin n, x ≠ y ∧ e = s(x,y) ∧ S ∩ T = {x,y}

theorem critical_of_both {a b : Finset (Edge n)} {e : Edge n} (hd : Disjoint a b)
    (ha : score b < score (insert e a)) (hb : score a < score (insert e b)) :
    Critical e a b := by
  obtain ⟨eq,ha',hb',hs⟩ := pivot hd ha hb
  exact ⟨eq,ha',hb',hs,pivot_cliques hd ha hb⟩

def bonus (e : Edge n) : Goal (Edge n) := fun a b => score b < score (insert e a)

theorem bonus_favorable (e : Edge n) : Favorable (bonus e) := by
  intro a b c d hac hdb h
  exact lt_of_le_of_lt (score_mono hdb)
    (lt_of_lt_of_le h (score_mono (insert_subset_insert e hac)))

/-- No assumption on the answer to Erdős's question is needed.
After e, Bob can ensure that every Alice win is critical. -/
theorem bob_control (e : Edge n) :
    let H := (boardEdges n).erase e
    Force H.card true H (fun b a => score b < score (insert e a) → Critical e a b) := by
  let H := (boardEdges n).erase e
  refine adapt rfl ?_ (match_second (bonus_favorable e) H)
  intro b a _ hd g ha
  exact critical_of_both hd.symm ha (g ha)

/-- Extract an opening and the opponent-to-move continuation. -/
theorem winning_opening (h : AliceWinsClique n) :
    ∃ e ∈ boardEdges n, Force ((boardEdges n).erase e).card false
      ((boardEdges n).erase e) (bonus e) := by
  rw [AliceWinsClique,unbiased_iff] at h
  generalize hs : (boardEdges n).card = k at h
  cases k with
  | zero => simp [Force] at h
  | succ k =>
    rw [Force] at h
    obtain ⟨e,he,g⟩ := h
    refine ⟨e,he,?_⟩
    rw [card_erase_of_mem he,hs,Nat.add_sub_cancel]
    exact g

/-- For a winning opening, a critical outcome exists with each prescribed
first reply in Bob's set, with the exact alternation of move counts. -/
theorem critical_replies (h : AliceWinsClique n) :
    ∃ e ∈ boardEdges n, ∀ f ∈ (boardEdges n).erase e,
    ∃ a b, a ∪ b = (boardEdges n).erase e ∧ Disjoint a b ∧ f ∈ b ∧
      a.card ≤ b.card ∧ b.card ≤ a.card+1 ∧ Critical e a b := by
  obtain ⟨e,he,g⟩ := winning_opening h
  refine ⟨e,he,?_⟩
  intro f hf
  obtain ⟨a,b,hu,hd,hf',hs,ht,ha,hb⟩ := reply_test (bonus_favorable e) g hf
  exact ⟨a,b,hu,hd,hf',hs,ht,critical_of_both hd ha hb⟩

end Erdos778

