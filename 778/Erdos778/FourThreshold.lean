import Erdos778.RootedEmbed

/-! # The ordinary Maker–Breaker four-clique threshold

Restriction preserves a blocking strategy for either move order.
Consequently a second-player blocker on nine vertices and a second-player
builder on ten vertices determine the answer on every board.
-/

namespace Erdos778.Rooted
open Finset

variable {n m : ℕ} {turn : Bool}

private theorem block_favorable (n : ℕ) :
    Favorable (fun (_ r : Finset (Edge n)) => score r ≤ 3) := by
  intro _ _ _ _ _ sub h
  exact (score_mono sub).trans h

private theorem build_favorable (n : ℕ) :
    Favorable (fun (r _ : Finset (Edge n)) => 4 ≤ score r) := by
  intro _ _ _ _ sub _ h
  exact h.trans (score_mono sub)

private theorem embed_score {f : Fin n → Fin m} (hf : Function.Injective f)
    (a : Finset (Edge n)) : score a ≤ score (a.image (Sym2.map f)) := by
  obtain ⟨S,hS,hk⟩ := (graphOf a).exists_isNClique_cliqueNum
  have h : (graphOf (a.image (Sym2.map f))).IsClique ↑(S.image f) := by
    intro x hx y hy hne
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    have hm : s(u,v) ∈ a := (hS hu hv (fun he => hne (congrArg f he))).1
    exact ⟨mem_image.mpr ⟨s(u,v),hm,Sym2.map_mk _ _ _⟩,hne⟩
  have hl := h.card_le_cliqueNum
  rw [card_image_of_injective _ hf,hk] at hl
  exact hl

/-- Restrict a four-clique blocker to any smaller complete board. -/
theorem restrict_four (hn : n ≤ m)
    (hb : Force (boardEdges m).card turn (boardEdges m) (fun _ r => score r ≤ 3)) :
    Force (boardEdges n).card turn (boardEdges n) (fun _ r => score r ≤ 3) := by
  let f : Fin n → Fin m := fun i => ⟨i.val,lt_of_lt_of_le i.isLt hn⟩
  have hf : Function.Injective f := fun i j he => Fin.ext (congrArg (fun a : Fin m => a.val) he)
  have h := remove_cells (block_favorable m) (image_board hf) hb
  have hm : Force ((boardEdges n).image (Sym2.map f) ∪ ∅).card turn
      ((boardEdges n).image (Sym2.map f) ∪ ∅) (fun _ r => score r ≤ 3) := by
    simpa using h
  by_contra bad
  obtain ⟨a,b,A,B,_,ha,hb'⟩ := Jump.interleave (Sym2.map.injective hf)
    (by simp) (show Jump.Paired id (∅ : Finset (Edge m)) by simp [Jump.Paired])
    (block_favorable m) hm (dual.mp bad)
  exact hb' ((embed_score hf a).trans ((score_mono subset_union_left).trans ha))

private theorem no_builder_iff :
    ¬ Force (boardEdges n).card turn (boardEdges n) (fun r _ => 4 ≤ score r) ↔
      Force (boardEdges n).card (!turn) (boardEdges n) (fun _ r => score r ≤ 3) := by
  rw [dual]
  have eq : (fun (_ r : Finset (Edge n)) => ¬ 4 ≤ score r) =
      (fun _ r => score r ≤ 3) := by
    funext b r
    exact propext (by omega)
  rw [eq]

/-- The two second-player certificates suffice for both move orders.
Only the builder's clique number matters here. -/
theorem four_threshold
    (block9 : Force (boardEdges 9).card false (boardEdges 9) (fun _ r => score r ≤ 3))
    (build10 : Force (boardEdges 10).card false (boardEdges 10) (fun r _ => 4 ≤ score r)) :
    Force (boardEdges n).card turn (boardEdges n) (fun r _ => 4 ≤ score r) ↔ 10 ≤ n := by
  have low (t : Bool) :
      Force (boardEdges 9).card t (boardEdges 9) (fun _ r => score r ≤ 3) := by
    cases t with
    | false => exact block9
    | true => exact steal rfl (block_favorable 9) block9
  have high (t : Bool) :
      Force (boardEdges 10).card t (boardEdges 10) (fun r _ => 4 ≤ score r) := by
    cases t with
    | false => exact build10
    | true => exact steal rfl (build_favorable 10) build10
  constructor
  · intro h
    by_contra hn
    have k : n ≤ 9 := by omega
    exact (no_builder_iff (turn := turn)).mpr (restrict_four k (low (!turn))) h
  · intro hn
    by_contra h
    have blocked := restrict_four hn (no_builder_iff.mp h)
    exact (no_builder_iff (turn := turn)).mpr blocked (high turn)

end Erdos778.Rooted
