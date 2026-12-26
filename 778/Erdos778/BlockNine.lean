import Erdos778.Replay

/-! # Four-clique prevention by strategy replay

For at least nine vertices, each accepted leaf hits every remaining
four-clique target. This yields an absolute bound on the opener's score
even without using the comparison to the responder's clique number.
-/

namespace Erdos778.Replay
open Finset

variable {n : ℕ} {r b : Edges n}

def BlockFour (r b : Edges n) (turn : Bool) : Prop :=
  Force (remaining r b).card turn (remaining r b) (fun _ v => score (r ∪ v) ≤ 3)

private theorem block_red (h : ∀ x ∈ remaining r b, BlockFour (insert x r) b true)
    (hne : remaining r b ≠ ∅) : BlockFour r b false := by
  unfold BlockFour
  generalize hs : (remaining r b).card = k
  cases k with
  | zero => exact False.elim (hne (card_eq_zero.mp hs))
  | succ k =>
    rw [Force]
    intro x hx
    have g := h x hx
    unfold BlockFour at g
    rw [after_red,card_erase_of_mem hx,hs,Nat.add_sub_cancel] at g
    change Force k true ((remaining r b).erase x) (fun _ v => score (r ∪ insert x v) ≤ 3)
    simpa only [insert_union,union_insert] using g

private theorem block_blue {x : Edge n} (hx : x ∈ remaining r b)
    (h : BlockFour r (insert x b) false) : BlockFour r b true := by
  unfold BlockFour at *
  rw [after_blue] at h
  have hs : (remaining r b).card = ((remaining r b).erase x).card+1 := by
    rw [card_erase_of_mem hx]
    have := card_pos.mpr (show (remaining r b).Nonempty from ⟨x,hx⟩)
    omega
  rw [hs,Force]
  exact ⟨x,hx,h⟩

private theorem block_perm (p : Equiv.Perm (Fin n)) {turn : Bool}
    (h : BlockFour (permute p r) (permute p b) turn) : BlockFour r b turn := by
  unfold BlockFour at *
  rw [remaining_perm,card_image_of_injective _ (Sym2.map.injective p.injective)] at h
  refine pull _ (Sym2.map.injective p.injective) ?_ h
  intro x y
  unfold permute
  rw [← image_union,score_rename p]
  exact id

variable [NeZero n]

private theorem block_leaf (hn : 9 ≤ n) (a : Row n) (h : leafOK a = true) :
    BlockFour a.red a.blue false := by
  simp only [leafOK,if_pos hn,fourList_eq,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,hit] at h
  let f : Edge n → Edge n := partner (mates a.data)
  unfold BlockFour
  refine adapt rfl ?_ (force_avoidsPairs f (S := remaining a.red a.blue) rfl)
  intro blue red hu _ hsafe
  refine score_of_blocked_targets (cliqueTargets_cover n 4) ?_
  intro T hT hsub
  have live : Disjoint T a.blue := by
    apply disjoint_left.mpr
    intro e he hb
    rcases mem_union.mp (hsub he) with hr | hr
    · exact disjoint_left.mp h.1.2 hr hb
    have hm : e ∈ remaining a.red a.blue := by
      rw [← hu]
      exact mem_union.mpr (Or.inr hr)
    exact (mem_sdiff.mp hm).2 (mem_union.mpr (Or.inr hb))
  obtain ⟨x,hx,hy,hne,hback⟩ := h.2 T hT live
  have red_of_mem (e : Edge n) (he : e ∈ T \ a.red) : e ∈ red := by
    obtain ⟨hm,hnot⟩ := mem_sdiff.mp he
    exact (mem_union.mp (hsub hm)).resolve_left hnot
  exact hsafe x (red_of_mem x hx) hne hback (red_of_mem (f x) hy)

private theorem block_row (hn : 9 ≤ n) {t : Rows n}
    (ok : ∀ a ∈ t.toList, checkRow t a = true) (a : Row n) (ha : a ∈ t.toList) :
    BlockFour a.red a.blue false := by
  generalize he : (remaining a.red a.blue).card = k
  induction k using Nat.strongRecOn generalizing a with
  | ind k ih =>
    have h := ok a ha
    unfold checkRow at h
    split at h
    · exact block_leaf hn a h
    simp only [nodeOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
    refine block_red ?_ h.1.1
    intro x hx
    obtain ⟨m,hm,hmx⟩ := List.mem_map.mp (List.mem_toFinset.mp (h.1.2 hx))
    subst x
    have good := h.2 m hm
    simp only [moveOK,decide_eq_true_eq] at good
    obtain ⟨hi,hy,hr,hb⟩ := good
    apply block_perm m.p
    apply block_blue hy
    rw [←hr,←hb]
    apply ih _ _ _ (child_mem t m hi) rfl
    rw [hr,hb,after_blue,card_erase_of_mem hy,remaining_perm,
        card_image_of_injective _ (Sym2.map.injective m.p.injective),after_red,
        card_erase_of_mem hx,he]
    have := card_pos.mpr (show (remaining a.red a.blue).Nonempty from ⟨m.x,hx⟩)
    omega

/-- Every accepted certificate on at least nine vertices certifies a
strategy for the responder to prevent all red four-cliques. -/
theorem replay_blocks_four (hn : 9 ≤ n) {t : Rows n} (h : check t = true) :
    Force (boardEdges n).card false (boardEdges n) (fun _ red => score red ≤ 3) := by
  simp only [check,Bool.and_eq_true,List.any_eq_true,List.all_eq_true] at h
  obtain ⟨⟨a,ha,he⟩,ok⟩ := h
  have g := block_row hn ok a ha
  simp only [empty,decide_eq_true_eq] at he
  simpa only [BlockFour,he.1,he.2,remaining,empty_union,sdiff_empty] using g

end Erdos778.Replay
