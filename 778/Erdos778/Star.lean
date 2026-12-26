import Erdos778.Relabel

/-! # A necessary condition on every board with a star deleted
If Alice can win the complete game, the second player can tie on
every board obtained by deleting a nonempty subset of a star. -/
namespace Erdos778
open Finset SimpleGraph
variable {n : ℕ}

private theorem edge_map {e f : Edge n} (he : e ∈ boardEdges n)
    (hf : f ∈ boardEdges n) :
    ∃ p : Equiv.Perm (Fin n), Sym2.map (⇑p) e = f := by
  induction e using Sym2.ind with
  | _ a b =>
    induction f using Sym2.ind with
    | _ x y =>
      rw [boardEdges,mem_edgeFinset,mem_edgeSet,top_adj] at he hf
      let q := Equiv.swap a x
      have ha : q a = x := Equiv.swap_apply_left _ _
      have hb : q b ≠ x := fun h => he (q.injective (ha.trans h.symm))
      refine ⟨q.trans (Equiv.swap (q b) y), ?_⟩
      simp only [Sym2.map_mk,Equiv.trans_apply,ha,Equiv.swap_apply_left]
      rw [Equiv.swap_apply_of_ne_of_ne hb.symm hf]

/-- Every legal opening is available by symmetry. -/
theorem winning_after_any (h : AliceWinsClique n) {e : Edge n} (he : e ∈ boardEdges n) :
    Force ((boardEdges n).erase e).card false ((boardEdges n).erase e) (bonus e) := by
  obtain ⟨f,hf,hwin⟩ := winning_opening h
  obtain ⟨p,hp⟩ := edge_map he hf
  have rename : permute p ((boardEdges n).erase e) = (boardEdges n).erase f := by
    have rw1 (a : Finset (Edge n)) (x : Edge n) : a.erase x = a \ {x} := by
      ext
      simp [and_comm]
    rw [rw1,rw1,permute,image_sdiff _ _ (Sym2.map.injective p.injective),image_singleton,hp]
    exact congrArg (fun t => t \ {f}) (permute_board p)
  rw [← rename] at hwin
  unfold permute at hwin
  rw [card_image_of_injective _ (Sym2.map.injective p.injective)] at hwin
  refine pull _ (Sym2.map.injective p.injective) ?_ hwin
  intro a b hlt
  change score (permute p b) < score (insert f (permute p a)) at hlt
  have hleft : insert f (permute p a) = permute p (insert e a) := by
    rw [permute,permute,image_insert,hp]
  rw [hleft,score_rename,score_rename] at hlt
  exact hlt

def grant (D : Finset (Edge n)) : Goal (Edge n) :=
  fun a b => score b < score (D ∪ a)

theorem grant_favorable (D : Finset (Edge n)) : Favorable (grant D) := by
  intro a b c d hac hdb h
  exact lt_of_le_of_lt (score_mono hdb)
    (lt_of_lt_of_le h (score_mono (union_subset_union (Subset.refl _) hac)))

/-- Granting any nonempty set of edges preserves the second-player guarantee. -/
theorem grant_all (h : AliceWinsClique n) (D : Finset (Edge n))
    (legal : D ⊆ boardEdges n) (ne : D.Nonempty) :
    Force (boardEdges n \ D).card false (boardEdges n \ D) (grant D) := by
  induction D using Finset.induction_on with
  | empty => simp at ne
  | @insert e D he ih =>
    have hmem := legal (mem_insert_self ..)
    by_cases hd : D = ∅
    · subst D
      have eq : boardEdges n \ insert e ∅ = (boardEdges n).erase e := by
        ext
        simp [and_comm]
      rw [eq]
      refine adapt rfl ?_ (winning_after_any h hmem)
      intro a b _ _ g
      simpa only [grant,insert_union,empty_union] using (show score b < score (insert e a) from g)
    have old := ih (fun _ hx => legal (mem_insert_of_mem hx)) (nonempty_iff_ne_empty.mpr hd)
    let S := boardEdges n \ insert e D
    have en : e ∉ S := by simp [S]
    have hu : boardEdges n \ D = insert e S := by
      ext y
      simp only [S,mem_sdiff,mem_insert]
      grind
    rw [hu,card_insert_of_notMem en] at old
    have g := reserve rfl en (grant_favorable D) old
    refine adapt rfl ?_ g
    intro a b _ _ t
    simpa only [takeL,grant,insert_union,union_insert] using t

def AtCenter (x : Fin n) (D : Finset (Edge n)) : Prop :=
  ∀ u v : Fin n, s(u,v) ∈ D → u = x ∨ v = x

theorem star_step {x : Fin n} {D : Finset (Edge n)} (star : AtCenter x D)
    (a : Finset (Edge n)) : score (D ∪ a) ≤ score a + 1 := by
  obtain ⟨S,hS,hc⟩ := (graphOf (D ∪ a)).exists_isNClique_cliqueNum
  have h : (graphOf a).IsClique ↑(S.erase x) := by
    intro u hu v hv huv
    obtain ⟨hux,huS⟩ := mem_erase.mp hu
    obtain ⟨hvx,hvS⟩ := mem_erase.mp hv
    have hm : s(u,v) ∈ D ∪ a := (hS huS hvS huv).1
    exact ⟨(mem_union.mp hm).resolve_left (fun g => (star u v g).elim hux hvx),huv⟩
  have hle : S.card - 1 ≤ score a := pred_card_le_card_erase.trans h.card_le_cliqueNum
  change S.card = score (D ∪ a) at hc
  omega

theorem star_second (h : AliceWinsClique n) {D : Finset (Edge n)} {x : Fin n}
    (legal : D ⊆ boardEdges n) (ne : D.Nonempty) (star : AtCenter x D) :
    Force (boardEdges n \ D).card false (boardEdges n \ D)
      (fun a b => score b ≤ score a ∧
        (score b = score a → score (D ∪ a) = score a + 1)) := by
  refine adapt rfl ?_ (grant_all h D legal ne)
  intro a b _ _ g
  have := star_step star a
  unfold grant at g
  omega

theorem star_replies (h : AliceWinsClique n) {D : Finset (Edge n)} {x : Fin n}
    (legal : D ⊆ boardEdges n) (ne : D.Nonempty) (star : AtCenter x D)
    {f : Edge n} (hf : f ∈ boardEdges n \ D) :
    ∃ a b, a ∪ b = boardEdges n \ D ∧ Disjoint a b ∧ f ∈ b ∧
      a.card ≤ b.card ∧ b.card ≤ a.card+1 ∧ score a = score b ∧
      score (D ∪ a) = score a+1 ∧ score (D ∪ b) = score b+1 := by
  obtain ⟨a,b,hu,hd,hf',hs,ht,ha,hb⟩ :=
    reply_test (grant_favorable D) (grant_all h D legal ne) hf
  refine ⟨a,b,hu,hd,hf',hs,ht,?_⟩
  unfold grant at ha hb
  have sa := star_step star a
  have sb := star_step star b
  omega

end Erdos778
