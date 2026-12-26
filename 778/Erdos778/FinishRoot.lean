import Erdos778.Rooted
import Erdos778.Five
import Erdos778.Triangle

/-! # The responder can build a four-clique at any chosen vertex for n ≥ 12 -/
namespace Erdos778.Rooted
open Finset

variable {n : ℕ} {y : Fin n}

theorem triangle_to_root {b u : Finset (Edge n)} {U : Finset (Fin n)}
    (sub : U ⊆ neighbors y b) (sz : U.card = 3) (blue : cliqueEdges U ⊆ u) :
    HasRoot y (b ∪ u) := by
  have hy : y ∉ U := by
    intro h
    exact notMem_erase y univ (mem_filter.mp (sub h)).1
  have spoke (i : Fin n) (hi : i ∈ U) : s(y,i) ∈ b := (mem_filter.mp (sub hi)).2
  refine ⟨insert y U,mem_insert_self ..,by rw [card_insert_of_notMem hy,sz],?_⟩
  intro e he
  obtain ⟨⟨i,j⟩,hm,rfl⟩ := mem_image.mp he
  obtain ⟨hi,hj,ne⟩ := mem_offDiag.mp hm
  rcases mem_insert.mp hi with hi | hi
  · change i = y at hi
    subst i
    exact mem_union.mpr (Or.inl (spoke j ((mem_insert.mp hj).resolve_left ne.symm)))
  rcases mem_insert.mp hj with hj | hj
  · change j = y at hj
    subst j
    change s(i,y) ∈ b ∪ u
    rw [Sym2.eq_swap]
    exact mem_union.mpr (Or.inl (spoke i hi))
  · exact mem_union.mpr (Or.inr (blue
      (mem_image.mpr ⟨(i,j),mem_offDiag.mpr ⟨hi,hj,ne⟩,rfl⟩)))

theorem finish_root (y : Fin n) : Finish y := by
  intro r b _ _ hd _ hm
  rw [inter_comm] at hm
  obtain ⟨a,c,d,e,f,nd,sub,h⟩ := five (neighbors y b) r hm
  have free : ∀ i ∈ ({a,c,d,e,f} : Finset (Fin n)), ∀ j ∈ ({a,c,d,e,f} : Finset (Fin n)),
      i ≠ j → s(i,j) ≠ s(e,f) → s(i,j) ∈ remaining r b := by
    intro i hi j hj ne hn
    apply mem_sdiff.mpr
    constructor
    · rw [boardEdges,SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet,SimpleGraph.top_adj]
      exact ne
    · intro he
      rcases mem_union.mp he with hr | hb
      · exact hn (h i hi j hj ne hr)
      · exact disjoint_left.mp hd
          (mem_image.mpr ⟨(i,j),mem_offDiag.mpr ⟨sub hi,sub hj,ne⟩,rfl⟩) hb
  refine adapt rfl ?_ (triangle nd free)
  rintro u v _ _ ⟨U,hu,hc,hb⟩
  exact triangle_to_root (Subset.trans hu sub) hc hb

theorem build_rooted_four (hn : 12 ≤ n) (y : Fin n) :
    Force (boardEdges n).card false (boardEdges n) (fun b _ => HasRoot y b) :=
  can_build hn (finish_root y)

end Erdos778.Rooted
