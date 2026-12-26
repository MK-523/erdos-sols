import Erdos778.Clique

/-! # The Ramsey bound R(3,4) ≤ 9 and truncating small scores

In a coloring avoiding both targets, the blue degree is at most three.
The six-vertex triangle bound gives red degree at most five. On nine
vertices every blue degree would therefore be three, violating parity. -/
namespace Erdos778
open Finset SimpleGraph
variable {n : ℕ} {a b : Finset (Edge n)} {S : Finset (Fin n)} {x : Fin n} {k : ℕ}

private def nearby (a : Finset (Edge n)) (S : Finset (Fin n)) (x : Fin n) :=
  S.filter (fun y => (graphOf a).Adj x y)

private def containsClique (a : Finset (Edge n)) (S : Finset (Fin n)) (k : ℕ) : Prop :=
  ∃ T ⊆ S, (graphOf a).IsClique ↑T ∧ k ≤ T.card

private theorem score_bound (h : containsClique a S k) : k ≤ score a := by
  obtain ⟨T, _, hT, hc⟩ := h
  exact hc.trans hT.card_le_cliqueNum

private theorem both_cover (hu : a ∪ b = boardEdges n) {y : Fin n} (hxy : x ≠ y) :
    (graphOf a).Adj x y ∨ (graphOf b).Adj x y := by
  have h : s(x,y) ∈ a ∪ b := by
    rw [hu, boardEdges, mem_edgeFinset, mem_edgeSet, top_adj]
    exact hxy
  exact (mem_union.mp h).imp (fun he => ⟨he,hxy⟩) (fun he => ⟨he,hxy⟩)

private theorem nearby_sizes (hu : a ∪ b = boardEdges n) (hx : x ∈ S) :
    S.card ≤ (nearby a S x).card + (nearby b S x).card + 1 := by
  have h : S.erase x ⊆ nearby a S x ∪ nearby b S x := by
    intro y hy
    obtain ⟨hne, hys⟩ := mem_erase.mp hy
    exact mem_union.mpr ((both_cover hu hne.symm).imp
      (fun ha => mem_filter.mpr ⟨hys,ha⟩) (fun hb => mem_filter.mpr ⟨hys,hb⟩))
  have hle := (card_le_card h).trans (card_union_le _ _)
  rw [card_erase_of_mem hx] at hle
  omega

private theorem clique_larger (hx : x ∈ S) (h : containsClique a (nearby a S x) k) :
    containsClique a S (k+1) := by
  obtain ⟨T, ht, hc, hs⟩ := h
  have hT (y : Fin n) (hy : y ∈ T) : y ∈ S ∧ (graphOf a).Adj x y :=
    mem_filter.mp (ht hy)
  have hn : x ∉ T := fun h => (hT x h).2.ne rfl
  refine ⟨insert x T, insert_subset hx (fun y hy => (hT y hy).1), ?_, ?_⟩
  · rw [coe_insert]
    exact hc.insert (fun y hy _ => (hT y hy).2)
  · rw [card_insert_of_notMem hn]
    omega

private theorem clique_smaller {T : Finset (Fin n)}
    (h : containsClique a (nearby b S x) k) (hs : S ⊆ T) : containsClique a T k := by
  obtain ⟨W,hw,hc,hk⟩ := h
  exact ⟨W,fun _ hy => hs (mem_filter.mp (hw hy)).1,hc,hk⟩

private theorem edge_or_clique (hu : a ∪ b = boardEdges n) (hs : k ≤ S.card) :
    containsClique a S 2 ∨ containsClique b S k := by
  by_cases h : containsClique a S 2
  · exact Or.inl h
  right
  refine ⟨S, Subset.rfl, ?_, hs⟩
  intro u hu' v hv huv
  rcases both_cover hu huv with ha | hb
  · exfalso
    apply h
    refine ⟨{u,v}, insert_subset hu' (singleton_subset_iff.mpr hv), ?_, (card_pair huv).ge⟩
    rw [coe_insert, coe_singleton]
    exact isClique_pair.mpr (fun _ => ha)
  · exact hb

private theorem triangles (hu : a ∪ b = boardEdges n) (hs : 6 ≤ S.card) :
    containsClique a S 3 ∨ containsClique b S 3 := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
  have hsizes := nearby_sizes hu hx
  by_cases h : 3 ≤ (nearby a S x).card
  · rcases edge_or_clique hu h with h1 | h2
    · exact Or.inl (clique_larger hx h1)
    · exact Or.inr (clique_smaller h2 Subset.rfl)
  · have h' : 3 ≤ (nearby b S x).card := by omega
    rcases edge_or_clique ((union_comm b a).trans hu) h' with h1 | h2
    · exact Or.inr (clique_larger hx h1)
    · exact Or.inl (clique_smaller h2 Subset.rfl)

/-- Count each edge once in each direction. -/
private theorem nearby_parity (b : Finset (Edge n)) :
    ∃ m : ℕ, (∑ x : Fin n, (nearby b univ x).card) = m + m := by
  let f (x y : Fin n) : ℕ := if (graphOf b).Adj x y ∧ x < y then 1 else 0
  have splitEdge (x y : Fin n) :
      (if (graphOf b).Adj x y then 1 else 0 : ℕ) = f x y + f y x := by
    dsimp only [f]
    by_cases h : (graphOf b).Adj x y
    · rw [if_pos h]
      rcases lt_or_gt_of_ne h.ne with hl | hl
      · have no : ¬ ((graphOf b).Adj y x ∧ y < x) := fun a => (not_lt_of_ge hl.le) a.2
        rw [if_pos (And.intro h hl), if_neg no]
      · have no : ¬ ((graphOf b).Adj x y ∧ x < y) := fun a => (not_lt_of_ge hl.le) a.2
        rw [if_neg no, if_pos (And.intro h.symm hl)]
    · have no : ¬ ((graphOf b).Adj x y ∧ x < y) := fun a => h a.1
      have no' : ¬ ((graphOf b).Adj y x ∧ y < x) := fun a => h a.1.symm
      rw [if_neg h, if_neg no, if_neg no']
  have hrow (x : Fin n) : (nearby b univ x).card =
      (∑ y : Fin n, f x y) + (∑ y : Fin n, f y x) := by
    rw [nearby, card_eq_sum_ones, sum_filter, ← sum_add_distrib]
    exact sum_congr rfl (fun y _ => splitEdge x y)
  refine ⟨∑ x : Fin n, ∑ y : Fin n, f x y, ?_⟩
  simp_rw [hrow]
  rw [sum_add_distrib]
  exact congrArg (fun z => (∑ x : Fin n, ∑ y : Fin n, f x y) + z) sum_comm

/-- A cover suffices. The colors need not be disjoint. -/
theorem ramsey34_ge (hn : 9 ≤ n) (hu : a ∪ b = boardEdges n) :
    3 ≤ score b ∨ 4 ≤ score a := by
  by_contra h
  have sizes (x : Fin n) : n ≤ 9 ∧ (nearby b univ x).card = 3 := by
    have hx : x ∈ (univ : Finset (Fin n)) := mem_univ x
    have h1 : (nearby a univ x).card < 6 := by
      by_contra! hc
      rcases triangles hu hc with ha | hb
      · exact h (Or.inr (score_bound (clique_larger hx ha)))
      · exact h (Or.inl (score_bound hb))
    have h2 : (nearby b univ x).card < 4 := by
      by_contra! hc
      rcases edge_or_clique ((union_comm b a).trans hu) hc with hb | ha
      · exact h (Or.inl (score_bound (clique_larger hx hb)))
      · exact h (Or.inr (score_bound ha))
    have tot := nearby_sizes hu hx
    rw [card_univ, Fintype.card_fin] at tot
    omega
  have hn' := (sizes ⟨0, by omega⟩).1
  obtain ⟨m,hm⟩ := nearby_parity b
  have hdeg (x : Fin n) := (sizes x).2
  simp only [hdeg, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hm
  omega

theorem ramsey34 {a b : Finset (Edge 9)} (_hd : Disjoint a b)
    (hu : a ∪ b = boardEdges 9) : 3 ≤ score b ∨ 4 ≤ score a :=
  ramsey34_ge (le_refl 9) hu

/-- The direct interface to the terminal score bound at k = 3. -/
theorem ramseyFloor9 (R B : Finset (Edge 9)) (hu : R ∪ B = boardEdges 9)
    (hd : Disjoint R B) : 3 < score R ∨ 3 ≤ score B :=
  (ramsey34 hd hu).symm

theorem score_floor_iff {a b : Finset (Edge 9)} (hd : Disjoint a b)
    (hu : a ∪ b = boardEdges 9) :
    score b < score a ↔ max (score b) 3 < max (score a) 3 := by
  have h := ramsey34 hd hu
  omega

theorem floor_score_iff {a b : Finset (Edge 9)} (hd : Disjoint a b)
    (hu : a ∪ b = boardEdges 9) :
    score b < score a ↔ max 3 (score b) < max 3 (score a) := by
  have h := ramsey34 hd hu
  omega

end Erdos778
