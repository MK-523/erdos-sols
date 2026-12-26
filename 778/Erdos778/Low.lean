import Erdos778.Jump
import Erdos778.Replay

/-! # Blocking red five-cliques after the first three moves
Even if the blue edge is ignored, the potential is small. -/
namespace Erdos778.Low
open Finset
abbrev G := Finset (Edge 11)
def five := cliqueTargets 11 5

def estimate (e f : Edge 11) (T : G) : ℕ :=
  2 ^ (10 - ((T.erase e).erase f).card)

def incidence : Bool :=
  let ts := five
  let es := Replay.cellList 11
  decide (boardEdges 11 ⊆ es.toFinset) && es.all fun e => es.all fun f =>
    decide ((ts.map (estimate e f)).sum < 1024)

private theorem cost (e f : Edge 11) (b T : G) :
    targetWeight 10 {e,f} (remaining {e,f} b) T ≤ estimate e f T := by
  unfold targetWeight
  split
  next h =>
    have eq : T ∩ remaining {e,f} b = (T.erase e).erase f := by
      ext x
      simp only [mem_inter,mem_erase]
      constructor
      · rintro ⟨h1,h2⟩
        have hn := (mem_sdiff.mp h2).2
        simp only [mem_union,mem_insert,mem_singleton] at hn
        grind
      · rintro ⟨hn,hn',hx⟩
        exact ⟨hx,(mem_union.mp (h hx)).resolve_left (by simp [hn,hn'])⟩
    rw [eq]
    exact le_rfl
  next => exact Nat.zero_le _

theorem small {e f : Edge 11} (he : e ∈ boardEdges 11) (hf : f ∈ boardEdges 11)
    (b : G) (h : incidence = true) :
    potential 10 {e,f} (remaining {e,f} b) five < 2^10 := by
  simp only [incidence,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  have aux (L : List G) :
      potential 10 {e,f} (remaining {e,f} b) L ≤ (L.map (estimate e f)).sum := by
    induction L with
    | nil => simp [potential]
    | cons T L ih =>
      simp only [potential,List.map_cons,List.sum_cons] at ih ⊢
      exact Nat.add_le_add (cost e f b T) ih
  exact lt_of_le_of_lt (aux _) (h.2 e (List.mem_toFinset.mp (h.1 he)) f (List.mem_toFinset.mp (h.1 hf)))

theorem block {e f : Edge 11} (he : e ∈ boardEdges 11) (hf : f ∈ boardEdges 11)
    (b : G) (h : incidence = true) :
    let S := remaining {e,f} b
    Force S.card true S (fun _ a => score ({e,f} ∪ a) ≤ 4) := by
  intro S
  have d : Disjoint S ({e,f} : G) := by
    have sep : Disjoint S ({e,f} ∪ b) := disjoint_sdiff.symm
    exact sep.mono_right subset_union_left
  refine adapt rfl ?_ (potential_blocks rfl d (small he hf b h))
  intro _ _ _ _ z
  exact score_of_blocked_targets (cliqueTargets_cover 11 5) z

/- A blue graph without a triangle has only red edges between any
two of its neighbors. Count both ends of each blue edge. -/
open SimpleGraph
variable {a b : G}

private def nearby (a : Finset (Edge 11)) (S : Finset (Fin 11)) (x : Fin 11) :=
  S.filter (fun y => (graphOf a).Adj x y)

private def containsClique (a : Finset (Edge 11)) (S : Finset (Fin 11)) (k : ℕ) : Prop :=
  ∃ T ⊆ S, (graphOf a).IsClique ↑T ∧ k ≤ T.card

private theorem score_bound {S : Finset (Fin 11)} {k : ℕ} (h : containsClique a S k) : k ≤ score a := by
  obtain ⟨T, _, hT, hc⟩ := h
  exact hc.trans hT.card_le_cliqueNum

private theorem both_cover {x : Fin 11} (hu : a ∪ b = boardEdges 11) {y : Fin 11} (hxy : x ≠ y) :
    (graphOf a).Adj x y ∨ (graphOf b).Adj x y := by
  have h : s(x,y) ∈ a ∪ b := by
    rw [hu, boardEdges, mem_edgeFinset, mem_edgeSet, top_adj]
    exact hxy
  exact (mem_union.mp h).imp (fun he => ⟨he,hxy⟩) (fun he => ⟨he,hxy⟩)

private theorem clique_larger {x : Fin 11} {S : Finset (Fin 11)} {k : ℕ} (hx : x ∈ S) (h : containsClique a (nearby a S x) k) :
    containsClique a S (k+1) := by
  obtain ⟨T, ht, hc, hs⟩ := h
  have hT (y : Fin 11) (hy : y ∈ T) : y ∈ S ∧ (graphOf a).Adj x y :=
    mem_filter.mp (ht hy)
  have hn : x ∉ T := fun h => (hT x h).2.ne rfl
  refine ⟨insert x T, insert_subset hx (fun y hy => (hT y hy).1), ?_, ?_⟩
  · rw [coe_insert]
    exact hc.insert (fun y hy _ => (hT y hy).2)
  · rw [card_insert_of_notMem hn]
    omega

private theorem edge_or_clique {S : Finset (Fin 11)} {k : ℕ} (hu : a ∪ b = boardEdges 11) (hs : k ≤ S.card) :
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

theorem floor (hu : a ∪ b = boardEdges 11) (many : 23 ≤ b.card)
    (no5 : score a ≤ 4) : 3 ≤ score b := by
  by_contra bad
  have deg (x : Fin 11) : (b.filter (fun e => x ∈ e)).card ≤ 4 := by
    have sub : b.filter (fun e => x ∈ e) ⊆
        (nearby b univ x).image (fun y => s(x,y)) := by
      intro e he
      obtain ⟨hb,hx⟩ := mem_filter.mp he
      have hlegal : e ∈ boardEdges 11 := hu ▸ (mem_union.mpr (Or.inr hb) : e ∈ a ∪ b)
      revert hb hx hlegal
      refine Sym2.inductionOn e (fun u v => ?_)
      intro hb hx hlegal
      have ne := Jump.mem_board.mp hlegal
      simp at hx
      rcases hx with rfl | rfl
      · exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hb,ne⟩,rfl⟩
      · exact mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,by change s(x,u) ∈ b; rw [Sym2.eq_swap]; exact hb,
          ne.symm⟩,Sym2.eq_swap⟩
    have le := (card_le_card sub).trans card_image_le
    by_contra! h
    have hn : 5 ≤ (nearby b univ x).card := by omega
    rcases edge_or_clique ((union_comm b a).trans hu) hn with hb | ha
    · exact bad (score_bound (clique_larger (mem_univ x) hb))
    · have := score_bound ha
      omega
  have twice (e : Edge 11) (he : e ∈ b) :
      (∑ x : Fin 11, if x ∈ e then 1 else 0 : ℕ) = 2 := by
    have legal : e ∈ boardEdges 11 := hu ▸ (mem_union.mpr (Or.inr he) : e ∈ a ∪ b)
    revert legal
    refine Sym2.inductionOn e (fun u v => ?_)
    intro hm
    have eq : univ.filter (fun x : Fin 11 => x ∈ s(u,v)) = {u,v} := by ext; simp
    rw [← sum_filter,← card_eq_sum_ones,eq,card_pair (Jump.mem_board.mp hm)]
  have aux (s : Finset (Fin 11)) : (∑ x ∈ s, (b.filter fun e => x ∈ e).card) ≤ s.card * 4 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s h ih =>
      rw [sum_insert h,card_insert_of_notMem h]
      have := deg x
      omega
  have hsum := aux univ
  have total : (∑ x : Fin 11, (b.filter fun e => x ∈ e).card) = b.card * 2 := by
    have row (x : Fin 11) : (b.filter fun e => x ∈ e).card =
        ∑ e ∈ b, if x ∈ e then 1 else 0 := by rw [card_eq_sum_ones,sum_filter]
    simp_rw [row]
    rw [sum_comm]
    calc
      _ = ∑ _e ∈ b, (2 : ℕ) := Finset.sum_congr rfl twice
      _ = _ := by rw [sum_const,smul_eq_mul]
  rw [total,card_univ,Fintype.card_fin] at hsum
  omega

end Erdos778.Low

/-- Whatever two red edges and one blue edge have been claimed, Alice
cannot force a strict win while excluding the scoreline 4 to 3. -/
theorem must_four {e f g : Edge 11} (he : e ∈ boardEdges 11)
    (hf : f ∈ boardEdges 11) (hg : g ∈ boardEdges 11) (h : incidence = true) :
    let S := remaining {e,f} {g}
    ¬ Force S.card false S (fun a b =>
      score (insert g b) < score ({e,f} ∪ a) ∧
      ¬ (score ({e,f} ∪ a) = 4 ∧ score (insert g b) = 3)) := by
  intro S bad
  obtain ⟨B,A,hu,hd,hc,_,bound,lt,excluded⟩ := meet rfl (block he hf {g} h) bad
  have legal : ({e,f} ∪ {g} : G) ⊆ boardEdges 11 := by
    exact union_subset (insert_subset he (singleton_subset_iff.mpr hf))
      (singleton_subset_iff.mpr hg)
  have full : ({e,f} ∪ A) ∪ insert g B = boardEdges 11 := by
    calc
      _ = ({e,f} ∪ {g}) ∪ (B ∪ A) := by ext; simp only [mem_union,mem_insert,mem_singleton]; grind
      _ = boardEdges 11 := by rw [hu]; exact union_sdiff_of_subset legal
  have hlen : 55 ≤ 3 + (B.card + A.card) := by
    have le := (card_union_le ({e,f} ∪ {g}) (B ∪ A)).trans
      (Nat.add_le_add (card_union_le _ _) (card_union_le _ _))
    have pair : ({e,f} : G).card ≤ 2 := by
      by_cases same : e = f
      · simp [same]
      rw [card_pair same]
    rw [hu,show ({e,f} ∪ {g} : G) ∪ remaining {e,f} {g} = boardEdges 11 from
      union_sdiff_of_subset legal,card_boardEdges,card_singleton] at le
    have h55 : Nat.choose 11 2 = 55 := by decide
    omega
  have le : B.card ≤ (insert g B).card := card_le_card (subset_insert ..)
  have low := floor full (by omega) bound
  exact excluded ⟨by omega,by omega⟩

end Erdos778.Low
