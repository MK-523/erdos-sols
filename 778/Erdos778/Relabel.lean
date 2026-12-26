import Erdos778.Nine

/-! # Validating matches of positions by vertex relabeling -/
namespace Erdos778
open Finset

/-- Pull a strategy back through an injective renaming of the free cells. -/
theorem pull {E : Type} [DecidableEq E] (f : E → E) (hf : Function.Injective f)
    {S : Finset E} {P Q : Goal E} {t : Bool} {k : ℕ}
    (rel : ∀ a b, Q (a.image f) (b.image f) → P a b)
    (h : Force k t (S.image f) Q) : Force k t S P := by
  induction k generalizing S P Q t with
  | zero =>
    apply rel ∅ ∅
    simpa only [image_empty] using (show Q ∅ ∅ from h)
  | succ k ih =>
    have er (x : E) : (S.image f).erase (f x) = (S.erase x).image f := by
      ext y
      simp only [mem_erase, mem_image]
      constructor
      · rintro ⟨hn,z,hz,rfl⟩
        exact ⟨z,⟨fun eq => hn (congrArg f eq),hz⟩,rfl⟩
      · rintro ⟨z,⟨hne,hz⟩,rfl⟩
        exact ⟨fun eq => hne (hf eq), z,hz,rfl⟩
    cases t with
    | true =>
      rw [Force] at h
      rw [Force]
      obtain ⟨y,hy,g⟩ := h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      rw [er] at g
      refine ⟨x,hx,ih ?_ g⟩
      intro a b
      simpa only [takeL,image_insert] using rel (insert x a) b
    | false =>
      rw [Force] at h
      rw [Force]
      intro x hx
      have g := h (f x) (mem_image_of_mem f hx)
      rw [er] at g
      refine ih ?_ g
      intro a b
      simpa only [takeR,image_insert] using rel a (insert x b)

variable {n : ℕ}

/-- Bob's perspective on the remaining graph. -/
def Defend (r b : Finset (Edge n)) (turn : Bool) : Prop :=
  Force (remaining r b).card turn (remaining r b)
    (fun u v => score (r ∪ v) ≤ score (b ∪ u))

theorem defend_iff (r b : Finset (Edge n)) (turn : Bool) :
    Defend r b turn ↔ ¬ FirstWins n 1 1 (fun R B => score B < score R)
      (remaining r b).card (!turn) r b := by
  rw [firstWins_iff _ _ _ _ _ rfl,dual,Bool.not_not]
  simp only [Defend,after,remaining,not_lt]

theorem defend_start (n : ℕ) :
    Defend (n := n) ∅ ∅ false ↔ ¬ AliceWinsClique n := by
  rw [defend_iff]
  simp only [remaining,empty_union,sdiff_empty,Bool.not_false,AliceWinsClique,BiasedFirstWins,score]

abbrev permute (p : Equiv.Perm (Fin n)) (a : Finset (Edge n)) :=
  a.image (Sym2.map (⇑p))

theorem permute_board (p : Equiv.Perm (Fin n)) :
    permute p (boardEdges n) = boardEdges n := by
  apply eq_of_subset_of_card_le _ (by
    unfold permute
    rw [card_image_of_injective _ (Sym2.map.injective p.injective)])
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  revert hy
  refine Sym2.inductionOn y (fun a b => ?_)
  simp only [boardEdges,SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet,
    SimpleGraph.top_adj,Sym2.map_mk]
  exact fun hn => fun he => hn (p.injective he)

theorem score_rename_le (p : Equiv.Perm (Fin n)) (a : Finset (Edge n)) :
    score a ≤ score (permute p a) := by
  obtain ⟨S,hS,hs⟩ := (graphOf a).exists_isNClique_cliqueNum
  have h : (graphOf (permute p a)).IsClique ↑(S.image p) := by
    intro x hx y hy hne
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    have hm : s(u,v) ∈ a := (hS hu hv (fun he => hne (congrArg p he))).1
    exact ⟨mem_image.mpr ⟨s(u,v),hm,Sym2.map_mk _ _ _⟩,hne⟩
  have hl := h.card_le_cliqueNum
  rw [card_image_of_injective _ p.injective,hs] at hl
  exact hl

theorem score_rename (p : Equiv.Perm (Fin n)) (a : Finset (Edge n)) :
    score (permute p a) = score a := by
  have h := score_rename_le p.symm (permute p a)
  have eq : Sym2.map (⇑p.symm) ∘ Sym2.map (⇑p) = id := by
    funext e
    refine Sym2.inductionOn e (fun x y => ?_)
    simp [Sym2.map_mk]
  unfold permute at h
  rw [image_image,eq,image_id] at h
  exact le_antisymm h (score_rename_le p a)

theorem remaining_perm (p : Equiv.Perm (Fin n)) (r b : Finset (Edge n)) :
    remaining (permute p r) (permute p b) = permute p (remaining r b) := by
  unfold remaining permute
  have h := permute_board p
  unfold permute at h
  rw [image_sdiff _ _ (Sym2.map.injective p.injective),image_union,h]

theorem defend_perm (p : Equiv.Perm (Fin n)) {r b : Finset (Edge n)} {turn : Bool}
    (h : Defend (permute p r) (permute p b) turn) : Defend r b turn := by
  unfold Defend at *
  rw [remaining_perm,card_image_of_injective _ (Sym2.map.injective p.injective)] at h
  refine pull _ (Sym2.map.injective p.injective) ?_ h
  intro x y
  unfold permute
  rw [← image_union,← image_union,score_rename p,score_rename p]
  exact id

end Erdos778

