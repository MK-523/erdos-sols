import Erdos778.Clique
import Erdos778.Test

/-! # Combining a smaller board with a paired set of extra cells

In the large-board game, the second player aims at P. In the subgame
on the embedded board, the first player aims at Q. Play these strategies
against each other, answering each move outside the subgame with its
mate. If the subgame ends with the large-board first player to move,
strategy stealing lets us finish the remaining pairs in the other order. -/

namespace Erdos778.Jump
open Finset

variable {E F : Type} [DecidableEq E] [DecidableEq F]
variable {f : E → F} {j : F → F} {S : Finset E} {U A B : Finset F}
variable {P : Goal F} {Q : Goal E}

/-- The map j partitions U into pairs of distinct cells. -/
def Paired (j : F → F) (U : Finset F) : Prop :=
  ∀ x ∈ U, j x ∈ U ∧ j (j x) = x ∧ j x ≠ x

/-- Each pair has one red cell in A and the other cell in B. -/
structure Split (j : F → F) (U A B : Finset F) : Prop where
  sub : A ⊆ U
  opposite : ∀ x ∈ U, x ∈ A ↔ j x ∉ A
  blue : ∀ x ∈ U, x ∉ A → x ∈ B

private theorem Paired.erase (h : Paired j U) {x : F} (hx : x ∈ U) :
    Paired j ((U.erase x).erase (j x)) := by
  intro z hz
  simp only [mem_erase] at hz
  obtain ⟨h1,h2,h3⟩ := h z hz.2.2
  have hi := (h x hx).2.1
  refine ⟨?_,h2,h3⟩
  simp only [mem_erase]
  grind

private theorem Split.restore {x : F} (h : Paired j U) (hx : x ∈ U)
    (g : Split j ((U.erase x).erase (j x)) A B) :
    Split j U (insert x A) (insert (j x) B) := by
  have hsub (z : F) (hz : z ∈ A) := g.sub hz
  obtain ⟨hj,hi,hn⟩ := h x hx
  have hja : j x ∉ A := fun hz => (mem_erase.mp (hsub _ hz)).1 rfl
  constructor
  · intro z hz
    rcases mem_insert.mp hz with rfl | h'
    · exact hx
    exact (mem_erase.mp (mem_erase.mp (hsub _ h')).2).2
  · intro z hz
    by_cases he : z = x
    · subst z
      simp [hn,hja]
    by_cases he' : z = j x
    · subst z
      simp [hi,hn,hja]
    have nj : j z ≠ x := fun eq => he' ((h z hz).2.1.symm.trans (congrArg j eq))
    simpa only [mem_insert,he,nj,false_or] using
      g.opposite z (mem_erase.mpr ⟨he',mem_erase.mpr ⟨he,hz⟩⟩)
  · intro z hz hnz
    by_cases he : z = j x
    · exact mem_insert.mpr (Or.inl he)
    have h' := not_or.mp (mt mem_insert.mpr hnz)
    exact mem_insert_of_mem (g.blue z (mem_erase.mpr ⟨he,mem_erase.mpr ⟨h'.1,hz⟩⟩) h'.2)

private theorem erase_core (hf : Function.Injective f) (hd : Disjoint (S.image f) U)
    {x : E} (hx : x ∈ S) :
    (S.erase x).image f ∪ U = (S.image f ∪ U).erase (f x) := by
  have hn := disjoint_left.mp hd (mem_image_of_mem f hx)
  ext z
  simp only [mem_union,mem_image,mem_erase]
  constructor
  · rintro (⟨w,⟨hne,hw⟩,rfl⟩ | hu)
    · exact ⟨hf.ne hne, Or.inl ⟨w,hw,rfl⟩⟩
    exact ⟨fun he => hn (he ▸ hu),Or.inr hu⟩
  · rintro ⟨hne, (⟨w,hw,rfl⟩ | hu)⟩
    · exact Or.inl ⟨w,⟨fun h => hne (congrArg f h),hw⟩,rfl⟩
    exact Or.inr hu

omit [DecidableEq E] in
private theorem erase_extra (hd : Disjoint (S.image f) U) {x : F} (hx : x ∈ U) :
    S.image f ∪ U.erase x = (S.image f ∪ U).erase x := by
  have hn := disjoint_right.mp hd hx
  ext z
  simp only [mem_union,mem_erase]
  grind

def Compatible (f : E → F) (j : F → F) (U : Finset F) (P : Goal F) (Q : Goal E) : Prop :=
  ∃ c d A B, Split j U A B ∧ P (d.image f ∪ A) (c.image f ∪ B) ∧ Q c d

/-- Interleave two strategies. The paired part of the board imposes no
restriction on the first player's strategy in the smaller game. -/
theorem interleave (hf : Function.Injective f) (hd : Disjoint (S.image f) U)
    (hj : Paired j U) (hp : Favorable P) {t : Bool}
    (ha : Force (S.image f ∪ U).card t (S.image f ∪ U) P)
    (hb : Force S.card (!t) S Q) : Compatible f j U P Q := by
  generalize hk : (S.image f ∪ U).card = k at ha
  induction k using Nat.strongRecOn generalizing S U t P Q with
  | ind k ih =>
    cases k with
    | zero =>
      have he := card_eq_zero.mp hk
      simp only [union_eq_empty,image_eq_empty] at he
      obtain ⟨rfl,rfl⟩ := he
      refine ⟨∅,∅,∅,∅,⟨by simp,by simp,by simp⟩,?_,?_⟩
      · simpa only [image_empty,empty_union] using (show P ∅ ∅ from ha)
      · simpa only [card_empty,Force] using hb
    | succ k =>
      have choice : ∃ t' : Bool, Force (k+1) t' (S.image f ∪ U) P ∧
          Force S.card (!t') S Q ∧ (t' = false → S.Nonempty) := by
        by_cases h : S.Nonempty
        · exact ⟨t,ha,hb,fun _ => h⟩
        rw [not_nonempty_iff_eq_empty] at h
        subst S
        refine ⟨true,?_,by simpa only [card_empty,Force] using hb,by simp⟩
        cases t with
        | false => exact steal hk hp ha
        | true => exact ha
      obtain ⟨turn,hA,hB,nonempty⟩ := choice
      have coreStep (x : E) (_hx : x ∈ S) :
          Disjoint ((S.erase x).image f) U :=
        hd.mono_left (image_subset_image (erase_subset x S))
      have coreSize (x : E) (hx : x ∈ S) :
          ((S.erase x).image f ∪ U).card = k := by
        rw [erase_core hf hd hx,card_erase_of_mem
          (mem_union.mpr (Or.inl (mem_image_of_mem f hx))),hk,Nat.add_sub_cancel]
      cases turn with
      | false =>
        have ns := nonempty rfl
        generalize hs : S.card = l at hB
        cases l with
        | zero => exact False.elim (ns.ne_empty (card_eq_zero.mp hs))
        | succ l =>
          rw [Bool.not_false,Force] at hB
          obtain ⟨x,hx,g⟩ := hB
          rw [Force] at hA
          have w := hA (f x) (mem_union.mpr (Or.inl (mem_image_of_mem f hx)))
          rw [← erase_core hf hd hx] at w
          have hl : (S.erase x).card = l := by rw [card_erase_of_mem hx,hs,Nat.add_sub_cancel]
          rw [← hl] at g
          obtain ⟨c,d,A,B,split,hp',hq'⟩ :=
            ih k (Nat.lt_succ_self k) (t := true) (coreStep x hx) hj (hp.right (f x)) g (coreSize x hx) w
          refine ⟨insert x c,d,A,B,split,?_,hq'⟩
          rw [image_insert,insert_union]
          exact hp'
      | true =>
        rw [Force] at hA
        obtain ⟨z,hz,w⟩ := hA
        rcases mem_union.mp hz with hcore | hextra
        · obtain ⟨x,hx,rfl⟩ := mem_image.mp hcore
          rw [← erase_core hf hd hx] at w
          have hl : S.card = (S.erase x).card+1 := by
            rw [card_erase_of_mem hx]
            have := card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
            omega
          rw [Bool.not_true,hl,Force] at hB
          obtain ⟨c,d,A,B,split,hp',hq'⟩ :=
            ih k (Nat.lt_succ_self k) (t := false) (coreStep x hx) hj (hp.left (f x)) (hB x hx) (coreSize x hx) w
          refine ⟨c,insert x d,A,B,split,?_,hq'⟩
          rw [image_insert,insert_union]
          exact hp'
        · rw [← erase_extra hd hextra] at w
          have hjz : j z ∈ U.erase z := mem_erase.mpr ⟨(hj z hextra).2.2,(hj z hextra).1⟩
          have hd' := hd.mono_right (erase_subset z U)
          have hmem : j z ∈ S.image f ∪ U.erase z := mem_union.mpr (Or.inr hjz)
          have hk' : (S.image f ∪ U.erase z).card = k := by
            rw [erase_extra hd hextra,card_erase_of_mem hz,hk,Nat.add_sub_cancel]
          cases k with
          | zero => exact False.elim (notMem_empty _ (card_eq_zero.mp hk' ▸ hmem :
              j z ∈ (∅ : Finset F)))
          | succ l =>
            rw [Force] at w
            have w' := w _ hmem
            rw [←erase_extra hd' hjz] at w'
            have size : (S.image f ∪ (U.erase z).erase (j z)).card = l := by
              rw [erase_extra hd' hjz,card_erase_of_mem hmem,hk',Nat.add_sub_cancel]
            obtain ⟨c,d,A,B,split,hp',hq'⟩ := ih l (by omega)
              (hd'.mono_right (erase_subset _ _)) (hj.erase hextra)
              ((hp.left z).right (j z)) hB size w'
            refine ⟨c,d,insert z A,insert (j z) B,split.restore hj hextra,?_,hq'⟩
            rw [union_insert,union_insert]
            exact hp'

end Erdos778.Jump


/-! # Separating two vertices from the complete graph

After the opening uv, the board consists of the core on the remaining
vertices and the pairs of spokes ux, vx, one pair for each core vertex. -/

namespace Erdos778.Jump
open Finset

variable {n : ℕ} {u v : Fin (n+2)} {f : Fin n → Fin (n+2)}

structure Core (u v : Fin (n+2)) (f : Fin n → Fin (n+2)) : Prop where
  distinct : u ≠ v
  inj : Function.Injective f
  outside : ∀ i, f i ≠ u ∧ f i ≠ v
  covers : ∀ z, z ≠ u → z ≠ v → ∃ i, f i = z

theorem core_exists (h : u ≠ v) : ∃ f : Fin n → Fin (n+2), Core u v f := by
  let C := ((univ : Finset (Fin (n+2))).erase u).erase v
  have hc : C.card = n := by
    unfold C
    rw [card_erase_of_mem (mem_erase.mpr ⟨h.symm,mem_univ _⟩),
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  let g : Fin n ≃ C := (Fintype.equivFinOfCardEq (α := ↥C) (by simpa using hc)).symm
  refine ⟨fun i => (g i).val,h,fun i j he => g.injective (Subtype.ext he),?_,?_⟩
  · intro i
    have hi := (g i).property
    simp only [C,mem_erase] at hi
    exact ⟨hi.2.1,hi.1⟩
  · intro z hu hv
    have hz : z ∈ C := mem_erase.mpr ⟨hv,mem_erase.mpr ⟨hu,mem_univ _⟩⟩
    obtain ⟨i,hi⟩ := g.surjective ⟨z,hz⟩
    exact ⟨i,congrArg Subtype.val hi⟩

def spokes (u v : Fin (n+2)) (f : Fin n → Fin (n+2)) : Finset (Edge (n+2)) :=
  (univ.image fun i => s(u,f i)) ∪ (univ.image fun i => s(v,f i))

def mate (u v : Fin (n+2)) := Sym2.map (⇑(Equiv.swap u v))

theorem left_spoke (u v : Fin (n+2)) (f : Fin n → Fin (n+2)) (i : Fin n) :
    s(u,f i) ∈ spokes u v f :=
  mem_union.mpr (Or.inl (mem_image.mpr ⟨i,mem_univ _,rfl⟩))

theorem right_spoke (u v : Fin (n+2)) (f : Fin n → Fin (n+2)) (i : Fin n) :
    s(v,f i) ∈ spokes u v f :=
  mem_union.mpr (Or.inr (mem_image.mpr ⟨i,mem_univ _,rfl⟩))

theorem Core.left_mate (h : Core u v f) (i : Fin n) :
    mate u v s(u,f i) = s(v,f i) := by
  rw [mate, Sym2.map_mk, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne (h.outside i).1 (h.outside i).2]

theorem Core.right_mate (h : Core u v f) (i : Fin n) :
    mate u v s(v,f i) = s(u,f i) := by
  rw [mate, Sym2.map_mk, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (h.outside i).1 (h.outside i).2]

theorem Core.paired (h : Core u v f) : Paired (mate u v) (spokes u v f) := by
  have hn (i : Fin n) : s(u,f i) ≠ s(v,f i) := by
    have := h.distinct
    rw [Ne,Sym2.eq_iff]
    grind
  intro z hz
  simp only [spokes,mem_union,mem_image,mem_univ,true_and] at hz
  rcases hz with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rw [h.left_mate,h.right_mate]
    exact ⟨right_spoke _ _ _ _,rfl,(hn i).symm⟩
  · rw [h.right_mate,h.left_mate]
    exact ⟨left_spoke _ _ _ _,rfl,hn i⟩

theorem Core.off (h : Core u v f) (i k : Fin n) :
    s(f i,f k) ∉ spokes u v f := by
  have := h.outside i
  have := h.outside k
  simp only [spokes,mem_union,mem_image,mem_univ,true_and,Sym2.eq_iff]
  grind

theorem Core.disjoint (h : Core u v f) (a : Finset (Edge n)) :
    Disjoint (a.image (Sym2.map f)) (spokes u v f) := by
  refine disjoint_left.mpr ?_
  intro z hz
  obtain ⟨e,_,rfl⟩ := mem_image.mp hz
  refine Sym2.inductionOn e (fun i k => ?_)
  rw [Sym2.map_mk]
  exact h.off i k

theorem mem_board {m : ℕ} {x y : Fin m} : s(x,y) ∈ boardEdges m ↔ x ≠ y := by
  rw [boardEdges, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,SimpleGraph.top_adj]

theorem Core.board (h : Core u v f) :
    (boardEdges n).image (Sym2.map f) ∪ spokes u v f =
      (boardEdges (n+2)).erase s(u,v) := by
  apply Subset.antisymm
  · intro e he
    rcases mem_union.mp he with hi | hs
    · obtain ⟨d,hd,rfl⟩ := mem_image.mp hi
      revert hd
      refine Sym2.inductionOn d (fun x y => ?_)
      rw [Sym2.map_mk,mem_board,mem_erase,mem_board]
      intro hn
      refine ⟨?_,h.inj.ne hn⟩
      have := h.outside x
      rw [Ne,Sym2.eq_iff]
      grind
    · simp only [spokes,mem_union,mem_image,mem_univ,true_and] at hs
      rcases hs with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;>
        have := h.outside i <;> rw [mem_erase,mem_board,Ne,Sym2.eq_iff] <;> grind
  · intro e
    refine Sym2.inductionOn e (fun x y => ?_)
    rw [mem_erase,mem_board,Ne,Sym2.eq_iff,mem_union]
    rintro ⟨hne,hxy⟩
    by_cases xu : x = u
    · obtain ⟨i,hi⟩ := h.covers y (by grind) (by grind)
      exact Or.inr (by rw [xu,←hi]; exact left_spoke _ _ _ _)
    by_cases xv : x = v
    · obtain ⟨i,hi⟩ := h.covers y (by grind) (by grind)
      exact Or.inr (by rw [xv,←hi]; exact right_spoke _ _ _ _)
    obtain ⟨i,hi⟩ := h.covers x xu xv
    by_cases yu : y = u
    · exact Or.inr (by rw [yu,←hi,Sym2.eq_swap]; exact left_spoke _ _ _ _)
    by_cases yv : y = v
    · exact Or.inr (by rw [yv,←hi,Sym2.eq_swap]; exact right_spoke _ _ _ _)
    obtain ⟨k,hk⟩ := h.covers y yu yv
    refine Or.inl (mem_image.mpr ⟨s(i,k),mem_board.mpr (by grind),?_⟩)
    rw [Sym2.map_mk,hi,hk]

end Erdos778.Jump

/-! # The extra information in a mirrored pair of stars

A maximum core clique can be extended by an endpoint if its vertices
all have the same spoke color. Any strict win upstairs therefore forces
either a strict win in the core, or a tie in the core separated by a
vertex two-coloring. -/

namespace Erdos778.Jump
open Finset

variable {n : ℕ} {u v : Fin (n+2)} {f : Fin n → Fin (n+2)}
variable {a b : Finset (Edge n)} {A B : Finset (Edge (n+2))}

/-- Some largest clique has constant vertex color. -/
def MonoMax (a : Finset (Edge n)) (C : Fin n → Bool) : Prop :=
  ∃ S : Finset (Fin n), (graphOf a).IsClique ↑S ∧ S.card = score a ∧
    ∃ c, ∀ i ∈ S, C i = c

/-- A vertex two-coloring distinguishes the two families of maximum cliques. -/
def Separates (a b : Finset (Edge n)) : Prop :=
  ∃ C, MonoMax a C ∧ ¬ MonoMax b C

def Shadow (a b : Finset (Edge n)) : Prop :=
  score b < score a ∨ (score b = score a ∧ Separates a b)

theorem MonoMax.mono {C : Fin n → Bool} (h : MonoMax a C)
    (hsub : a ⊆ b) (he : score a = score b) : MonoMax b C := by
  obtain ⟨S,hS,hs,hm⟩ := h
  refine ⟨S,?_,hs.trans he,hm⟩
  intro x hx y hy hn
  exact ⟨hsub (hS hx hy hn).1,hn⟩

theorem shadow_favorable : Favorable (Shadow (n := n)) := by
  intro a b c d hac hdb h
  have ha := score_mono hac
  have hd := score_mono hdb
  by_cases hlt : score d < score c
  · exact Or.inl hlt
  rcases h with hs | ⟨hs,C,h1,h2⟩
  · omega
  exact Or.inr ⟨by omega,C,h1.mono hac (by omega),fun h' => h2 (h'.mono hdb (by omega))⟩

/-- The color records which spoke belongs to the opener. -/
def colors (u : Fin (n+2)) (f : Fin n → Fin (n+2)) (A : Finset (Edge (n+2))) (i : Fin n) :
    Bool := decide (s(u,f i) ∈ A)

theorem colors_true (i : Fin n) : colors u f A i = true ↔ s(u,f i) ∈ A := by
  simp [colors]

theorem colors_false (h : Core u v f) (hs : Split (mate u v) (spokes u v f) A B)
    (i : Fin n) : colors u f A i = false ↔ s(v,f i) ∈ A := by
  have e := hs.opposite _ (right_spoke u v f i)
  rw [h.right_mate] at e
  simp [e,colors]

theorem lift_clique {S : Finset (Fin n)} (hS : (graphOf b).IsClique ↑S) :
    (graphOf (b.image (Sym2.map f) ∪ B)).IsClique ↑(S.image f) := by
  intro x hx y hy hne
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  have hm : s(i,j) ∈ b := (hS hi hj (fun e => hne (congrArg f e))).1
  exact ⟨mem_union.mpr (Or.inl (mem_image.mpr ⟨s(i,j),hm,Sym2.map_mk _ _ _⟩)),hne⟩

theorem lift_score (h : Core u v f) (b : Finset (Edge n)) (B : Finset (Edge (n+2))) :
    score b ≤ score (b.image (Sym2.map f) ∪ B) := by
  obtain ⟨S,hS,hk⟩ := (graphOf b).exists_isNClique_cliqueNum
  have e := (lift_clique (f := f) (B := B) hS).card_le_cliqueNum
  rw [card_image_of_injective _ h.inj,hk] at e
  exact e

theorem blue_extension (h : Core u v f) (hs : Split (mate u v) (spokes u v f) A B)
    (hm : MonoMax b (colors u f A)) :
    score b + 1 ≤ score (b.image (Sym2.map f) ∪ B) := by
  obtain ⟨S,hS,hk,c,hc⟩ := hm
  have e : ∃ z : Fin (n+2), (∀ i, f i ≠ z) ∧ (∀ i ∈ S, s(z,f i) ∈ B) := by
    cases c with
    | false =>
      refine ⟨u,fun i => (h.outside i).1,?_⟩
      intro i hi
      apply hs.blue _ (left_spoke _ _ _ _)
      rw [← colors_true,hc i hi]
      decide
    | true =>
      refine ⟨v,fun i => (h.outside i).2,?_⟩
      intro i hi
      apply hs.blue _ (right_spoke _ _ _ _)
      rw [← colors_false h hs,hc i hi]
      decide
  obtain ⟨z,hz,hb⟩ := e
  have hn : z ∉ S.image f := by
    intro hz'
    obtain ⟨i,_,he⟩ := mem_image.mp hz'
    exact hz i he
  have hx : (graphOf (b.image (Sym2.map f) ∪ B)).IsClique ↑(insert z (S.image f)) := by
    rw [coe_insert]
    apply (lift_clique hS).insert
    intro y hy hne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact ⟨mem_union.mpr (Or.inr (hb i hi)),hne⟩
  have ht := hx.card_le_cliqueNum
  rw [card_insert_of_notMem hn,card_image_of_injective _ h.inj,hk] at ht
  exact ht

/-- If the opening player improved on the core score, a maximum core
clique must be monochromatic, and the improvement is just one. -/
theorem red_extension (hn : 1 ≤ n) (h : Core u v f)
    (hs : Split (mate u v) (spokes u v f) A B)
    (hr : score a < score (insert s(u,v) (a.image (Sym2.map f) ∪ A))) :
    score (insert s(u,v) (a.image (Sym2.map f) ∪ A)) ≤ score a + 1 ∧
      MonoMax a (colors u f A) := by
  let R := insert s(u,v) (a.image (Sym2.map f) ∪ A)
  obtain ⟨T,hT,ht⟩ := (graphOf R).exists_isNClique_cliqueNum
  change T.card = score R at ht
  change score a < score R at hr
  change score R ≤ score a + 1 ∧ _
  let S := univ.filter (fun i => f i ∈ T)
  have memS (i : Fin n) : i ∈ S ↔ f i ∈ T := by simp [S]
  have core : (graphOf a).IsClique ↑S := by
    intro i hi k hk hik
    have edge : s(f i,f k) ∈ R :=
      (hT ((memS i).mp hi) ((memS k).mp hk) (h.inj.ne hik)).1
    rcases mem_insert.mp edge with he | he
    · have := h.outside i
      rw [Sym2.eq_iff] at he
      grind
    rcases mem_union.mp he with he | he
    · obtain ⟨e,he,eq⟩ := mem_image.mp he
      have ee : e = s(i,k) :=
        Sym2.map.injective h.inj (eq.trans (Sym2.map_mk _ _ _).symm)
      rw [ee] at he
      exact ⟨he,hik⟩
    exact False.elim (h.off i k (hs.sub he))
  have spoke (z : Fin (n+2)) (hz : z ∈ T) (hz' : z = u ∨ z = v)
      (i : Fin n) (hi : i ∈ S) : s(z,f i) ∈ A := by
    have hn := h.outside i
    have hu : s(z,f i) ∈ spokes u v f := by
      rcases hz' with rfl | rfl
      · exact left_spoke _ _ _ _
      · exact right_spoke _ _ _ _
    have edge : s(z,f i) ∈ R := (hT hz ((memS i).mp hi) (by grind)).1
    rcases mem_insert.mp edge with he | he
    · rw [Sym2.eq_iff] at he
      grind
    exact (mem_union.mp he).resolve_left (disjoint_right.mp (h.disjoint a) hu)
  have cover (z : Fin (n+2)) (hz : z ∈ T) (hu : z ≠ u) (hv : z ≠ v) :
      z ∈ S.image f := by
    obtain ⟨i,rfl⟩ := h.covers z hu hv
    exact mem_image_of_mem f ((memS i).mpr hz)
  have hsc : S.card ≤ score a := core.card_le_cliqueNum
  have one (z : Fin (n+2)) (htsub : T ⊆ insert z (S.image f)) (c : Bool)
      (hc : ∀ i ∈ S, colors u f A i = c) :
      score R ≤ score a + 1 ∧ MonoMax a (colors u f A) := by
    have hc' := (card_le_card htsub).trans (card_insert_le _ _)
    rw [card_image_of_injective _ h.inj] at hc'
    exact ⟨by omega,S,core,by omega,c,hc⟩
  by_cases hu : u ∈ T
  · by_cases hv : v ∈ T
    · have empty : S = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        have h1 := (colors_true i).mpr (spoke u hu (Or.inl rfl) i hi)
        have h2 := (colors_false h hs i).mpr (spoke v hv (Or.inr rfl) i hi)
        exact Bool.noConfusion (h1.symm.trans h2)
      have bound : T ⊆ ({u,v} : Finset _) := by
        intro z hz
        by_contra hh
        simp only [mem_insert,mem_singleton,not_or] at hh
        have := cover z hz hh.1 hh.2
        simp [empty] at this
      have hcard : T.card ≤ 2 := by
        simpa [h.distinct] using card_le_card bound
      let i : Fin n := ⟨0,hn⟩
      have hi : (graphOf a).IsClique ↑({i} : Finset _) := by
        rw [coe_singleton]
        exact SimpleGraph.isClique_singleton _
      have hi' : ({i} : Finset _).card ≤ score a := hi.card_le_cliqueNum
      rw [card_singleton] at hi'
      exact ⟨by omega,{i},hi,by rw [card_singleton]; omega,colors u f A i,by simp⟩
    · refine one u ?_ true ?_
      · intro z hz
        exact mem_insert.mpr (or_iff_not_imp_left.mpr fun hzu => cover z hz hzu (by grind))
      · intro i hi
        exact (colors_true i).mpr (spoke u hu (Or.inl rfl) i hi)
  · by_cases hv : v ∈ T
    · refine one v ?_ false ?_
      · intro z hz
        exact mem_insert.mpr (or_iff_not_imp_left.mpr fun hzv => cover z hz (by grind) hzv)
      · intro i hi
        exact (colors_false h hs i).mpr (spoke v hv (Or.inr rfl) i hi)
    · have hsub : T ⊆ S.image f := by
        intro z hz
        exact cover z hz (by grind) (by grind)
      have hc := card_le_card hsub
      rw [card_image_of_injective _ h.inj] at hc
      omega

theorem shadow_of_bonus (hn : 1 ≤ n) (h : Core u v f)
    (hs : Split (mate u v) (spokes u v f) A B)
    (hw : bonus s(u,v) (a.image (Sym2.map f) ∪ A) (b.image (Sym2.map f) ∪ B)) :
    Shadow a b := by
  unfold bonus at hw
  by_cases hlt : score b < score a
  · exact Or.inl hlt
  have hblue := lift_score h b B
  obtain ⟨hr,hm⟩ := red_extension (a := a) hn h hs (by omega)
  refine Or.inr ⟨by omega,colors u f A,hm,?_⟩
  intro hb
  have := blue_extension h hs hb
  omega

end Erdos778.Jump

/-! # Distance two and simultaneous clique witnesses

The mirrored-star strategy of Malekshahian and Spiro, Proposition 6
of arXiv:2410.18304, rules out two first-player wins at distance two.
Keeping track of both extra stars also gives a second-player guarantee
on the smaller graph, stated as `shadow_second`. The theorem
`simultaneous` applies this guarantee in both directions at once. -/

namespace Erdos778.Jump
open Finset

variable {n : ℕ}

/-- A first-player win on n+2 vertices implies a second-player guarantee
on n vertices. A tie only counts when a vertex two-coloring gives the
second player a monochromatic maximum clique and the first player none. -/
theorem shadow_second (hn : 1 ≤ n) (h : AliceWinsClique (n+2)) :
    Force (boardEdges n).card false (boardEdges n) Shadow := by
  by_contra hbad
  have q := dual.mp hbad
  obtain ⟨e,he,hw⟩ := winning_opening h
  revert he hw
  refine Sym2.inductionOn e (fun u v => ?_)
  intro he hw
  obtain ⟨f,hf⟩ := core_exists (n := n) (mem_board.mp he)
  rw [←hf.board] at hw
  obtain ⟨b,a,A,B,hs,hr,hq⟩ :=
    interleave (Sym2.map.injective hf.inj) (hf.disjoint (boardEdges n))
      hf.paired (bonus_favorable _) hw q
  exact hq (shadow_of_bonus hn hf hs hr)

/-- The distance-two restriction of Malekshahian and Spiro. -/
theorem distance_two (h : AliceWinsClique n) : ¬ AliceWinsClique (n+2) := by
  intro h'
  have hn : 1 ≤ n := by
    obtain ⟨e,he,_⟩ := winning_opening h
    have hp : 0 < (boardEdges n).card := card_pos.mpr ⟨e,he⟩
    rw [card_boardEdges] at hp
    cases n with
    | zero => simp at hp
    | succ => omega
  rw [AliceWinsClique,unbiased_iff] at h
  obtain ⟨a,b,_,_,_,_,ha,hb⟩ := meet rfl h (shadow_second hn h')
  change score b < score a at ha
  rcases hb with hb | ⟨hb,_⟩ <;> omega

/-- For any prescribed first edge on the smaller board, there must be
a balanced partition with equal clique numbers and two separate colorings.
Each coloring distinguishes one side's family of maximum cliques from
the other, in opposite directions. -/
theorem simultaneous (hn : 1 ≤ n) (h : AliceWinsClique (n+2))
    {e : Edge n} (he : e ∈ boardEdges n) :
    ∃ a b, a ∪ b = boardEdges n ∧ Disjoint a b ∧ e ∈ b ∧
      a.card ≤ b.card ∧ b.card ≤ a.card + 1 ∧ score a = score b ∧
      Separates a b ∧ Separates b a := by
  obtain ⟨a,b,hu,hd,he',h1,h2,ha,hb⟩ :=
    reply_test shadow_favorable (shadow_second hn h) he
  refine ⟨a,b,hu,hd,he',h1,h2,?_⟩
  rcases ha with ha | ⟨ha,sa⟩ <;> rcases hb with hb | ⟨hb,sb⟩
  · omega
  · omega
  · omega
  exact ⟨hb,sa,sb⟩

end Erdos778.Jump
