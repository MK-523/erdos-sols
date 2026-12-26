import Erdos778.Jump

/-! # A separating vertex coloring on nine vertices

In any partition of the edges of K₉ into two graphs of clique number
three, the red maximum cliques can be separated from the blue ones.
In fact, the vertices can be covered by four red cliques. The proof
uses the six vertices outside a chosen red triangle. -/

namespace Erdos778.Jump
open Finset

private abbrev V := Fin 9
private abbrev Vertices := Finset V
private abbrev Edges := Finset (Edge 9)

private def Red (a : Edges) (x y : V) := x = y ∨ s(x,y) ∈ a
private def Part (a : Edges) (S : Vertices) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, Red a x y

private def Four (a : Edges) : Prop :=
  ∃ A B C D : Vertices, Part a A ∧ Part a B ∧ Part a C ∧ Part a D ∧
    ∀ z : V, z ∈ A ∨ z ∈ B ∨ z ∈ C ∨ z ∈ D

variable {a b : Edges} {x y z t : V} {S T A B C D : Vertices}

private theorem red_symm (h : Red a x y) : Red a y x := by
  rcases h with h | h
  · exact Or.inl h.symm
  · right
    rw [Sym2.eq_swap]
    exact h

private theorem single (a : Edges) (x : V) : Part a {x} := by
  intro u hu v hv
  exact Or.inl ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm)

private theorem pair (h : Red a x y) : Part a {x,y} := by
  intro u hu v hv
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact Or.inl rfl
  · exact h
  · exact red_symm h
  · exact Or.inl rfl

private theorem triple (hxy : Red a x y) (hxz : Red a x z) (hyz : Red a y z) :
    Part a {x,y,z} := by
  intro u hu v hv
  have := red_symm hxy
  have := red_symm hxz
  have := red_symm hyz
  have refl (i : V) : Red a i i := Or.inl rfl
  simp only [mem_insert,mem_singleton] at hu hv
  grind

private theorem red_clique (h : Part a S) : (graphOf a).IsClique ↑S := by
  intro u hu v hv hn
  exact ⟨(h u hu v hv).resolve_left hn,hn⟩

private theorem blue (hu : a ∪ b = boardEdges 9) (h : ¬ Red a x y) :
    (graphOf b).Adj x y := by
  have hn : x ≠ y := fun e => h (Or.inl e)
  have he : s(x,y) ∈ a ∪ b := by rw [hu,mem_board]; exact hn
  exact ⟨(mem_union.mp he).resolve_left (fun e => h (Or.inr e)),hn⟩

private theorem edge (hu : a ∪ b = boardEdges 9) (hb : score b = 3) (hc : 4 ≤ S.card) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ Red a x y := by
  by_contra h
  have hs : (graphOf b).IsClique ↑S := by
    intro x hx y hy hn
    exact blue hu (fun e => h ⟨x,hx,y,hy,hn,e⟩)
  have : S.card ≤ score b := hs.card_le_cliqueNum
  omega

/-- Four vertices always have a repeated vertex or a red edge. -/
private def Quad (a : Edges) : Prop :=
  ∀ x y z t : V, Red a x y ∨ Red a x z ∨ Red a x t ∨
    Red a y z ∨ Red a y t ∨ Red a z t

private theorem quad (hu : a ∪ b = boardEdges 9) (hb : score b = 3) : Quad a := by
  intro x y z t
  by_contra h
  simp only [not_or] at h
  obtain ⟨hxy,hxz,hxt,hyz,hyt,hzt⟩ := h
  have size : 4 ≤ ({x,y,z,t} : Vertices).card := by
    have h1 : x ≠ y := fun e => hxy (Or.inl e)
    have h2 : x ≠ z := fun e => hxz (Or.inl e)
    have h3 : x ≠ t := fun e => hxt (Or.inl e)
    have h4 : y ≠ z := fun e => hyz (Or.inl e)
    have h5 : y ≠ t := fun e => hyt (Or.inl e)
    have h6 : z ≠ t := fun e => hzt (Or.inl e)
    simp [h1,h2,h3,h4,h5,h6]
  obtain ⟨u,hu',v,hv',hne,hr⟩ := edge hu hb size
  have hr' := red_symm hr
  simp only [mem_insert,mem_singleton] at hu' hv'
  grind

private def Joins (a : Edges) (x : V) (A : Vertices) : Prop := ∀ y ∈ A, Red a x y

private noncomputable def grow (a : Edges) (T A : Vertices) : Vertices := by
  classical
  exact A ∪ T.filter (fun x => Joins a x A)

private theorem grow_iff : x ∈ grow a T A ↔ x ∈ A ∨ x ∈ T ∧ Joins a x A := by
  classical
  simp [grow]

private theorem grow_part (ht : Part a T) (ha : Part a A) : Part a (grow a T A) := by
  intro x hx y hy
  rcases grow_iff.mp hx with hx | ⟨hx,gx⟩ <;>
    rcases grow_iff.mp hy with hy | ⟨hy,gy⟩
  · exact ha _ hx _ hy
  · exact red_symm (gy _ hx)
  · exact gx _ hy
  · exact ht _ hx _ hy

private theorem extendPart (ht : Part a T) (ha : Part a A) (hb : Part a B)
    (hc : Part a C) (hd : Part a D)
    (cover : ∀ i : V, i ∈ T ∨ i ∈ A ∨ i ∈ B ∨ i ∈ C ∨ i ∈ D)
    (join : ∀ i ∈ T, Joins a i A ∨ Joins a i B ∨ Joins a i C ∨ Joins a i D) :
    Four a := by
  refine ⟨_,_,_,_,grow_part ht ha,grow_part ht hb,grow_part ht hc,grow_part ht hd,?_⟩
  intro i
  simp only [grow_iff]
  have := cover i
  have := join i
  grind

/-- Two red triangles. If the remaining three vertices form a blue triangle,
give its vertices separate colors. Each vertex of the first red triangle
can join one of them, since a blue fourth vertex is impossible. -/
private theorem two_triangles (q : Quad a) (ht : Part a T) (hp : Part a A)
    (cover : ∀ i : V, i ∈ T ∨ i ∈ A ∨ i = x ∨ i = y ∨ i = z) : Four a := by
  by_cases hxy : Red a x y
  · exact ⟨_,_,_,_,ht,hp,pair hxy,single a z,by simp only [mem_insert,mem_singleton]; grind⟩
  by_cases hxz : Red a x z
  · exact ⟨_,_,_,_,ht,hp,pair hxz,single a y,by simp only [mem_insert,mem_singleton]; grind⟩
  by_cases hyz : Red a y z
  · exact ⟨_,_,_,_,ht,hp,pair hyz,single a x,by simp only [mem_insert,mem_singleton]; grind⟩
  apply extendPart ht hp (single a x) (single a y) (single a z)
  · simpa only [mem_singleton] using cover
  intro i _
  have := q i x y z
  simp only [Joins,mem_singleton,forall_eq]
  grind

private def NoTri (a : Edges) (S : Vertices) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z →
    Red a x y → Red a x z → Red a y z → False

/-- A vertex t cannot be added to the pairs xp, yq or singletons u,v.
The four-vertex rule then forces a perfect red matching on these six
vertices. Only six potential triangles need to be excluded. -/
private theorem switches {x p y q u v : V} (h : Quad a)
    (ntx : ¬ Red a t x) (nty : ¬ Red a t y) (ntu : ¬ Red a t u) (ntv : ¬ Red a t v)
    (t1 : Red a x u → Red a p u → False) (t2 : Red a x v → Red a p v → False)
    (t3 : Red a y u → Red a q u → False) (t4 : Red a y v → Red a q v → False)
    (t5 : Red a x y → Red a x u → Red a y u → False)
    (t6 : Red a x y → Red a x v → Red a y v → False) :
    Red a u v ∨ (Red a x u ∧ Red a p v) ∨ (Red a x v ∧ Red a p u) ∨
    (Red a y u ∧ Red a q v) ∨ (Red a y v ∧ Red a q u) ∨
    (Red a x u ∧ Red a y v ∧ Red a p q) ∨ (Red a x v ∧ Red a y u ∧ Red a p q) := by
  have h1 := h t x u v
  have h2 := h t y u v
  have h3 := h t x y u
  have h4 := h t x y v
  have h5 := h p q u v
  clear h
  grind

private theorem blocked (hs : A.card = 2) (ha : Part a A) (h : ¬ Joins a t A) :
    ∃ x p, x ≠ p ∧ A = {x,p} ∧ Red a x p ∧ ¬ Red a t x := by
  obtain ⟨x,p,hxp,rfl⟩ := card_eq_two.mp hs
  have he := ha x (by simp) p (by simp)
  by_cases htx : Red a t x
  · refine ⟨p,x,hxp.symm,by rw [pair_comm],red_symm he,?_⟩
    intro htp
    apply h
    intro y hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  exact ⟨x,p,hxp,rfl,he,htx⟩

private theorem pick_edge (hu : a ∪ b = boardEdges 9) (hb : score b = 3) (hc : 4 ≤ S.card) :
    ∃ A ⊆ S, A.card = 2 ∧ Part a A := by
  obtain ⟨x,hx,y,hy,hxy,hr⟩ := edge hu hb hc
  exact ⟨{x,y},insert_subset hx (singleton_subset_iff.mpr hy),card_pair hxy,pair hr⟩

private theorem one_triangle (hu : a ∪ b = boardEdges 9) (hb : score b = 3)
    (ht : Part a T) (hs : S.card = 6) (cover : ∀ i : V, i ∈ T ∨ i ∈ S)
    (hn : NoTri a S) : Four a := by
  obtain ⟨A,hA,ca,pa⟩ := pick_edge hu hb (S := S) (by omega)
  have rem : (S \ A).card = 4 := by rw [card_sdiff_of_subset hA,hs,ca]
  obtain ⟨B,hB,cb,pb⟩ := pick_edge hu hb rem.ge
  have last : ((S \ A) \ B).card = 2 := by rw [card_sdiff_of_subset hB,rem,cb]
  obtain ⟨u,v,_,huv⟩ := card_eq_two.mp last
  have split (i : V) : i ∈ T ∨ i ∈ A ∨ i ∈ B ∨ i = u ∨ i = v := by
    have hl : i ∈ (S \ A) \ B ↔ i ∈ ({u,v} : Vertices) := by rw [huv]
    simp only [mem_sdiff,mem_insert,mem_singleton] at hl
    have := cover i
    grind
  by_cases good : ∀ i ∈ T, Joins a i A ∨ Joins a i B ∨ Joins a i {u} ∨ Joins a i {v}
  · exact extendPart ht pa pb (single a u) (single a v) (by simpa only [mem_singleton] using split) good
  push Not at good
  obtain ⟨t,ht',hta,htb,htu,htv⟩ := good
  obtain ⟨x,p,hxp,rfl,rxp,ntx⟩ := blocked ca pa hta
  obtain ⟨y,q,hyq,rfl,ryq,nty⟩ := blocked cb pb htb
  have ntu : ¬ Red a t u := fun h => htu (by simpa [Joins] using h)
  have ntv : ¬ Red a t v := fun h => htv (by simpa [Joins] using h)
  have hx := hA (show x ∈ ({x,p} : Vertices) by simp)
  have hp := hA (show p ∈ ({x,p} : Vertices) by simp)
  have hy := mem_sdiff.mp (hB (show y ∈ ({y,q} : Vertices) by simp))
  have hq := mem_sdiff.mp (hB (show q ∈ ({y,q} : Vertices) by simp))
  have iu : u ∈ (S \ {x,p}) \ {y,q} := by rw [huv]; simp
  have iv : v ∈ (S \ {x,p}) \ {y,q} := by rw [huv]; simp
  simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at hy hq iu iv
  have xu := hn x hx p hp u iu.1.1 hxp (Ne.symm iu.1.2.1) (Ne.symm iu.1.2.2) rxp
  have xv := hn x hx p hp v iv.1.1 hxp (Ne.symm iv.1.2.1) (Ne.symm iv.1.2.2) rxp
  have yu := hn y hy.1 q hq.1 u iu.1.1 hyq (Ne.symm iu.2.1) (Ne.symm iu.2.2) ryq
  have yv := hn y hy.1 q hq.1 v iv.1.1 hyq (Ne.symm iv.2.1) (Ne.symm iv.2.2) ryq
  have xyu := hn x hx y hy.1 u iu.1.1 (Ne.symm hy.2.1) (Ne.symm iu.1.2.1) (Ne.symm iu.2.1)
  have xyv := hn x hx y hy.1 v iv.1.1 (Ne.symm hy.2.1) (Ne.symm iv.1.2.1) (Ne.symm iv.2.1)
  have cases' := switches (quad hu hb) ntx nty ntu ntv xu xv yu yv xyu xyv
  simp only [mem_insert,mem_singleton] at split
  rcases cases' with r | ⟨r,s⟩ | ⟨r,s⟩ | ⟨r,s⟩ | ⟨r,s⟩ | ⟨r,s,w⟩ | ⟨r,s,w⟩
  · refine ⟨_,_,_,_,ht,pair rxp,pair ryq,pair r,?_⟩
    intro i
    have := split i
    simp only [mem_insert,mem_singleton]
    grind only
  · refine ⟨_,_,_,_,ht,pair r,pair s,pair ryq,?_⟩
    intro i
    have := split i
    simp only [mem_insert,mem_singleton]
    grind only
  · refine ⟨_,_,_,_,ht,pair r,pair s,pair ryq,?_⟩
    intro i
    have := split i
    simp only [mem_insert,mem_singleton]
    grind only
  · refine ⟨_,_,_,_,ht,pair rxp,pair r,pair s,?_⟩
    intro i
    have := split i
    simp only [mem_insert,mem_singleton]
    grind only
  · refine ⟨_,_,_,_,ht,pair rxp,pair r,pair s,?_⟩
    intro i
    have := split i
    simp only [mem_insert,mem_singleton]
    grind only
  · refine ⟨_,_,_,_,ht,pair r,pair s,pair w,?_⟩
    intro i
    have := split i
    simp only [mem_insert,mem_singleton]
    grind only
  · refine ⟨_,_,_,_,ht,pair r,pair s,pair w,?_⟩
    intro i
    have := split i
    simp only [mem_insert,mem_singleton]
    grind only

private theorem four_parts (hu : a ∪ b = boardEdges 9) (ha : score a = 3)
    (hb : score b = 3) : Four a := by
  obtain ⟨T,hT,ht⟩ := (graphOf a).exists_isNClique_cliqueNum
  have pt : Part a T := by
    intro x hx y hy
    exact or_iff_not_imp_left.mpr (fun ne => (hT hx hy ne).1)
  change T.card = score a at ht
  let S := (univ : Vertices) \ T
  have hs : S.card = 6 := by
    rw [show S = univ \ T from rfl,card_sdiff_of_subset (subset_univ T),
      card_univ,Fintype.card_fin,ht,ha]
  have cover (i : V) : i ∈ T ∨ i ∈ S := by simp [S]; grind
  by_cases no : NoTri a S
  · exact one_triangle hu hb pt hs cover no
  unfold NoTri at no
  push Not at no
  simp only [and_true] at no
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz,rxy,rxz,ryz⟩ := no
  have sub : ({x,y,z} : Vertices) ⊆ S :=
    insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
  have size : (S \ {x,y,z}).card = 3 := by
    rw [card_sdiff_of_subset sub,hs]
    simp [hxy,hxz,hyz]
  obtain ⟨i,j,k,_,_,_,he⟩ := card_eq_three.mp size
  apply two_triangles (x := i) (y := j) (z := k) (quad hu hb) pt (triple rxy rxz ryz)
  intro w
  have hw : w ∈ S \ {x,y,z} ↔ w ∈ ({i,j,k} : Vertices) := by rw [he]
  simp only [mem_sdiff,mem_insert,mem_singleton] at hw ⊢
  have := cover w
  grind

private theorem cap (hd : Disjoint a b) (ha : Part a A) (ht : (graphOf b).IsClique ↑T) :
    (T ∩ A).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  rw [mem_inter] at hx hy
  by_contra ne
  exact disjoint_left.mp hd ((ha x hx.2 y hy.2).resolve_left ne) (ht hx.1 hy.1 ne).1

private theorem cap_two (hd : Disjoint a b) (ha : Part a A) (hb : Part a B)
    (ht : (graphOf b).IsClique ↑T) (sub : ∀ i ∈ T, i ∈ A ∨ i ∈ B) : T.card ≤ 2 := by
  have h : T ⊆ T ∩ A ∪ T ∩ B := by
    intro i hi
    exact mem_union.mpr ((sub i hi).imp (fun hx => mem_inter.mpr ⟨hi,hx⟩)
      (fun hx => mem_inter.mpr ⟨hi,hx⟩))
  exact (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add (cap hd ha ht) (cap hd hb ht)))

private theorem from_parts (hd : Disjoint a b) (ha : score a = 3) (hb : score b = 3)
    (pa : Part a A) (pb : Part a B) (pc : Part a C) (pd : Part a D)
    (cover : ∀ i : V, i ∈ A ∨ i ∈ B ∨ i ∈ C ∨ i ∈ D) (big : 3 ≤ A.card) :
    Separates a b := by
  let f : V → Bool := fun i => decide (i ∈ A ∪ B)
  have size : A.card ≤ score a := (red_clique pa).card_le_cliqueNum
  refine ⟨f,⟨A,red_clique pa,by omega,true,?_⟩,?_⟩
  · intro i hi
    exact decide_eq_true (mem_union.mpr (Or.inl hi))
  rintro ⟨T,hT,ht,c,hc⟩
  have small : T.card ≤ 2 := by
    cases c with
    | true =>
      apply cap_two hd pa pb hT
      intro i hi
      exact mem_union.mp (of_decide_eq_true (hc i hi))
    | false =>
      apply cap_two hd pc pd hT
      intro i hi
      have h := hc i hi
      simp [f] at h
      have := cover i
      grind
  omega

/-- Every complete two-coloring of K₉ in which both clique numbers are
three admits a vertex coloring separating the two maximum-clique families.
No assumption on the numbers of edges of the two colors is needed. -/
theorem separates_nine (hu : a ∪ b = boardEdges 9) (hd : Disjoint a b)
    (ha : score a = 3) (hb : score b = 3) : Separates a b := by
  obtain ⟨A,B,C,D,pa,pb,pc,pd,cover⟩ := four_parts hu ha hb
  by_cases hA : 3 ≤ A.card
  · exact from_parts hd ha hb pa pb pc pd cover hA
  by_cases hB : 3 ≤ B.card
  · exact from_parts hd ha hb pb pa pc pd (by intro i; have := cover i; grind) hB
  by_cases hC : 3 ≤ C.card
  · exact from_parts hd ha hb pc pd pa pb (by intro i; have := cover i; grind) hC
  have h : (univ : Vertices) ⊆ A ∪ B ∪ (C ∪ D) := by
    intro i _
    simp only [mem_union]
    have := cover i
    grind
  have hsize := (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
  rw [card_univ,Fintype.card_fin] at hsize
  exact from_parts hd ha hb pd pc pa pb (by intro i; have := cover i; grind) (by omega)

end Erdos778.Jump
