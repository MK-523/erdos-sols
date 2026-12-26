import Erdos778.Star
import Erdos778.Combine
import Erdos778.RootedEmbed
import Erdos778.Pairs

/-! # Two options for Bob after the first three moves
Omit an endpoint of either red edge and apply the ten-vertex guarantee
on the remaining vertices. All prescribed blue edges are gifts. -/
namespace Erdos778.Choice
open Finset
abbrev G := Finset (Edge 11)
def limit (n : ℕ) : Goal (Edge n) :=
  fun b r => 4 ≤ score b ∧ score r ≤ 4

theorem fav (n : ℕ) : Favorable (limit n) := by
  intro a b c d h k g
  exact ⟨g.1.trans (score_mono h),(score_mono k).trans g.2⟩

private theorem embed_score {n m : ℕ} {f : Fin n → Fin m} (hf : Function.Injective f)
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


private theorem partition (U V : G) : (U ∩ V) ∪ (U \ V) = U := by
  ext z
  simp only [mem_union,mem_inter,mem_sdiff]
  grind

set_option maxHeartbeats 1800000 in
private theorem core_strategy (f : Fin 10 → Fin 11) (hf : Function.Injective f)
    (ten : Force (boardEdges 10).card false (boardEdges 10) (limit 10)) :
    let K := (boardEdges 10).image (Sym2.map f)
    Force K.card false K (limit 11) := by
  intro K
  by_contra bad
  have h : Force (K ∪ ∅).card true (K ∪ ∅) (fun r b => ¬limit 11 b r) := by
    rw [union_empty]
    have d := dual.mp bad
    rw [Bool.not_false] at d
    exact d
  have ng : Favorable (fun r b => ¬limit 11 b r) := by
    intro r b r' b' hr hb no yes
    exact no (fav 11 hb hr yes)
  obtain ⟨b,r,A,B,split,no,g⟩ :=
    Jump.interleave (t := true) (S := boardEdges 10) (Q := limit 10) (Sym2.map.injective hf) (by simp)
      (show Jump.Paired id (∅ : G) by simp [Jump.Paired]) ng h ten
  apply no
  refine ⟨g.1.trans ((embed_score hf b).trans (score_mono subset_union_left)),?_⟩
  have ha : A = ∅ := eq_empty_of_forall_notMem (fun z hz => notMem_empty z (split.sub hz))
  rw [ha,union_empty]
  obtain ⟨T,ht,eq⟩ := (graphOf (r.image (Sym2.map f))).exists_isNClique_cliqueNum
  change T.card = score (r.image (Sym2.map f)) at eq
  let S := univ.filter (fun i => f i ∈ T)
  have cl : (graphOf r).IsClique ↑S := by
    intro i hi j hj hij
    have hm : s(f i,f j) ∈ r.image (Sym2.map f) :=
      (ht (mem_filter.mp hi).2 (mem_filter.mp hj).2 (hf.ne hij)).1
    obtain ⟨e,he,heq⟩ := mem_image.mp hm
    have ee : e = s(i,j) := Sym2.map.injective hf (heq.trans (Sym2.map_mk _ _ _).symm)
    exact ⟨ee ▸ he,hij⟩
  have le : S.card ≤ 4 := cl.card_le_cliqueNum.trans g.2
  by_cases hsmall : T.card ≤ 1
  · omega
  have sub : T ⊆ S.image f := by
    intro y hy
    have pos : 0 < (T.erase y).card := by rw [card_erase_of_mem hy]; omega
    obtain ⟨z,hz⟩ := card_pos.mp pos
    obtain ⟨hz',hz⟩ := mem_erase.mp hz
    have hm : s(y,z) ∈ r.image (Sym2.map f) := (ht hy hz hz'.symm).1
    obtain ⟨e,_,he⟩ := mem_image.mp hm
    obtain ⟨i,hi⟩ : ∃ i, f i = y := by
      revert he
      refine Sym2.inductionOn e (fun i j => ?_)
      rw [Sym2.map_mk,Sym2.eq_iff]
      rintro (⟨h,_⟩ | ⟨_,h⟩)
      · exact ⟨i,h⟩
      · exact ⟨j,h⟩
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by rw [hi]; exact hy⟩,hi⟩
  have hcard := card_le_card sub
  rw [card_image_of_injective _ hf] at hcard
  omega

private theorem gift {E : Type} [DecidableEq E] {S : Finset E} {P : Goal E}
    (hp : Favorable P) (x : E) (h : Force S.card true S P) :
    Force (S.erase x).card true (S.erase x) (takeL P x) := by
  by_cases hx : x ∈ S
  · let T := S.erase x
    have hn : x ∉ T := notMem_erase _ _
    have w : Force (insert x T).card true (insert x T) P := by
      rw [show insert x T = S from insert_erase hx]
      exact h
    change Force T.card true T _
    rw [card_insert_of_notMem hn, Force] at w
    obtain ⟨y,hy,g⟩ := w
    rcases mem_insert.mp hy with rfl | hy
    · rw [erase_insert hn] at g
      exact steal rfl (hp.left _) g
    have hne : x ≠ y := fun e => hn (e.symm ▸ hy)
    rw [erase_insert_of_ne hne] at g
    have hs : T.card = (T.erase y).card + 1 := by
      rw [card_erase_of_mem hy]
      have := card_pos.mpr (show T.Nonempty from ⟨y,hy⟩)
      omega
    rw [hs] at g
    rw [hs,Force]
    have out := reserve (x := x) (S := T.erase y) rfl (by simp [hn]) (hp.left y) g
    have eq : takeL (takeL P y) x = takeL (takeL P x) y := by
      funext a b
      simp only [takeL, insert_comm x y]
    exact ⟨y,hy,eq ▸ out⟩
  rw [erase_eq_of_notMem hx]
  refine adapt rfl ?_ h
  intro a b _ _ z
  exact hp (subset_insert ..) (Subset.refl _) z

private theorem consume (K : G) (e : Edge 11)
    (h : Force K.card false K (limit 11)) :
    Force (K.erase e).card true (K.erase e)
      (fun b r => 4 ≤ score b ∧ score (({e} ∩ K) ∪ r) ≤ 4) := by
  by_cases he : e ∈ K
  · have eq : {e} ∩ K = ({e} : G) := inter_eq_left.mpr (singleton_subset_iff.mpr he)
    have hs : K.card = (K.erase e).card + 1 := by
      rw [card_erase_of_mem he]
      have := card_pos.mpr (show K.Nonempty from ⟨e,he⟩)
      omega
    rw [hs,Force] at h
    simp only [eq,singleton_union]
    exact h e he
  have eq : {e} ∩ K = (∅ : G) := by ext z; simp; grind
  simp only [eq,empty_union,erase_eq_of_notMem he]
  exact steal rfl (fav 11) h

def core (x : Fin 11) : G := (boardEdges 11).filter (fun e => x ∉ e)

set_option maxHeartbeats 900000 in
theorem base (x : Fin 11)
    (ten : Force (boardEdges 10).card false (boardEdges 10) (limit 10)) :
    Force (core x).card false (core x) (limit 11) := by
  let C := (univ : Finset (Fin 11)).erase x
  have hc : C.card = 10 := by
    unfold C
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    <;> decide
  let g : Fin 10 ≃ C := (Fintype.equivFinOfCardEq (α := ↥C) (by simpa using hc)).symm
  let f : Fin 10 → Fin 11 := fun i => (g i).val
  have hi : Function.Injective f := fun _ _ he => g.injective (Subtype.ext he)
  have eq : (boardEdges 10).image (Sym2.map f) = core x := by
    apply Subset.antisymm
    · intro e he
      apply mem_filter.mpr
      refine ⟨Rooted.image_board hi he,?_⟩
      obtain ⟨a,_,rfl⟩ := mem_image.mp he
      refine Sym2.inductionOn a (fun u v => ?_)
      have hu : f u ≠ x := (mem_erase.mp (g u).property).1
      have hv : f v ≠ x := (mem_erase.mp (g v).property).1
      simp [hu.symm,hv.symm]
    intro e he
    have pre (w : Fin 11) (hne : w ≠ x) : ∃ i, f i = w := by
      have hw : w ∈ C := mem_erase.mpr ⟨hne,mem_univ _⟩
      obtain ⟨i,hi'⟩ := g.surjective ⟨w,hw⟩
      exact ⟨i,congrArg Subtype.val hi'⟩
    revert he
    refine Sym2.inductionOn e (fun u v => ?_)
    intro h
    obtain ⟨hm,hn⟩ := mem_filter.mp h
    have ne := Jump.mem_board.mp hm
    obtain ⟨i,hu⟩ := pre u (by intro eq; apply hn; simp [eq])
    obtain ⟨j,hv⟩ := pre v (by intro eq; apply hn; simp [eq])
    refine mem_image.mpr ⟨s(i,j),Jump.mem_board.mpr (fun he => ne ?_),?_⟩
    · exact hu.symm.trans ((congrArg f he).trans hv)
    · rw [Sym2.map_mk,hu,hv]
  rw [←eq]
  exact core_strategy f hi ten

/-- On any board with two red edges and one blue edge, omit an endpoint
of either red edge. Bob can play the ten-vertex strategy inside, and
can answer the free edges at the omitted vertex by any pairing. -/
theorem high {x y : Fin 11} (e f : Edge 11)
    (legal : ({s(x,y),e} : G) ⊆ boardEdges 11) (p : Edge 11 → Edge 11)
    (ten : Force (boardEdges 10).card false (boardEdges 10) (limit 10)) :
    let r : G := {s(x,y),e}
    let H := remaining r {f}
    Force H.card true H (fun b a =>
      4 ≤ score (insert f b) ∧ score ((r ∪ a) ∩ core x) ≤ 4 ∧
      score (r ∪ a) ≤ 5 ∧ AvoidsPairs p (a \ core x)) := by
  intro r H
  let K := core x
  let S := (K.erase e).erase f
  let D := H \ K
  have miss : s(x,y) ∉ K := by simp [K,core]
  have sub : K ⊆ boardEdges 11 := filter_subset _ _
  have sub' : S ⊆ K := (erase_subset _ _).trans (erase_subset _ _)
  have eq : S = H ∩ K := by
    ext z
    have : z ∈ K → z ∈ boardEdges 11 := fun h => sub h
    simp only [S,H,r,remaining,mem_erase,mem_inter,mem_sdiff,mem_union,mem_insert,
      mem_singleton]
    grind
  have sep : Disjoint S D := disjoint_left.mpr (fun _ h g => (mem_sdiff.mp g).2 (sub' h))
  have join : S ∪ D = H := by rw [eq]; exact partition H K
  let P : Goal (Edge 11) := fun b a => 4 ≤ score b ∧ score (({e} ∩ K) ∪ a) ≤ 4
  have prop : Favorable P := by
    intro a b c d u v h
    exact ⟨h.1.trans (score_mono u),(score_mono (union_subset_union (Subset.refl _) v)).trans h.2⟩
  have inGame : Force S.card true S (takeL P f) :=
    gift prop f (consume K e (base x ten))
  have outGame : Force D.card false D (fun _ a => AvoidsPairs p a) := force_avoidsPairs p rfl
  have favOut : Favorable (fun (_ a : G) => AvoidsPairs p a) := by
    intro a b c d _ v h i hi ne back hp
    exact h i (v hi) ne back (v hp)
  have g := combine inGame outGame sep (prop.left _) favOut
  rw [join] at g
  refine adapt rfl ?_ g
  intro b a hu _ h
  have aH : a ⊆ H := hu ▸ (show a ⊆ b ∪ a from subset_union_right)
  have eq' : (r ∪ a) ∩ core x = ({e} ∩ K) ∪ (a ∩ S) := by
    change (r ∪ a) ∩ K = _
    rw [eq]
    ext z
    have : z ∈ a → z ∈ H := fun h => aH h
    simp only [r,mem_union,mem_inter,mem_insert,mem_singleton]
    grind
  have bound : score ((r ∪ a) ∩ core x) ≤ 4 := by rw [eq']; exact h.1.2
  refine ⟨h.1.1.trans (score_mono (insert_subset_insert _ inter_subset_left)),bound,?_,?_⟩
  · have atX : AtCenter x ((r ∪ a) \ core x) := by
      intro u v m
      obtain ⟨hm,hn⟩ := mem_sdiff.mp m
      have hin : s(u,v) ∈ boardEdges 11 := (mem_union.mp hm).elim (fun h => legal h)
        (fun h => (mem_sdiff.mp (aH h)).1)
      simp only [core,mem_filter,hin,true_and,not_not] at hn
      simpa [eq_comm] using hn
    have l := star_step atX ((r ∪ a) ∩ core x)
    rw [union_comm,partition] at l
    omega
  · have ss : a \ core x ⊆ a ∩ D := by
      intro z hz
      obtain ⟨hz1,hz2⟩ := mem_sdiff.mp hz
      exact mem_inter.mpr ⟨hz1,mem_sdiff.mpr ⟨aH hz1,hz2⟩⟩
    exact fun i hi ne back hp => h.2 i (ss hi) ne back (ss hp)


/-- A winning Alice strategy must also allow a 5 to 4 result in
which removing the prescribed vertex destroys every red five-clique.
The additional pairs constrain these completions at that vertex. -/
theorem must_five {x y : Fin 11} (e f : Edge 11)
    (legal : ({s(x,y),e} : G) ⊆ boardEdges 11) (p : Edge 11 → Edge 11)
    (ten : Force (boardEdges 10).card false (boardEdges 10) (limit 10)) :
    let r : G := {s(x,y),e}
    let H := remaining r {f}
    ¬ Force H.card false H (fun a b =>
      score (insert f b) < score (r ∪ a) ∧
      ¬ (score (r ∪ a) = 5 ∧ score (insert f b) = 4 ∧
         score ((r ∪ a) ∩ core x) ≤ 4 ∧ AvoidsPairs p (a \ core x))) := by
  intro r H bad
  obtain ⟨b,a,_,_,_,_,⟨lo,cut,hi,pairs⟩,lt,excluded⟩ :=
    meet rfl (high e f legal p ten) bad
  exact excluded ⟨by omega,by omega,cut,pairs⟩

end Erdos778.Choice
