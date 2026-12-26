import Erdos778.Jump

/-! # Exact limits of pairing the two opening stars

After opening uv, let the responder start on the remaining n vertices.
If the opener can force Shadow there as second player, the opener can
beat the strategy of answering each new spoke with its mate. Even when
the responder has a spare turn, the desired split can be oriented so
that the responder owns any prescribed first spoke.
-/

namespace Erdos778.Jump
open Finset

variable {n : ℕ} {u v : Fin (n+2)} {f : Fin n → Fin (n+2)}
variable {a b : Finset (Edge n)} {A B : Finset (Edge (n+2))}

/-- Every coloring is realized by choosing precisely one spoke per pair. -/
private theorem realize (h : Core u v f) (C : Fin n → Bool) :
    ∃ A B, Split (mate u v) (spokes u v f) A B ∧ A ∪ B = spokes u v f ∧
      Disjoint A B ∧ colors u f A = C := by
  let A := ((univ.filter fun i => C i = true).image fun i => s(u,f i)) ∪
    ((univ.filter fun i => C i = false).image fun i => s(v,f i))
  let U := spokes u v f
  have left (i : Fin n) : s(u,f i) ∈ A ↔ C i = true := by
    simp [A,h.inj.eq_iff,h.distinct.symm,(h.outside i).1.symm,(h.outside i).2.symm]
  have right (i : Fin n) : s(v,f i) ∈ A ↔ C i = false := by
    simp [A,h.inj.eq_iff,h.distinct,(h.outside i).1.symm,(h.outside i).2.symm]
  have sub : A ⊆ U := union_subset_union
    (image_subset_image (filter_subset _ _)) (image_subset_image (filter_subset _ _))
  refine ⟨A,U \ A,⟨sub,?_,fun _ hx hn => mem_sdiff.mpr ⟨hx,hn⟩⟩,
    union_sdiff_of_subset sub,disjoint_sdiff,?_⟩
  · intro e he
    simp only [spokes,mem_union,mem_image,mem_univ,true_and] at he
    rcases he with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · rw [h.left_mate,left,right]
      simp
    · rw [h.right_mate,right,left]
      simp
  · funext i
    simp [colors,left]

private theorem split_swap (hs : Split (mate u v) (spokes u v f) A B)
    (hu : A ∪ B = spokes u v f) (hd : Disjoint A B) (h : Core u v f) :
    Split (mate u v) (spokes u v f) B A ∧
      colors u f B = fun i => !(colors u f A i) := by
  have rev (x) (hx : x ∈ spokes u v f) : x ∈ B ↔ x ∉ A :=
    ⟨fun hb => disjoint_right.mp hd hb,hs.blue x hx⟩
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · rw [← hu]
    exact subset_union_right
  · intro e he
    rw [rev e he,rev _ (h.paired e he).1,hs.opposite e he]
  · intro e he hb
    by_contra hn
    exact hb (hs.blue _ he hn)
  · funext i
    simp [colors,rev _ (left_spoke u v f i)]

private theorem flip_mono {C : Fin n → Bool} (hc : MonoMax a C) :
    MonoMax a (fun i => !(C i)) := by
  obtain ⟨S,hS,hs,c,hm⟩ := hc
  exact ⟨S,hS,hs,!c,fun i hi => congrArg Bool.not (hm i hi)⟩

private theorem choose_colors (hs : Shadow a b) :
    ∃ C, MonoMax a C ∧ (score b < score a ∨ (score b = score a ∧ ¬MonoMax b C)) := by
  rcases hs with hlt | ⟨he,C,h1,h2⟩
  · obtain ⟨S,hS,hk⟩ := (graphOf a).exists_isNClique_cliqueNum
    exact ⟨fun _ => true,⟨S,hS,hk,true,fun _ _ => rfl⟩,Or.inl hlt⟩
  exact ⟨C,h1,Or.inr ⟨he,h2⟩⟩

/-- With the blue spokes in B, a monochromatic maximum red clique grows
by one. If blue also grows, its old maximum was monochromatic. -/
private theorem strict_lift (hn : 1 ≤ n) (h : Core u v f)
    (hs : Split (mate u v) (spokes u v f) B A)
    (hr : MonoMax a (colors u f B))
    (hb : score b < score a ∨ (score b = score a ∧ ¬MonoMax b (colors u f B))) :
    bonus s(u,v) (a.image (Sym2.map f) ∪ A) (b.image (Sym2.map f) ∪ B) := by
  have r := (blue_extension h hs hr).trans (score_mono
    (subset_insert s(u,v) (a.image (Sym2.map f) ∪ A)))
  have q := score_mono (subset_insert s(u,v) (b.image (Sym2.map f) ∪ B))
  unfold bonus
  by_cases ht : score b < score (insert s(u,v) (b.image (Sym2.map f) ∪ B))
  · obtain ⟨ht',hm⟩ := red_extension hn h hs ht
    rcases hb with hb | ⟨_,hb⟩
    · omega
    exact False.elim (hb hm)
  rcases hb with hb | ⟨hb,_⟩ <;> omega

/-- Reverse the two-star implication. The score bound holds for any
prescribed first blue spoke. Complementing the coloring preserves which
maximum cliques are monochromatic, so that spoke imposes no restriction. -/
theorem reverse_shadow (h : Core u v f) (hs : Shadow a b)
    {e : Edge (n+2)} (he : e ∈ spokes u v f) :
    ∃ A B, Split (mate u v) (spokes u v f) A B ∧ A ∪ B = spokes u v f ∧
      Disjoint A B ∧ e ∈ B ∧
      bonus s(u,v) (a.image (Sym2.map f) ∪ A) (b.image (Sym2.map f) ∪ B) := by
  have hn : 1 ≤ n := by
    have he' := he
    simp only [spokes,mem_union,mem_image,mem_univ,true_and] at he'
    rcases he' with ⟨i,_⟩ | ⟨i,_⟩ <;> exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  obtain ⟨C,hred,hblue⟩ := choose_colors hs
  obtain ⟨B,A,hB,hu,hd,hc⟩ := realize h C
  obtain ⟨hA,ha⟩ := split_swap hB hu hd h
  by_cases hb : e ∈ B
  · refine ⟨A,B,hA,(union_comm ..).trans hu,hd.symm,hb,strict_lift hn h hB ?_ ?_⟩
    · rw [hc]
      exact hred
    rw [hc]
    exact hblue
  refine ⟨B,A,hB,hu,hd,hB.blue e he hb,strict_lift hn h hA ?_ ?_⟩
  · rw [ha,hc]
    exact flip_mono hred
  rw [ha,hc]
  rcases hblue with hlt | ⟨heq,hnot⟩
  · exact Or.inl hlt
  refine Or.inr ⟨heq,fun hm => hnot ?_⟩
  simpa using flip_mono hm

section Trace

variable {E : Type} [DecidableEq E] {j : E → E} {S T : Finset E}

/-- An ordered legal finish of the spoke stage. At every ordinary turn
red chooses x and blue must take j x. The remaining move sets exclude
both claimed cells. The only possible leftover is one last red move
whose mate blue has already claimed with the spare turn. -/
inductive PairTrace (j : E → E) : Finset E → Finset E → Prop where
  | last {D : Finset E} (hD : D.card ≤ 1) : PairTrace j D ∅
  | take {x : E} {R B : Finset E} (ne : j x ≠ x)
      (fresh : x ∉ R ∪ B) (mateFree : j x ∉ R ∪ B)
      (rest : PairTrace j R B) :
      PairTrace j (insert x R) (insert (j x) B)

private def Across (j : E → E) (S T : Finset E) : Prop :=
  ∀ x ∈ S, j x ∈ T ∧ j (j x) = x

private theorem Across.erase (h : Across j S T) {x : E} (hx : x ∈ S) :
    Across j (S.erase x) (T.erase (j x)) := by
  intro z hz
  obtain ⟨hne,hz⟩ := mem_erase.mp hz
  obtain ⟨hm,hi⟩ := h z hz
  exact ⟨mem_erase.mpr ⟨fun he => hne (hi.symm.trans ((congrArg j he).trans
    (h x hx).2)),hm⟩,hi⟩

/-- List the intact pairs first, then take the lone unpaired move if
one was set aside. -/
private theorem make_trace (ha : Across j S T) (hb : Across j T S)
    (hd : Disjoint S T) {D : Finset E} (hD : D.card ≤ 1)
    (hs : Disjoint D S) (ht : Disjoint D T) : PairTrace j (S ∪ D) T := by
  induction S using Finset.induction_on generalizing T with
  | empty =>
    have hT : T = ∅ := by
      apply eq_empty_of_forall_notMem
      exact fun x hx => notMem_empty _ (hb x hx).1
    rw [hT,empty_union]
    exact .last hD
  | @insert x S hx ih =>
    have hx' : x ∈ insert x S := mem_insert_self ..
    obtain ⟨hy,hi⟩ := ha x hx'
    have ha' := ha.erase hx'
    have hb' := hb.erase hy
    rw [erase_insert hx] at ha'
    rw [hi,erase_insert hx] at hb'
    have hd' := hd.mono (subset_insert x S) (erase_subset (j x) T)
    have hs' := hs.mono_right (subset_insert x S)
    have ht' := ht.mono_right (erase_subset (j x) T)
    have rest := ih ha' hb' hd' hs' ht'
    have hxT := disjoint_left.mp hd hx'
    have hyS := disjoint_right.mp hd hy
    have hxD := disjoint_right.mp hs hx'
    have hyD := disjoint_right.mp ht hy
    have hne : j x ≠ x := fun e => hxT (e ▸ hy)
    have hfree : x ∉ (S ∪ D) ∪ T.erase (j x) := by
      simp [hx,hxD,hxT]
    have hmate : j x ∉ (S ∪ D) ∪ T.erase (j x) := by
      have hys : j x ∉ S := fun e => hyS (mem_insert_of_mem e)
      simp [hys,hyD]
    have full := PairTrace.take hne hfree hmate rest
    rw [insert_erase hy] at full
    rw [insert_union]
    exact full

private theorem traces {U : Finset E} (hj : Paired j U) (hs : Split j U S T)
    (hu : S ∪ T = U) (hd : Disjoint S T) {e : E} (he : e ∈ T) :
    PairTrace j S T ∧ PairTrace j S (T.erase e) := by
  have subT : T ⊆ U := by rw [←hu]; exact subset_union_right
  have ha : Across j S T := by
    intro x hx
    exact ⟨hs.blue _ (hj x (hs.sub hx)).1 ((hs.opposite x (hs.sub hx)).mp hx),
      (hj x (hs.sub hx)).2.1⟩
  have hb : Across j T S := by
    intro x hx
    have hu' := subT hx
    obtain ⟨hm,hi,_⟩ := hj x hu'
    refine ⟨(hs.opposite _ hm).mpr ?_,hi⟩
    rw [hi]
    exact disjoint_right.mp hd hx
  constructor
  · simpa using make_trace ha hb hd (D := ∅) (by simp) (by simp) (by simp)
  obtain ⟨he',hi⟩ := hb e he
  have ha' := ha.erase he'
  rw [hi] at ha'
  have hD : Disjoint ({j e} : Finset E) (T.erase e) :=
    disjoint_singleton_left.mpr fun hh => disjoint_left.mp hd he' (mem_erase.mp hh).2
  have tr := make_trace ha' (hb.erase he) (hd.mono (erase_subset _ _) (erase_subset _ _))
    (D := {j e}) (by simp) (by simp) hD
  rw [union_comm, singleton_union, insert_erase he'] at tr
  exact tr

end Trace

/-- A strict win against the paired-spoke rule after a core-first game.
For every choice of a first blue spoke e, the partition can be played
by red both when red starts the spokes and when blue has taken e.
The two traces differ in the timing of the pair containing e. -/
def BeatsPairs (u v : Fin (n+2)) (f : Fin n → Fin (n+2)) (a b : Finset (Edge n)) : Prop :=
  ∀ e ∈ spokes u v f, ∃ A B,
    Split (mate u v) (spokes u v f) A B ∧ A ∪ B = spokes u v f ∧ Disjoint A B ∧ e ∈ B ∧
    PairTrace (mate u v) A B ∧ PairTrace (mate u v) A (B.erase e) ∧
    bonus s(u,v) (a.image (Sym2.map f) ∪ A) (b.image (Sym2.map f) ∪ B)

theorem beatsPairs_iff (h : Core u v f) (hn : 1 ≤ n) : BeatsPairs u v f a b ↔ Shadow a b := by
  constructor
  · intro w
    obtain ⟨A,B,hs,_,_,_,_,_,hw⟩ := w _ (left_spoke u v f ⟨0,hn⟩)
    exact shadow_of_bonus hn h hs hw
  · intro hs e he
    obtain ⟨A,B,hs',hu,hd,hb,hw⟩ := reverse_shadow h hs he
    obtain ⟨t1,t2⟩ := traces h.paired hs' hu hd hb
    exact ⟨A,B,hs',hu,hd,hb,t1,t2,hw⟩

/-- After red's opening uv, blue can play arbitrarily in the core.
Red stays in the core until it is exhausted, then beats the mandatory
paired replies exactly when red can force Shadow as second player there. -/
theorem core_first_iff (h : Core u v f) (hn : 1 ≤ n) :
    Force (boardEdges n).card false (boardEdges n) (BeatsPairs u v f) ↔
      Force (boardEdges n).card false (boardEdges n) Shadow := by
  have he : BeatsPairs u v f = Shadow :=
    funext fun _ => funext fun _ => propext (beatsPairs_iff h hn)
  rw [he]

end Erdos778.Jump
