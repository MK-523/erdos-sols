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
    simp [A,Sym2.eq_iff,h.inj.eq_iff,h.distinct.symm,(h.outside i).1.symm,(h.outside i).2.symm]
  have right (i : Fin n) : s(v,f i) ∈ A ↔ C i = false := by
    simp [A,Sym2.eq_iff,h.inj.eq_iff,h.distinct,(h.outside i).1.symm,(h.outside i).2.symm]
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

end Erdos778.Jump
