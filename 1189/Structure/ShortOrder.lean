import ShortBatch
import ShortPacked

/-! Order all axes and all labels by peeling the short Hall obstruction.
An axis has tag (p,a) for the occurrence of the factor p^(a+1). -/
noncomputable section
namespace E1189.Short
open Finset Expanded
open scoped Classical
set_option maxHeartbeats 1800000

def Present (S : Finset ℕ) (t : Ax) :=
  t.1.Prime ∧ ∃ d ∈ S, radius t ∣ d

lemma costBound {S : Finset ℕ} (irr : Irred S) (J : Finset Ax)
    (h : ∀ t ∈ J, Present S t) :
    J.card ≤ ∑ t ∈ J, (t.1-1) ∧ (∑ t ∈ J, (t.1-1)) ≤ S.card := by
  constructor
  · have one : ∑ _t ∈ J, (1 : ℕ) ≤ ∑ t ∈ J, (t.1-1) :=
      sum_le_sum fun t ht => by have := (h t ht).1.two_le; omega
    simpa using one
  rcases J.eq_empty_or_nonempty with rfl|ne
  · simp
  have := (touches irr J ne h).trans (card_le_card (filter_subset _ _))
  exact (Nat.le_succ _).trans this

lemma bounds {S : Finset ℕ} (irr : Irred S) {t : Ax} (h : Present S t) :
    t.1 ≤ S.card+1 ∧ t.2 ≤ S.card+1 := by
  have p := (costBound irr {t} (by simpa using h)).2
  rw [sum_singleton] at p
  let F := fun a : ℕ => (t.1,a)
  have inj : Function.Injective F := fun _ _ e => congrArg Prod.snd e
  have valid : ∀ u ∈ (range (t.2+1)).image F, Present S u := by
    intro u hu
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    obtain ⟨hp,d,hd,dv⟩ := h
    refine ⟨hp,d,hd,dvd_trans ?_ dv⟩
    exact Nat.pow_dvd_pow t.1 (Nat.succ_le_succ (Nat.le_of_lt_succ (mem_range.mp ha)))
  have c := (costBound irr _ valid).1.trans (costBound irr _ valid).2
  rw [card_image_of_injective _ inj,card_range] at c
  omega

def allAxes (S : Finset ℕ) :=
  ((range (S.card+2)) ×ˢ (range (S.card+2))).filter (Present S)

lemma allAxes_iff {S : Finset ℕ} (irr : Irred S) (t : Ax) :
    t ∈ allAxes S ↔ Present S t := by
  exact ⟨fun h => (mem_filter.mp h).2, fun h =>
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (bounds irr h).1),
        mem_range.mpr (Nat.lt_succ_of_le (bounds irr h).2)⟩,h⟩⟩

def Ordered (J : Finset Ax) (L : ℕ) (xs : List Ax) (ys : List ℕ) :=
  ∀ (i : ℕ) (hi : i < ys.length), ∃ r : ℕ,
    capacity (xs.take r).toFinset ≤ i ∧
    (footprint (J \ (xs.take r).toFinset) ys[i]).card ≤ L

lemma cap_union (A B : Finset Ax) : capacity (A ∪ B) ≤ capacity A + capacity B := by
  have h : capacity (A ∪ B) + capacity (A ∩ B) = capacity A + capacity B := Finset.sum_union_inter
  exact (Nat.le_add_right _ _).trans h.le

lemma prepend {J A : Finset Ax} {L : ℕ} {G : Finset ℕ} {xs : List Ax} {ys : List ℕ}
    (size : capacity A ≤ G.card)
    (small : ∀ d ∈ G, (footprint J d).card ≤ L)
    (tail : Ordered (J \ A) L xs ys) :
    Ordered J L (A.toList ++ xs) (G.toList ++ ys) := by
  intro i hi
  by_cases early : i < G.toList.length
  · refine ⟨0,by simp [capacity],?_⟩
    rw [List.getElem_append_left early]
    have mem := List.getElem_mem early
    simp only [List.take_zero,List.toFinset_nil,sdiff_empty]
    exact small _ (Finset.mem_toList.mp mem)
  have late : G.toList.length ≤ i := by omega
  have ind : i - G.toList.length < ys.length := by rw [List.length_append] at hi; omega
  obtain ⟨r,bound,ok⟩ := tail _ ind
  refine ⟨A.toList.length + r,?_⟩
  rw [List.take_length_add_append,List.toFinset_append,toList_toFinset,
    List.getElem_append_right late]
  constructor
  · apply (cap_union _ _).trans
    rw [length_toList] at bound late
    omega
  · have eq : J \ (A ∪ (xs.take r).toFinset) = (J \ A) \ (xs.take r).toFinset := by
      ext i
      simp only [mem_sdiff,mem_union]
      tauto
    rw [eq]
    exact ok


theorem schedule {S : Finset ℕ} (irr : Irred S) (L : ℕ) (big : S.card < 2^(L+1))
    (J : Finset Ax) (h : ∀ t ∈ J, Present S t)
    (T : Finset ℕ) (live : ∀ d ∈ S, (footprint J d).Nonempty → d ∈ T) :
    ∃ xs : List Ax, ∃ ys : List ℕ, xs.toFinset = J ∧ xs.length = J.card ∧
      ys.toFinset = T ∧ ys.length = T.card ∧ Ordered J L xs ys := by
  induction J using Finset.strongInductionOn generalizing T with
  | _ J ih =>
    rcases J.eq_empty_or_nonempty with rfl|hn
    · exact ⟨[],T.toList,by simp,by simp,by simp,by simp,
        fun _ _ => ⟨0,by simp [capacity,footprint]⟩⟩
    obtain ⟨A,sub,ne,bound⟩ := batch_exists irr J hn h L big
    let G := batch S J L A
    have gs : G ⊆ T := by
      intro d hd
      obtain ⟨ds,hne,_⟩ := mem_filter.mp (mem_filter.mp hd).1
      exact live d ds hne
    have step : ∀ d ∈ S, (footprint (J \ A) d).Nonempty → d ∈ T \ G := by
      rintro d hd ⟨t,ht⟩
      obtain ⟨inW,dv⟩ := mem_filter.mp ht
      obtain ⟨inJ,out⟩ := mem_sdiff.mp inW
      have hf : t ∈ footprint J d := mem_filter.mpr ⟨inJ,dv⟩
      exact mem_sdiff.mpr ⟨live d hd ⟨t,hf⟩,fun hg => out ((mem_filter.mp hg).2 hf)⟩
    obtain ⟨xs,ys,ss,xl,tt,yl,ok⟩ := ih _ (sdiff_ssubset sub ne)
      (fun _ ht => h _ (mem_sdiff.mp ht).1) (T \ G) step
    refine ⟨A.toList ++ xs,G.toList ++ ys,?_,?_,?_,?_,?_⟩
    · rw [List.toFinset_append,toList_toFinset,ss,union_sdiff_of_subset sub]
    · rw [List.length_append,length_toList,xl,Nat.add_comm,card_sdiff_add_card_eq_card sub]
    · rw [List.toFinset_append,toList_toFinset,tt,union_sdiff_of_subset gs]
    · rw [List.length_append,length_toList,yl,Nat.add_comm,card_sdiff_add_card_eq_card gs]
    · exact prepend bound.le (fun _ hg => (mem_filter.mp (mem_filter.mp hg).1).2.2) ok

theorem packed {S : Finset ℕ} (irr : Irred S) (L : ℕ) (big : S.card < 2^(L+1)) :
    Packed S.card L S := by
  have valid : ∀ t ∈ allAxes S, Present S t := fun t ht => (allAxes_iff irr t).mp ht
  obtain ⟨xs,ys,ax,xl,eq,yl,ok⟩ := schedule irr L big _ valid S (fun _ hd _ => hd)
  let s := fun i : Fin S.card => ys[i.val]'(by rw [yl]; exact i.isLt)
  have hs (i : Fin S.card) : s i ∈ S := by
    rw [← eq]
    exact List.mem_toFinset.mpr (List.getElem_mem _)
  have c := costBound irr _ valid
  refine ⟨xs,xl.trans_le (c.1.trans c.2),?_,s,?_,?_⟩
  · intro t ht
    have h := valid _ (ax ▸ List.mem_toFinset.mpr ht)
    exact ⟨h.1,bounds irr h⟩
  · apply Subset.antisymm
    · exact image_subset_iff.mpr fun i _ => hs i
    intro d hd
    rw [← eq] at hd
    obtain ⟨i,hi,hv⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hd)
    exact mem_image.mpr ⟨⟨i,hi.trans_eq yl⟩,mem_univ _,hv⟩
  · intro i
    refine ⟨lt_trans Nat.zero_lt_one (irr.1 _ (hs i)),?_,?_⟩
    · intro t hp dv
      rw [← List.mem_toFinset,ax]
      exact (allAxes_iff irr t).mpr ⟨hp,_,hs i,dv⟩
    obtain ⟨r,br,short⟩ := ok i.val (by rw [yl]; exact i.isLt)
    rw [ax]
    exact ⟨r,br.trans (Nat.le_succ _),short⟩

#print axioms packed
end E1189.Short
