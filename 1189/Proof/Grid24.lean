import Scores24

namespace E1189.TwentyFour
open Finset Zones Seven FiveWays

/-- After selecting a digit modulo 16, examine the 3 by 5 grid over
a residue modulo 24. The class of modulus 45 can supply just one
square of this grid. -/
theorem mixedGrid {N I D : Finset ℕ} (hI : ∀ d ∈ I, d ∣ 48) (hD : D ⊆ T)
    (a : ℕ → ℤ) (x : ℕ) (y : ℤ) (hxy : (x:ℤ) ≡ y [ZMOD 24])
    (hy : Free (N ∩ I) a y)
    (ha : ∀ z : ℤ, y ≡ z [ZMOD 24] → ∃ d ∈ N, d ∈ I ∪ D ∪ Cols ∪ {45} ∧
      z ≡ a d [ZMOD (d:ℤ)]) :
    3 ≤ (Active D N a 3 x).card ∨ 5 ≤ (Active Cols N a 5 x).card ∨
    (45 ∈ N ∧ 2 ≤ (Active D N a 3 x).card ∧ 4 ≤ (Active Cols N a 5 x).card) := by
  let R := Active D N a 3 x
  let C := Active Cols N a 5 x
  let E := Extra N
  have hR : R ⊆ D := filter_subset _ _
  have hC : C ⊆ Cols := filter_subset _ _
  have hE : E ⊆ ({45} : Finset ℕ) := by unfold E Extra; split <;> simp
  have sepR : ∀ d ∈ D ∪ {45}, ∀ i ∈ range 3, ∀ j ∈ range 3,
      (i*240)%d = (j*240)%d → i=j := by
    have h : ∀ d ∈ T ∪ {45}, ∀ i ∈ range 3, ∀ j ∈ range 3,
        (i*240)%d = (j*240)%d → i=j := by decide +kernel
    exact fun d hd => h d ((union_subset_union hD (Subset.refl _)) hd)
  have sepC : ∀ d ∈ Cols ∪ {45}, ∀ i ∈ range 5, ∀ j ∈ range 5,
      (i*144)%d = (j*144)%d → i=j := by unfold Cols; decide +kernel
  by_cases hr : 3 ≤ R.card
  · exact .inl hr
  by_cases hc : 5 ≤ C.card
  · exact .inr (.inl hc)
  have misR : ∃ i : ℕ, ∀ d ∈ R, ¬ y + ↑(i*240) ≡ a d [ZMOD (d:ℤ)] := by
    by_contra hn
    apply hr
    apply gridCount (L:=240) a y (fun d hd => sepR d (mem_union.mpr (.inl (hR hd))))
    intro i
    by_contra hb
    exact hn ⟨i,fun d hd h => hb ⟨d,hd,h⟩⟩
  have misC : ∃ j : ℕ, ∀ d ∈ C, ¬ y + ↑(j*144) ≡ a d [ZMOD (d:ℤ)] := by
    by_contra hn
    apply hc
    apply gridCount (L:=144) a y (fun d hd => sepC d (mem_union.mpr (.inl (hC hd))))
    intro i
    by_contra hb
    exact hn ⟨i,fun d hd h => hb ⟨d,hd,h⟩⟩
  obtain ⟨i,hi⟩ := misR
  obtain ⟨j,hj⟩ := misC
  have classify (u v d : ℕ) (hd : d ∈ N) (hs : d ∈ I ∪ D ∪ Cols ∪ {45})
      (ht : y + ↑(u*240) + ↑(v*144) ≡ a d [ZMOD (d:ℤ)]) :
      d ∈ E ∨ (d ∈ R ∧ y + ↑(u*240) ≡ a d [ZMOD (d:ℤ)]) ∨
        (d ∈ C ∧ y + ↑(v*144) ≡ a d [ZMOD (d:ℤ)]) := by
    have entry (p : ℕ) (hp : d/p ∣ 24) (hpd : d/p ∣ d) :
        (x:ℤ) ≡ a d [ZMOD ((d/p:ℕ):ℤ)] := by
      exact (hxy.of_dvd (Int.natCast_dvd_natCast.mpr hp)).trans
        ((keep y (dvd_trans hp (by decide : 24∣240)) u).trans
          ((keep _ (dvd_trans hp (by decide : 24∣144)) v).trans
            (ht.of_dvd (Int.natCast_dvd_natCast.mpr hpd))))
    rcases mem_union.mp hs with h | h
    · rcases mem_union.mp h with h | h
      · rcases mem_union.mp h with h | h
        · exact (hy d (mem_inter.mpr ⟨hd,h⟩)
            ((keep y (dvd_trans (hI d h) (by decide : 48∣240)) u).trans
              ((keep _ (dvd_trans (hI d h) (by decide : 48∣144)) v).trans ht))).elim
        · have aux : ∀ t ∈ T, t/3 ∣ 24 ∧ t/3 ∣ t ∧ t ∣ 144 := by unfold T; decide
          obtain ⟨h1,h2,h3⟩ := aux d (hD h)
          exact .inr (.inl ⟨mem_filter.mpr ⟨h,hd,entry 3 h1 h2⟩,(keep _ h3 v).trans ht⟩)
      · have aux : ∀ t ∈ Cols, t/5 ∣ 24 ∧ t/5 ∣ t ∧ t ∣ 240 := by unfold Cols; decide
        obtain ⟨h1,h2,h3⟩ := aux d h
        rw [add_right_comm] at ht
        exact .inr (.inr ⟨mem_filter.mpr ⟨h,hd,entry 5 h1 h2⟩,(keep _ h3 u).trans ht⟩)
    · have he := mem_singleton.mp h
      subst d
      exact .inl (by simp [E,Extra,hd])
  have reach (u v : ℕ) : y ≡ y + ↑(u*240) + ↑(v*144) [ZMOD 24] :=
    (keep y (by decide : 24 ∣ 240) u).trans (keep _ (by decide : 24 ∣ 144) v)
  have Rbd : 3 ≤ (R ∪ E).card := by
    apply gridCount (L:=240) a (y + ↑(j*144)) (fun d hd =>
      sepR d ((union_subset_union hR hE) hd))
    intro u
    obtain ⟨d,hd,hs,h⟩ := ha _ (reach u j)
    have hh := classify u j d hd hs h
    rw [add_right_comm] at h
    refine ⟨d,mem_union.mpr ?_,h⟩
    rcases hh with he|hr'|hc'
    · exact .inr he
    · exact .inl hr'.1
    · exact (hj d hc'.1 hc'.2).elim
  have Cbd : 5 ≤ (C ∪ E).card := by
    apply gridCount (L:=144) a (y + ↑(i*240)) (fun d hd =>
      sepC d ((union_subset_union hC hE) hd))
    intro v
    obtain ⟨d,hd,hs,h⟩ := ha _ (reach i v)
    refine ⟨d,mem_union.mpr ?_,h⟩
    rcases classify i v d hd hs h with he|hr'|hc'
    · exact .inr he
    · exact (hi d hr'.1 hr'.2).elim
    · exact .inl hc'.1
  have he : 45 ∈ N := by
    by_contra hmiss
    simp [E, Extra, hmiss] at Rbd
    exact hr Rbd
  have hE' : E.card = 1 := by simp [E, Extra, he]
  have hr' := Rbd.trans (card_union_le _ _)
  have hc' := Cbd.trans (card_union_le _ _)
  exact .inr (.inr ⟨he,show 2 ≤ R.card by omega,show 4 ≤ C.card by omega⟩)
end E1189.TwentyFour
