import Fibres
import BigWins

/-! A reduction of the size-25 example to its nineteen projected classes. -/
namespace E1189.TwentyFive
open Finset Zones Seven FiveWays
set_option maxHeartbeats 30000000
set_option maxRecDepth 60000

def B25 : Finset ℕ := {4,6,8,12}
def K25 := insert 120 (insert 60 F)
def A25 := B25 ∪ {24} ∪ E ∪ T ∪ insert 60 F ∪ {45}

def projectedWitness25 : HighLow.Assignment := [
  (4,0), (5,0), (6,3), (8,2), (9,1), (10,1), (12,2), (15,2), (16,6),
  (18,13), (20,13), (24,6), (30,29), (36,7), (40,3), (45,7), (48,46),
  (60,49), (120,23)]

theorem lift25 (necessity : ∀ N : Finset ℕ, N ⊆ insert 120 A25 →
    Covers N → insert 120 A25 ⊆ N) : 60 ∈ Largest 25 := by
  have parent : Irred (insert 120 A25) := by
    refine ⟨?_,?_,fun N h hc => h.2 (necessity N h.1 hc)⟩
    · unfold Valid
      decide +kernel
    · exact mono (by decide +kernel : HighLow.mods projectedWitness25 ⊆ _)
        (HighLow.cert (L:=720) (by decide +kernel))
  refine ⟨A25 ∪ Z,?_,by decide +kernel,by decide +kernel⟩
  apply replaceAt120 (by unfold Valid; decide +kernel) (by decide +kernel) parent
  · intro N hsub hc hn
    apply compressAt120 (q:=7) (L:=720) (by decide +kernel) (by decide) _ _ hsub hc hn
    · decide +kernel
    · intro x y h
      obtain ⟨i,j,h56⟩ := h 56 (by decide)
      obtain ⟨m,n,h35⟩ := h 35 (by decide)
      obtain ⟨t,u,h21⟩ := h 21 (by decide)
      simp only [Int.ModEq,Nat.cast_mul,Nat.cast_ofNat] at h56 h35 h21 ⊢
      omega
  · exact mono (by decide +kernel) bigwin25

/-- The residue modulo 24 first avoids the four base moduli and 24.
The free binary digit avoids 16 and 48. The 3 by 5 grid that remains
can be covered only by all three rows, all five columns, or by two
rows and four columns together with the unique square from 45. -/
theorem grid25 {N : Finset ℕ} (h : N ⊆ insert 120 A25) (a : ℕ → ℤ)
    (ha : ∀ z : ℤ, ∃ d ∈ N, z ≡ a d [ZMOD (d:ℤ)]) (x : ℕ) (hr : x ∈ range 24)
    (hx : ∀ d ∈ N, d ∈ B25 → x%d ≠ res a d d)
    (h24 : x ≠ valAt N a 24) (he : x ∉ Rows E N a 2) :
    3 ≤ (Active T N a 3 x).card ∨ 5 ≤ (Active K25 N a 5 x).card ∨
    (45 ∈ N ∧ 2 ≤ (Active T N a 3 x).card ∧ 4 ≤ (Active K25 N a 5 x).card) := by
  have start : ∃ y : ℤ, (x:ℤ) ≡ y [ZMOD 24] ∧ Free (N ∩ (B25 ∪ {24})) a y := by
    refine ⟨x,Int.ModEq.refl _,fun d hd hit => ?_⟩
    obtain ⟨hn,hd⟩ := mem_inter.mp hd
    rcases mem_union.mp hd with hd | hd
    · exact hx d hn hd (res_of_hit hit)
    · obtain rfl := mem_singleton.mp hd
      apply h24
      rw [valAt,if_pos hn,← res_of_hit hit,Nat.mod_eq_of_lt (mem_range.mp hr)]
  obtain ⟨y,hxy,hy⟩ := avoid (L:=24) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) hr he start
  let I := B25 ∪ {24} ∪ E
  have hI : ∀ d ∈ I, d ∣ 48 := by unfold I; decide +kernel
  have hsub : N ⊆ I ∪ T ∪ K25 ∪ {45} := Subset.trans h (by unfold I; decide +kernel)
  let R := Active T N a 3 x
  let C := Active K25 N a 5 x
  let E := Extra N
  have hR : R ⊆ T := filter_subset _ _
  have hC : C ⊆ K25 := filter_subset _ _
  have hE : E ⊆ ({45} : Finset ℕ) := by unfold E Extra; split <;> simp
  have sepR : ∀ d ∈ T ∪ {45}, ∀ i ∈ range 3, ∀ j ∈ range 3,
      (i*240)%d = (j*240)%d → i=j := by
    decide +kernel
  have sepC : ∀ d ∈ K25 ∪ {45}, ∀ i ∈ range 5, ∀ j ∈ range 5,
      (i*144)%d = (j*144)%d → i=j := by unfold K25; decide +kernel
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
  have classify (u v d : ℕ) (hd : d ∈ N) (hs : d ∈ I ∪ T ∪ K25 ∪ {45})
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
          obtain ⟨h1,h2,h3⟩ := aux d h
          exact .inr (.inl ⟨mem_filter.mpr ⟨h,hd,entry 3 h1 h2⟩,(keep _ h3 v).trans ht⟩)
      · have aux : ∀ t ∈ K25, t/5 ∣ 24 ∧ t/5 ∣ t ∧ t ∣ 240 := by unfold K25; decide
        obtain ⟨h1,h2,h3⟩ := aux d h
        rw [add_right_comm] at ht
        exact .inr (.inr ⟨mem_filter.mpr ⟨h,hd,entry 5 h1 h2⟩,(keep _ h3 u).trans ht⟩)
    · have he := mem_singleton.mp h
      subst d
      exact .inl (by simp [E,Extra,hd])
  have Rbd : 3 ≤ (R ∪ E).card := by
    apply gridCount (L:=240) a (y + ↑(j*144)) (fun d hd =>
      sepR d ((union_subset_union hR hE) hd))
    intro u
    obtain ⟨d,hd,h⟩ := ha (y + ↑(u*240) + ↑(j*144))
    have hs := hsub hd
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
    obtain ⟨d,hd,h⟩ := ha (y + ↑(i*240) + ↑(v*144))
    have hs := hsub hd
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

#print axioms lift25
#print axioms grid25
end E1189.TwentyFive
