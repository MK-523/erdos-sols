import Zones
namespace E1189.Zones
open Finset

def Active (S N : Finset ℕ) (a : ℕ → ℤ) (q x : ℕ) :=
  S.filter fun d => d ∈ N ∧ (x:ℤ) ≡ a d [ZMOD ((d/q:ℕ):ℤ)]

def Extra (N : Finset ℕ) := if 45 ∈ N then ({45} : Finset ℕ) else ∅

theorem gridCount {q L : ℕ} {S : Finset ℕ} (a : ℕ → ℤ) (x : ℤ)
    (hsep : ∀ d ∈ S, ∀ i ∈ range q, ∀ j ∈ range q, (i*L)%d = (j*L)%d → i=j)
    (hit : ∀ i : ℕ, ∃ d ∈ S, x + ↑(i * L) ≡ a d [ZMOD (d:ℤ)]) :
    q ≤ S.card := by
  by_contra hbad
  choose g hg hh using hit
  have maps : Set.MapsTo g (↑(range q)) (↑S) := fun i _ => hg i
  obtain ⟨i, hi, j, hj, hij, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (by rw [card_range]; omega : S.card < (range q).card) maps
  have ht := hh j
  rw [← heq] at ht
  have drop := ((hh i).trans ht.symm).sub (Int.ModEq.refl x)
  apply hij
  apply hsep (g i) (hg i) i hi j hj
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod,Int.natCast_emod]
  simpa only [Int.ModEq,add_sub_cancel_left] using drop

theorem preserve {x d i L : ℕ} (hd : d ∣ L) :
    (x:ℤ) ≡ (x:ℤ) + ↑(i*L) [ZMOD (d:ℤ)] := by
  rw [Int.modEq_iff_dvd, add_sub_cancel_left, Int.natCast_dvd_natCast]
  exact dvd_mul_of_dvd_right hd _

theorem keep (x : ℤ) {d L : ℕ} (hd : d ∣ L) (i : ℕ) :
    x ≡ x + ↑(i*L) [ZMOD (d:ℤ)] := by
  rw [Int.modEq_iff_dvd, add_sub_cancel_left, Int.natCast_dvd_natCast]
  exact dvd_mul_of_dvd_right hd _

theorem grid {N : Finset ℕ} (hs : N ⊆ U) (a : ℕ → ℤ)
    (ha : ∀ z : ℤ, ∃ d ∈ N, z ≡ a d [ZMOD (d:ℤ)])
    (x : ℕ) (hx : ∀ d ∈ N, d ∈ insert 24 B → ¬ (x:ℤ) ≡ a d [ZMOD (d:ℤ)]) :
    3 ≤ (Active T N a 3 x).card ∨ 5 ≤ (Active F N a 5 x).card ∨
    (45 ∈ N ∧ 2 ≤ (Active T N a 3 x).card ∧ 4 ≤ (Active F N a 5 x).card) := by
  let R := Active T N a 3 x
  let C := Active F N a 5 x
  let E := Extra N
  have hR : R ⊆ T := filter_subset _ _
  have hC : C ⊆ F := filter_subset _ _
  have hE : E ⊆ ({45} : Finset ℕ) := by unfold E Extra; split <;> simp
  have sepR : ∀ d ∈ T ∪ {45}, ∀ i ∈ range 3, ∀ j ∈ range 3,
      (i*240)%d = (j*240)%d → i=j := by unfold T; decide +kernel
  have sepC : ∀ d ∈ F ∪ {45}, ∀ i ∈ range 5, ∀ j ∈ range 5,
      (i*144)%d = (j*144)%d → i=j := by unfold F; decide +kernel
  by_cases hr : 3 ≤ R.card
  · exact .inl hr
  by_cases hc : 5 ≤ C.card
  · exact .inr (.inl hc)
  have misR : ∃ i : ℕ, ∀ d ∈ R, ¬ (x:ℤ) + ↑(i*240) ≡ a d [ZMOD (d:ℤ)] := by
    by_contra hn
    apply hr
    apply gridCount (L:=240) a x (fun d hd => sepR d (mem_union.mpr (.inl (hR hd))))
    intro i
    by_contra hb
    exact hn ⟨i,fun d hd h => hb ⟨d,hd,h⟩⟩
  have misC : ∃ j : ℕ, ∀ d ∈ C, ¬ (x:ℤ) + ↑(j*144) ≡ a d [ZMOD (d:ℤ)] := by
    by_contra hn
    apply hc
    apply gridCount (L:=144) a x (fun d hd => sepC d (mem_union.mpr (.inl (hC hd))))
    intro i
    by_contra hb
    exact hn ⟨i,fun d hd h => hb ⟨d,hd,h⟩⟩
  obtain ⟨i,hi⟩ := misR
  obtain ⟨j,hj⟩ := misC
  have classify (u v d : ℕ) (hd : d ∈ N)
      (ht : (x:ℤ) + ↑(u*240) + ↑(v*144) ≡ a d [ZMOD (d:ℤ)]) :
      d ∈ E ∨ (d ∈ R ∧ (x:ℤ) + ↑(u*240) ≡ a d [ZMOD (d:ℤ)]) ∨
        (d ∈ C ∧ (x:ℤ) + ↑(v*144) ≡ a d [ZMOD (d:ℤ)]) := by
    have entry (p : ℕ) (hp : d/p ∣ 24) (hpd : d/p ∣ d) :
        (x:ℤ) ≡ a d [ZMOD ((d/p:ℕ):ℤ)] := by
      exact (keep x (dvd_trans hp (by decide : 24∣240)) u).trans
        ((keep _ (dvd_trans hp (by decide : 24∣144)) v).trans
          (ht.of_dvd (Int.natCast_dvd_natCast.mpr hpd)))
    have bad (hb : d ∈ insert 24 B) : False := by
      have dvd : ∀ t ∈ insert 24 B, t ∣ 24 := by unfold B; decide
      exact hx d hd hb ((keep x (dvd_trans (dvd d hb) (by decide : 24∣240)) u).trans
        ((keep _ (dvd_trans (dvd d hb) (by decide : 24∣144)) v).trans ht))
    rcases mem_union.mp (hs hd) with h | h
    · rcases mem_union.mp h with h | h
      · rcases mem_union.mp h with h | h
        · exact (bad (mem_insert_of_mem h)).elim
        · have aux : ∀ t ∈ T, t/3 ∣ 24 ∧ t/3 ∣ t ∧ t ∣ 144 := by unfold T; decide
          obtain ⟨h1,h2,h3⟩ := aux d h
          exact .inr (.inl ⟨mem_filter.mpr ⟨h,hd,entry 3 h1 h2⟩,(keep _ h3 v).trans ht⟩)
      · have aux : ∀ t ∈ F, t/5 ∣ 24 ∧ t/5 ∣ t ∧ t ∣ 240 := by unfold F; decide
        obtain ⟨h1,h2,h3⟩ := aux d h
        rw [add_right_comm] at ht
        exact .inr (.inr ⟨mem_filter.mpr ⟨h,hd,entry 5 h1 h2⟩,(keep _ h3 u).trans ht⟩)
    · simp only [mem_insert, mem_singleton] at h
      rcases h with rfl|rfl
      · exact (bad (mem_insert_self _ _)).elim
      · exact .inl (by simp [E, Extra, hd])
  have Rbd : 3 ≤ (R ∪ E).card := by
    apply gridCount (L:=240) a ((x:ℤ) + ↑(j*144)) (fun d hd =>
      sepR d ((union_subset_union hR hE) hd))
    intro u
    obtain ⟨d,hd,h⟩ := ha ((x:ℤ) + ↑(u*240) + ↑(j*144))
    have hh := classify u j d hd h
    rw [add_right_comm] at h
    refine ⟨d,mem_union.mpr ?_,h⟩
    rcases hh with he|hr'|hc'
    · exact .inr he
    · exact .inl hr'.1
    · exact (hj d hc'.1 hc'.2).elim
  have Cbd : 5 ≤ (C ∪ E).card := by
    apply gridCount (L:=144) a ((x:ℤ) + ↑(i*240)) (fun d hd =>
      sepC d ((union_subset_union hC hE) hd))
    intro v
    obtain ⟨d,hd,h⟩ := ha ((x:ℤ) + ↑(i*240) + ↑(v*144))
    refine ⟨d,mem_union.mpr ?_,h⟩
    rcases classify i v d hd h with he|hr'|hc'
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
end E1189.Zones
