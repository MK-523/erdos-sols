import Score
namespace E1189.Zones
open Finset
variable {N : Finset ℕ} {a : ℕ → ℤ}
local notation "R" x:max => Active T N a 3 x

theorem tag_eq {x y d m : ℕ} (hx : d ∈ R x) (hy : d ∈ R y) (h : m ∣ d/3) :
    x%m = y%m := by
  have h1 := (mem_filter.mp hx).2.2
  have h2 := (mem_filter.mp hy).2.2
  exact Int.natCast_modEq_iff.mp ((h1.trans h2.symm).of_dvd (Int.natCast_dvd_natCast.mpr h))

theorem reg2 {x : ℕ} (hx : 2 ≤ (R x).card) : ∃ d ∈ R x, 6 ∣ d/3 := by
  by_contra hn
  have hs : R x ⊆ {9} := by
    intro d hd
    have hm := (mem_filter.mp hd).1
    simp only [T,mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · exact mem_singleton_self _
    · exact (hn ⟨_,hd,by decide⟩).elim
    · exact (hn ⟨_,hd,by decide⟩).elim
  have hc := card_le_card hs
  rw [card_singleton] at hc
  omega

theorem reg3 {x : ℕ} (hx : 3 ≤ (R x).card) : T ⊆ R x := by
  have hc : T.card = 3 := by unfold T; decide
  have hs : R x ⊆ T := filter_subset _ _
  exact (eq_of_subset_of_card_le hs (hc.le.trans hx)).symm.subset

theorem pairsAgree {x y : ℕ} (hx : 2 ≤ (R x).card) (hy : 2 ≤ (R y).card) :
    x%3 = y%3 := by
  have h1 : R x ⊆ T := filter_subset _ _
  have h2 : R y ⊆ T := filter_subset _ _
  have hc : T.card = 3 := by unfold T; decide
  have h3 := card_le_card (union_subset h1 h2)
  have h4 := card_union_add_card_inter (R x) (R y)
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < ((R x) ∩ (R y)).card by omega)
  obtain ⟨hdx,hdy⟩ := mem_inter.mp hd
  exact tag_eq hdx hdy ((by unfold T; decide : ∀ t ∈ T, 3 ∣ t/3) d (h1 hdx))

theorem absentAgreement (hmiss : ¬T ⊆ N) {x y : ℕ}
    (hx : 2 ≤ (R x).card) (hy : 2 ≤ (R y).card) : x%6 = y%6 := by
  have hsub (z : ℕ) : R z ⊆ T ∩ N :=
    fun _ h => mem_inter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
  have hlt := card_lt_card (ssubset_def.mpr (show T ∩ N ⊆ T ∧ ¬ T ⊆ T ∩ N from
    ⟨inter_subset_left, fun h => hmiss (fun _ ht => (mem_inter.mp (h ht)).2)⟩))
  have hc : T.card = 3 := by unfold T; decide
  obtain ⟨d,hd,hm⟩ := reg2 hx
  have heq := eq_of_subset_of_card_le (hsub y) (by omega)
  exact tag_eq hd (heq.symm ▸ hsub x hd) hm

def Normal (a : ℕ → ℤ) : Prop := res a 15 3 = 0 ∧ res a 40 8 = 0

theorem normalized (hc : Covers N) :
    ∃ a : ℕ → ℤ, Normal a ∧ ∀ z : ℤ, ∃ d ∈ N, z ≡ a d [ZMOD (d:ℤ)] := by
  obtain ⟨b,hb⟩ := hc
  let s := 9*b 40 + 16*b 15
  refine ⟨fun d => b d - s,?_,?_⟩
  · unfold Normal res
    dsimp [s]
    omega
  · intro z
    obtain ⟨d,hd,h⟩ := hb (z+s)
    exact ⟨d,hd,by simpa only [add_sub_cancel_right] using h.sub (Int.ModEq.refl s)⟩

theorem shape (hs : N ⊆ U) (hn : Normal a)
    (ha : ∀ z : ℤ, ∃ d ∈ N, z ≡ a d [ZMOD (d:ℤ)]) :
    (missed N a).card ≤ 5 ∧ F ⊆ N ∧ T ⊆ N ∧ 45 ∈ N := by
  let X := missed N a
  let u := res a 10 2
  let v := res a 20 4
  let w := res a 30 6
  have hu : u ∈ range 2 := res_lt _ _ _ (by decide)
  have hv : v ∈ range 4 := res_lt _ _ _ (by decide)
  have hw : w ∈ range 6 := res_lt _ _ _ (by decide)
  have h24 : X ⊆ range 24 := by
    intro x hx
    exact (mem_filter.mp (mem_erase.mp hx).2).1
  have hgrid (x : ℕ) (hx : x ∈ X) (e : ℕ) (he : e ∉ N) :
      3 ≤ (R x).card ∨ 5 ≤ score e u v w x ∨
        (45 ∈ N ∧ 2 ≤ (R x).card ∧ 4 ≤ score e u v w x) := by
    have hbound := scoreBound N a hn.1 hn.2 e he x
    rcases grid hs a ha x (missed_nohit hx) with h|h|⟨h₁,h₂,h₃⟩
    · exact .inl h
    · exact .inr (.inl (h.trans hbound))
    · exact .inr (.inr ⟨h₁,h₂,h₃.trans hbound⟩)
  have h5 (e : ℕ) (he : e ∉ N) (he' : e ∈ insert 0 F) :
      5 ≤ X.card → X.card = 5 ∧ e = 0 := by
    intro hX
    by_cases ht : ∃ y : ℕ, 3 ≤ (R y).card
    · obtain ⟨y,hy⟩ := ht
      have hY := reg3 hy
      have hsub : X ⊆ fullZone e u v w (y%12) := by
        intro x hx
        refine mem_filter.mpr ⟨h24 hx,?_⟩
        rcases hgrid x hx e he with h|h|⟨_,h₂,h₃⟩
        · have hh : 36 ∈ T := by unfold T; decide
          exact .inl (tag_eq (reg3 h hh) (hY hh) (by decide))
        · exact .inr (.inl h)
        · obtain ⟨d,hd,hm⟩ := reg2 h₂
          have hxy := tag_eq hd (hY (mem_filter.mp hd).1) hm
          exact .inr (.inr ⟨by omega,h₃⟩)
      have le := card_le_card hsub
      obtain ⟨heq,h0⟩ := certFull e he' u hu v hv w hw _
        (mem_range.mpr (Nat.mod_lt y (by decide))) (hX.trans le)
      exact ⟨le_antisymm (le.trans heq.le) hX,h0⟩
    · obtain ⟨r,hr,hres⟩ : ∃ r ∈ range 3, ∀ x, 2 ≤ (R x).card → x%3 = r := by
        by_cases he2 : ∃ y, 2 ≤ (R y).card
        · obtain ⟨y,hy⟩ := he2
          exact ⟨y%3,mem_range.mpr (Nat.mod_lt _ (by decide)),fun _ h => pairsAgree h hy⟩
        · exact ⟨0,by decide,fun x h => (he2 ⟨x,h⟩).elim⟩
      have hsub : X ⊆ partialZone e u v w r 3 := by
        intro x hx
        refine mem_filter.mpr ⟨h24 hx,?_⟩
        rcases hgrid x hx e he with h|h|⟨_,h₂,h₃⟩
        · exact (ht ⟨x,h⟩).elim
        · exact .inl h
        · exact .inr ⟨hres x h₂,h₃⟩
      have le := card_le_card hsub
      obtain ⟨heq,h0⟩ := certPartial e he' u hu v hv w hw r hr (hX.trans le)
      exact ⟨le_antisymm (le.trans heq.le) hX,h0⟩
  have h0 : 0 ∉ N := fun h => (by unfold U B F T; decide : 0 ∉ U) (hs h)
  have hle : X.card ≤ 5 := by
    by_contra h
    exact h (h5 0 h0 (mem_insert_self _ _) (by omega)).1.le
  obtain ⟨hX,_,hnarr⟩ := missed_small hle
  change X.card = 5 at hX
  refine ⟨hle,?_,?_,?_⟩
  · intro d hd
    by_contra hbad
    have hd0 := (h5 d hbad (mem_insert_of_mem hd) hX.ge).2
    exact (by unfold F; decide : 0 ∉ F) (hd0 ▸ hd)
  · by_contra hmiss
    obtain ⟨r,hr,hr'⟩ : ∃ r ∈ range 6, ∀ x, 2 ≤ (R x).card → x%6 = r := by
      by_cases he2 : ∃ y, 2 ≤ (R y).card
      · obtain ⟨y,hy⟩ := he2
        exact ⟨y%6,mem_range.mpr (Nat.mod_lt _ (by decide)),fun _ h =>
          absentAgreement hmiss h hy⟩
      · exact ⟨0,by decide,fun x h => (he2 ⟨x,h⟩).elim⟩
    have hsub : X ⊆ partialZone 0 u v w r 6 := by
      intro x hx
      refine mem_filter.mpr ⟨h24 hx,?_⟩
      rcases hgrid x hx 0 h0 with h|h|⟨_,h₂,h₃⟩
      · exact (hmiss (fun d hd => (mem_filter.mp (reg3 h hd)).2.1)).elim
      · exact .inl h
      · exact .inr ⟨hr' x h₂,h₃⟩
    exact (not_le_of_gt (certMiss u hu v hv w hw r hr)) (hX.ge.trans (card_le_card hsub))
  · by_contra h45
    have hsub : X ⊆ splitZone u v w (res a 36 12) := by
      intro x hx
      refine mem_filter.mpr ⟨h24 hx,?_⟩
      rcases hgrid x hx 0 h0 with h|h|⟨h,_,_⟩
      · have h36 := reg3 h (by unfold T; decide : 36 ∈ T)
        exact .inl (res_of_hit (m:=12) (mem_filter.mp h36).2.2)
      · exact .inr h
      · exact (h45 h).elim
    obtain ⟨heq,hfalse⟩ := certSplit u hu v hv w hw _ (res_lt a 36 12 (by decide))
      (hX.ge.trans (card_le_card hsub))
    have hy := eq_of_subset_of_card_le hsub (heq.le.trans hX.ge)
    change narrow X = true at hnarr
    rw [hy,hfalse] at hnarr
    contradiction
end E1189.Zones
