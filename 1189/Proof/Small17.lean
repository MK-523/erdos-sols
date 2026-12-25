import Look

namespace E1189.Seven
open Finset Zones

def val120 (N : Finset ℕ) (a : ℕ → ℤ) :=
  if 120 ∈ N then res a 120 24 else 24

def H (N : Finset ℕ) (a : ℕ → ℤ) :=
  M (valAt N a 2) (valAt N a 3) (valAt N a 4)

/-- For each surviving residue modulo 24, five translates are needed.
The class modulo 120 can help at just one residue modulo 24. -/
theorem force5 {N : Finset ℕ} (hs : N ⊆ insert 120 V)
    (a : ℕ → ℤ) (ha : ∀ z : ℤ, ∃ d ∈ N, z ≡ a d [ZMOD (d : ℤ)])
    (hn : Normal a) (e : ℕ) (he : e ∉ N) (x : ℕ) (hx : x ∈ H N a)
    (hx24 : x ≠ valAt N a 24) :
    let q := score e (res a 10 2) (res a 20 4) (res a 30 6) x
    4 ≤ q ∧ (5 ≤ q ∨ x = val120 N a) := by
  let Y := Active F N a 5 x
  let C := if x = val120 N a then insert 120 Y else Y
  have hsub : C ⊆ insert 120 F := by
    have h : Y ⊆ F := filter_subset _ _
    unfold C
    split
    · exact insert_subset_insert 120 h
    · exact fun _ hm => mem_insert_of_mem (h hm)
  have hsep : ∀ d ∈ insert 120 F, ∀ i ∈ range 5, ∀ j ∈ range 5,
      (i*24)%d = (j*24)%d → i = j := by unfold F; decide +kernel
  have hcount : 5 ≤ C.card := by
    apply gridCount (L:=24) a x (fun d hd => hsep d (hsub hd))
    intro i
    obtain ⟨d,hd,hh⟩ := ha (x + ↑(i*24))
    refine ⟨d,?_,hh⟩
    have hh' (m : ℕ) (hm : m ∣ 24) (hdm : m ∣ d) : x%m = res a d m :=
      res_of_hit ((keep x hm i).trans (hh.of_dvd (Int.natCast_dvd_natCast.mpr hdm)))
    obtain ⟨hlt,h2,h3,h4⟩ := mem_filter.mp hx
    have hbad (hd' : d ∈ insert 24 A) : False := by
      have hdiv : ∀ d ∈ insert 24 A, d ∣ 24 := by unfold A; decide
      have heq : x%d = valAt N a d := by
        rw [valAt,if_pos hd]
        exact hh' d (hdiv d hd') (dvd_refl _)
      have hm : x%24 = x := Nat.mod_eq_of_lt (mem_range.mp hlt)
      simp only [A,mem_insert,mem_singleton] at hd'
      rcases hd' with rfl|rfl|rfl|rfl <;> first | contradiction | exact hx24 (hm.symm.trans heq)
    rcases mem_insert.mp (hs hd) with h|h
    · subst d
      have heq : x = val120 N a := by
        rw [val120,if_pos hd,← hh' 24 (by decide) (by decide),Nat.mod_eq_of_lt (mem_range.mp hlt)]
      simp [C,heq]
    · rcases mem_union.mp h with h'|h'
      · rcases mem_union.mp h' with h₁|h₁
        · exact (hbad (mem_insert_of_mem h₁)).elim
        · have hdiv : ∀ t ∈ F, t/5 ∣ 24 ∧ t/5 ∣ t := by unfold F; decide
          obtain ⟨hL,hd'⟩ := hdiv d h₁
          have hm : d ∈ Y := mem_filter.mpr ⟨h₁,hd,
            (keep x hL i).trans (hh.of_dvd (Int.natCast_dvd_natCast.mpr hd'))⟩
          unfold C
          split
          · exact mem_insert_of_mem hm
          · exact hm
      · exact (hbad (mem_insert.mpr (.inl (mem_singleton.mp h')))).elim
  have hsc := scoreBound N a hn.1 hn.2 e he x
  change Y.card ≤ _ at hsc
  dsimp only
  unfold C at hcount
  split at hcount
  · rename_i hy
    have hle := card_insert_le 120 Y
    exact ⟨by omega,.inr hy⟩
  · exact ⟨by omega,.inl (hcount.trans hsc)⟩

theorem need17 {N : Finset ℕ} (hs : N ⊆ insert 120 V)
    (hc : Covers N) : insert 120 V ⊆ N := by
  obtain ⟨a,hn,ha⟩ := normalized hc
  let r := valAt N a 2
  let s := valAt N a 3
  let t := valAt N a 4
  let u := res a 10 2
  let v := res a 20 4
  let w := res a 30 6
  let Y : Finset ℕ := {valAt N a 24, val120 N a}
  have hY : Y.card ≤ 2 := by
    have h := card_insert_le (valAt N a 24) ({val120 N a} : Finset ℕ)
    rw [card_singleton] at h
    exact h
  have hu : u ∈ range 2 := res_lt _ _ _ (by decide)
  have hv : v ∈ range 4 := res_lt _ _ _ (by decide)
  have hw : w ∈ range 6 := res_lt _ _ _ (by decide)
  have h0 : 0 ∉ N := fun h => (by unfold V A F; decide : 0 ∉ insert 120 V) (hs h)
  have hM : (M r s t).card ≤ 5 := by
    let J := (range 24).filter fun x => 5 ≤ score 0 u v w x
    have hsub : M r s t ⊆ J ∪ Y := by
      intro x hx
      apply mem_union.mpr
      by_cases h24 : x = valAt N a 24
      · exact .inr (mem_insert.mpr (.inl h24))
      rcases (force5 hs a ha hn 0 h0 x hx h24).2 with he|he
      · exact .inl (mem_filter.mpr ⟨(mem_filter.mp hx).1,he⟩)
      · exact .inr (mem_insert.mpr (.inr (mem_singleton.mpr he)))
    exact (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (cScore u hu v hv w hw) hY))
  obtain ⟨hr,hs',ht⟩ := cBase _ (val_lt N a 2 (by decide))
    _ (val_lt N a 3 (by decide)) _ (val_lt N a 4 (by decide)) hM
  have must (e : ℕ) (he : e ∈ insert 0 F) (he' : e ∉ N) :
      e = 0 ∧ Y ⊆ M r s t := by
    have h1 : bad r s t e u v w 5 ⊆ Y := by
      intro x hx
      obtain ⟨hm,hlt⟩ := mem_filter.mp hx
      by_cases h24 : x = valAt N a 24
      · exact mem_insert.mpr (.inl h24)
      have h := (force5 hs a ha hn e he' x hm h24).2.resolve_left (not_le_of_gt hlt)
      exact mem_insert.mpr (.inr (mem_singleton.mpr h))
    have h2 : bad r s t e u v w 4 ⊆ ({valAt N a 24} : Finset ℕ) := by
      intro x hx
      obtain ⟨hm,hlt⟩ := mem_filter.mp hx
      apply mem_singleton.mpr
      by_contra h24
      exact (not_le_of_gt hlt) (force5 hs a ha hn e he' x hm h24).1
    obtain ⟨h₁,h₂⟩ := cSeventeen e he u hu v hv w hw
      r (mem_range.mpr hr) s (mem_range.mpr hs') t (mem_range.mpr ht)
      ((card_le_card h1).trans hY) ((card_le_card h2).trans (card_singleton _).le)
    have eq := eq_of_subset_of_card_le h1 (hY.trans h₂)
    exact ⟨h₁,eq ▸ (show bad r s t e u v w 5 ⊆ M r s t from filter_subset _ _)⟩
  have hys := (must 0 (mem_insert_self _ _) h0).2
  have h24 : valAt N a 24 < 24 := mem_range.mp
    (mem_filter.mp (hys (mem_insert_self _ _))).1
  have h120 : val120 N a < 24 := mem_range.mp
    (mem_filter.mp (hys (mem_insert_of_mem (mem_singleton_self _)))).1
  have hmust (d : ℕ) (h : valAt N a d < d) : d ∈ N := by
    by_contra hbad
    simp [valAt,hbad] at h
  intro d hd
  rcases mem_insert.mp hd with h|h
  · subst d
    by_contra hbad
    simp [val120,hbad] at h120
  · rcases mem_union.mp h with h'|h'
    · rcases mem_union.mp h' with h₁|h₁
      · simp only [A,mem_insert,mem_singleton] at h₁
        rcases h₁ with rfl|rfl|rfl
        · exact hmust _ hr
        · exact hmust _ hs'
        · exact hmust _ ht
      · by_contra hbad
        have he := (must d (mem_insert_of_mem h₁) hbad).1
        exact (by unfold F; decide : 0 ∉ F) (he ▸ h₁)
    · rw [mem_singleton.mp h']
      exact hmust _ h24
end E1189.Seven
