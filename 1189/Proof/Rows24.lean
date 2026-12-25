import Grid24
namespace E1189.TwentyFour
open Finset Zones Seven FiveWays

variable {N : Finset ℕ} {a : ℕ → ℤ}

/-- Any row missed by the small moduli and the blocks of 2 and 7
must be covered by the 3 by 5 grid. -/
theorem leftGrid {I D : Finset ℕ} (hI : ∀ d ∈ I, d ∣ 24) (hD : D ⊆ T)
    (hN : N ⊆ I ∪ E ∪ D ∪ Cols ∪ {45} ∪ Z)
    (ha : ∀ z : ℤ, ∃ d ∈ N, z ≡ a d [ZMOD (d:ℤ)])
    {x : ℕ} (hx : x ∈ range 24) (h0 : Free (N ∩ I) a x)
    (he : x ∉ Rows E N a 2) (hz : x ∉ Rows Z N a 7) :
    3 ≤ (Active D N a 3 x).card ∨ 5 ≤ (Active Cols N a 5 x).card ∨
    (45 ∈ N ∧ 2 ≤ (Active D N a 3 x).card ∧ 4 ≤ (Active Cols N a 5 x).card) := by
  obtain ⟨y,hxy,hy⟩ := avoid (U:=I) (L:=24) (by decide +kernel) (by decide)
    hI (by decide) hx he ⟨x,Int.ModEq.refl _,h0⟩
  have hI' : ∀ d ∈ I ∪ E, d ∣ 48 := by
    intro d hd
    rcases mem_union.mp hd with h|h
    · exact dvd_trans (hI d h) (by decide)
    · exact (by decide : ∀ m ∈ E, m ∣ 48) d h
  apply mixedGrid hI' hD a x y hxy hy
  intro z hz'
  by_contra hbad
  let U := I ∪ E ∪ D ∪ Cols ∪ {45}
  have hp : ∀ d ∈ U, d ∣ 720 := by
    intro d hd
    rcases mem_union.mp hd with h|h
    · rcases mem_union.mp h with h'|h'
      · rcases mem_union.mp h' with h''|h''
        · exact dvd_trans (hI' d h'') (by decide)
        · exact (by decide : ∀ t ∈ T, t ∣ 720) d (hD h'')
      · exact (by decide : ∀ t ∈ Cols, t ∣ 720) d h'
    · rw [mem_singleton.mp h]; decide
  have hf : Free (N ∩ U) a z := by
    intro d hd ht
    exact hbad ⟨d,(mem_inter.mp hd).1,(mem_inter.mp hd).2,ht⟩
  obtain ⟨v,_,hv⟩ := avoid (L:=720) (by decide +kernel) (by decide)
    hp (by decide) hx hz ⟨z,hxy.trans hz',hf⟩
  obtain ⟨d,hd,ht⟩ := ha v
  exact hv d (mem_inter.mpr ⟨hd,hN hd⟩) ht

theorem colBound (h : Normal a) {e : ℕ} (he : e ∉ N) (x : ℕ) :
    (Active Cols N a 5 x).card ≤ score e (res a 10 2) (res a 20 4) (res a 30 6) x +
      if 60 ∈ N ∧ x%12 = res a 60 12 then 1 else 0 := by
  let P := fun d : ℕ => d ∈ N ∧ (x:ℤ) ≡ a d [ZMOD ((d/5:ℕ):ℤ)]
  have h60 := cardStep (P:=P) 60 F (Q:=60 ∈ N ∧ x%12 = res a 60 12)
    (fun hh => ⟨hh.1,res_of_hit hh.2⟩)
  exact h60.trans (Nat.add_le_add_right (scoreBound N a h.1 h.2 e he x) _)

def subRow (N : Finset ℕ) (a : ℕ → ℤ) :=
  if Twin ⊆ N ∧ 45 ∈ N then res a 18 6 else 6

theorem subRowBound (N : Finset ℕ) (a : ℕ → ℤ) : subRow N a ∈ range 7 := by
  have h := mem_range.mp (res_lt a 18 6 (by decide))
  unfold subRow
  split <;> exact mem_range.mpr (by omega)

def feasible (N : Finset ℕ) (a : ℕ → ℤ) :=
  (range 24).filter fun x =>
    5 ≤ (Active Cols N a 5 x).card + if x%6 = subRow N a then 1 else 0

theorem covered24 (hs : N ⊆ All24)
    (ha : ∀ z : ℤ, ∃ d ∈ N, z ≡ a d [ZMOD (d:ℤ)]) :
    gaps (valAt N a 3) (valAt N a 4) (valAt N a 8) ⊆
    oneClass 12 N a ∪ oneClass 24 N a ∪ Rows E N a 2 ∪ Rows Z N a 7 ∪ feasible N a := by
  intro x hx
  obtain ⟨hr,h3,h4,h8⟩ := mem_filter.mp hx
  by_contra hh
  simp only [mem_union,not_or] at hh
  obtain ⟨⟨⟨⟨h12,h24⟩,he⟩,hz⟩,hf⟩ := hh
  have start : Free (N ∩ Start) a x := by
    intro d hd hit
    obtain ⟨hn,h⟩ := mem_inter.mp hd
    have heq : x%d = valAt N a d := by
      rw [valAt,if_pos hn]
      exact res_of_hit hit
    rcases mem_union.mp h with h|h
    · simp only [Core,mem_insert,mem_singleton] at h
      rcases h with rfl|rfl|rfl <;> contradiction
    · simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl
      · exact h12 (mem_filter.mpr ⟨hr,heq⟩)
      · exact h24 (mem_filter.mpr ⟨hr,heq⟩)
  have bound := leftGrid (I:=Start) (D:=Twin) (by decide) (by decide) hs ha hr start he hz
  have hT : Active Twin N a 3 x ⊆ Twin := filter_subset _ _
  have hcnt : (Active Twin N a 3 x).card ≤ 2 :=
    (card_le_card hT).trans (by decide)
  apply hf
  refine mem_filter.mpr ⟨hr,?_⟩
  rcases bound with h|h|⟨h45,h3',h5'⟩
  · omega
  · omega
  · have hrev := (eq_of_subset_of_card_le hT (by exact h3')).symm.subset
    have hN : Twin ⊆ N := fun d hd => (mem_filter.mp (hrev hd)).2.1
    have hv : x%6 = res a 18 6 :=
      res_of_hit (mem_filter.mp (hrev (by decide : 18 ∈ Twin))).2.2
    rw [subRow,if_pos (show Twin ⊆ N ∧ 45 ∈ N from ⟨hN,h45⟩),if_pos hv]
    omega

end E1189.TwentyFour
