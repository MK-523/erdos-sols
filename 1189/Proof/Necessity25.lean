import Support25

/-! The only way to attain the required number of residues uses
the entire projected system. -/
namespace E1189.TwentyFive
open Finset Zones Seven FiveWays HighLow
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000

theorem necessity25 (hsweep : ∀ u ∈ range 2, ∀ v ∈ range 4, ∀ w ∈ range 6,
    ∀ t ∈ range 12, ∀ r ∈ range 15, passes25 u v w t r)
    (N : Finset ℕ) (hN : N ⊆ insert 120 A25) (hc : Covers N) : insert 120 A25 ⊆ N := by
  obtain ⟨a,hn,ha⟩ := normalized hc
  obtain ⟨r,hr,ht,pr,pa⟩ := schedule N a
  have cover := windowCover hN hn ha pr pa
  let G := actualGap N a
  let X := window a r 0 0
  let Y := window a r 0 1
  let C := spare N a
  let D := bonusRows N a
  have zero : 0 ∉ N := fun h => (by decide +kernel : 0 ∉ insert 120 A25) (hN h)
  have raw (e : ℕ) (he : e ∉ N) : G ⊆ window a r e 0 ∪ C ∪ D := by
    intro x hx
    by_cases hd : x ∈ D
    · exact mem_union_right _ hd
    apply mem_union_left
    by_cases h : x ∈ C
    · exact mem_union_right _ h
    exact mem_union_left _ (cover e he 0 x hx h (fun g => (hd g).elim))
  have raw0 : G ⊆ X ∪ C ∪ D := raw 0 zero
  have broad : G ⊆ Y ∪ C := by
    intro x hx
    by_cases h : x ∈ C
    · exact mem_union_right _ h
    exact mem_union_left _ (cover 0 zero 1 x hx h (fun _ => le_rfl))
  have h1 := spareBound N a
  have h2 := bonusBound N a
  change C.card ≤ _ at h1
  change D.card ≤ _ at h2
  have c2 : C.card ≤ 2 := by split_ifs at h1 <;> omega
  have d1 : D.card ≤ 1 := by split_ifs at h2 <;> omega
  have cnt := countThree raw0
  have gp := gp_cert _ (val_lt N a 4 (by decide)) _ (val_lt N a 6 (by decide))
    _ (val_lt N a 8 (by decide)) _ (val_lt N a 12 (by decide))
  have low : 9 ≤ G.card := by
    by_contra h
    exact h (gp (by change G.card ≤ 10; omega)).1
  have six : 6 ≤ X.card := by omega
  have hw := hsweep _ (res_lt a 10 2 (by decide)) _ (res_lt a 20 4 (by decide))
    _ (res_lt a 30 6 (by decide)) _ (res_lt a 60 12 (by decide)) r hr
  obtain ⟨high,shape,comp⟩ := hw six
  change X.card ≤ 7 at high
  change singleParity Y ∨ (X.card = 6 ∧ pairBoth X) at shape
  have g10 : G.card ≤ 10 := by omega
  obtain ⟨_,n4,n6,n8,n12,_,ifNine⟩ := gp g10
  have big : G.card = 10 := by
    by_contra ne
    have nine : G.card = 9 := by omega
    obtain ⟨noPair,three⟩ := ifNine nine
    rcases shape with ⟨b,hb,par⟩|⟨size,hpair⟩
    · have sub : (G.filter fun x => x%2 = b) ⊆ C := by
        intro x hx
        obtain ⟨hg,eq⟩ := mem_filter.mp hx
        exact (mem_union.mp (broad hg)).resolve_left (fun hy => par x hy eq)
      have := (three b hb).trans (card_le_card sub)
      omega
    · have sub : X ⊆ G := by
        intro x hx
        by_contra hg
        have sh : G ⊆ X.erase x ∪ C ∪ D := by
          intro y hy
          have ne : y ≠ x := fun eq => hg (eq ▸ hy)
          rcases mem_union.mp (raw0 hy) with hu|hd
          · apply mem_union_left
            exact mem_union.mpr ((mem_union.mp hu).imp_left (fun hx => mem_erase.mpr ⟨ne,hx⟩))
          · exact mem_union_right _ hd
        have sg := countThree sh
        rw [card_erase_of_mem hx] at sg
        omega
      apply noPair
      intro b hb
      obtain ⟨x,hx,he,h₁,h₂⟩ := hpair b hb
      exact ⟨x,hx,he,sub h₁,sub h₂⟩
  have seven : 7 ≤ X.card := by omega
  obtain ⟨hr',restrict⟩ := comp seven
  have allT' := ht hr'
  have allS : strong ⊆ N := by
    intro e he
    by_contra hn
    have bound : (window a r e 0).card ≤ 6 := restrict e he
    have := countThree (raw e hn)
    omega
  have allB : B25 ⊆ N := by
    have need (d : ℕ) (v : valAt N a d < d) : d ∈ N := by
      by_contra h
      simp [valAt,h] at v
    intro d hd
    simp only [B25,mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl|rfl|rfl
    · exact need _ n4
    · exact need _ n6
    · exact need _ n8
    · exact need _ n12
  have n120 : 120 ∈ N := by by_contra h; rw [if_neg h] at h2; omega
  have h24 : 24 ∈ N := by
    by_contra h
    rw [if_neg h] at h1
    split at h1 <;> omega
  have hE : E ⊆ N := by
    by_contra h
    rw [if_neg h,if_pos h24] at h1
    omega
  have subset : insert 120 A25 ⊆ B25 ∪ {24} ∪ E ∪ T ∪ strong ∪ {120} := by decide +kernel
  exact Subset.trans subset (union_subset (union_subset (union_subset
    (union_subset (union_subset allB (singleton_subset_iff.mpr h24)) hE) allT') allS)
    (singleton_subset_iff.mpr n120))

end E1189.TwentyFive

