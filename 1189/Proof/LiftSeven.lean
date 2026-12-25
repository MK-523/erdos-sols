import ExtendedPool

/-! If the seven congruences divert a point from the remaining system,
they must jointly divert all seven of its lifts. In particular, the point
is constrained modulo both 3 and 8. -/
namespace E1189.HighLow
open Finset E1189.Zones

set_option maxHeartbeats 50000000
set_option maxRecDepth 64000

theorem wide3 : ∀ b ∈ range 5, ∀ c ∈ range 7, ∀ d ∈ range 9,
    11 ≤ (gap 3 b c d).card := by decide +kernel

theorem holes_wide3 (N : Finset ℕ) (a : ℕ → ℤ) (absent : 3 ∉ N) (v : ℕ) :
    6 ≤ ((holes24 N a).erase v).card := by
  have bound : 11 ≤ (baseGap N a).card := by
    have h : valAt N a 3 = 3 := by rw [valAt, if_neg absent]
    rw [baseGap,h]
    exact wide3 _ (val_lt N a 4 (by decide)) _ (val_lt N a 6 (by decide))
      _ (val_lt N a 8 (by decide))
  have step (S : Finset ℕ) (d : ℕ) : S.card ≤ (S.erase d).card + 1 := by
    by_cases h : d ∈ S
    · rw [card_erase_of_mem h]
      omega
    · rw [erase_eq_of_notMem h]
      omega
  have ha := step (baseGap N a) (valAt N a 24)
  have hb := step (missed N a) (res a 12 12)
  have hc := step ((missed N a).erase (res a 12 12)) (res a 12 12 + 12)
  have hd := step (((missed N a).erase (res a 12 12)).erase (res a 12 12 + 12)) (res a 48 24)
  have he := step (holes24 N a) v
  unfold holes24 at *
  unfold missed at *
  omega

def sevenResidue (a : ℕ → ℤ) := ((16*a 21 + 9*a 56)%24).toNat

theorem forced_seven (a : ℕ → ℤ)
    (ha : ∀ z : ℤ, ∃ d ∈ coreSet 3 ∪ G, z ≡ a d [ZMOD (d:ℤ)])
    {x : ℕ} (hx : x < 24) (ne : x ≠ sevenResidue a)
    (y : ℤ) (xy : (x:ℤ) ≡ y [ZMOD 24]) :
    ∃ d ∈ coreSet 3, y ≡ a d [ZMOD (d:ℤ)] := by
  by_contra miss
  let A := G.filter fun d => y ≡ a d [ZMOD ((d/7:ℕ):ℤ)]
  have full : 7 ≤ A.card := by
    apply gridCount (L:=720) a y
    · have sep : ∀ d ∈ G, ∀ i ∈ range 7, ∀ j ∈ range 7,
          (i*720)%d = (j*720)%d → i=j := by decide +kernel
      exact fun d hd => sep d (mem_filter.mp hd).1
    · intro i
      obtain ⟨d,hd,hit⟩ := ha (y + ↑(i*720))
      rcases mem_union.mp hd with hd | hd
      · have div : ∀ d ∈ coreSet 3, d ∣ 720 := by decide +kernel
        exact (miss ⟨d,hd,(keep _ (div d hd) i).trans hit⟩).elim
      · have div : ∀ d ∈ G, d/7 ∣ 720 ∧ d/7 ∣ d := by decide +kernel
        obtain ⟨c,e⟩ := div d hd
        exact ⟨d,mem_filter.mpr ⟨hd,(keep y c i).trans
          (hit.of_dvd (Int.natCast_dvd_natCast.mpr e))⟩,hit⟩
  have eq : A = G := eq_of_subset_of_card_le (filter_subset _ _)
    (by rw [show G.card = 7 by decide]; exact full)
  have h3 : y ≡ a 21 [ZMOD 3] :=
    (mem_filter.mp (show 21 ∈ A by rw [eq]; decide)).2
  have h8 : y ≡ a 56 [ZMOD 8] :=
    (mem_filter.mp (show 56 ∈ A by rw [eq]; decide)).2
  apply ne
  unfold sevenResidue
  unfold Int.ModEq at *
  omega

theorem lifted_seven (a : ℕ → ℤ)
    (ha : ∀ z : ℤ, ∃ d ∈ coreSet 3 ∪ G, z ≡ a d [ZMOD (d:ℤ)])
    {x : ℕ} (hx : x ∈ (holes24 (coreSet 3 ∩ U) a).erase (sevenResidue a)) :
    ∀ z : ℤ, (x:ℤ) ≡ z [ZMOD 24] →
       ∃ d ∈ coreSet 3 ∩ U, z ≡ a d [ZMOD (d:ℤ)] := by
  have sub : coreSet 3 ⊆ U ∪ {12,16,48} := by decide +kernel
  obtain ⟨ne,hx⟩ := mem_erase.mp hx
  obtain ⟨h48,h⟩ := mem_erase.mp hx
  obtain ⟨h12',h⟩ := mem_erase.mp h
  obtain ⟨h12,hh⟩ := mem_erase.mp h
  have hx24 : x < 24 := mem_range.mp (mem_filter.mp (mem_erase.mp hh).2).1
  intro z hz
  obtain ⟨y, keep, miss16⟩ : ∃ y : ℤ, z ≡ y [ZMOD 360] ∧ ¬ y ≡ a 16 [ZMOD 16] := by
    by_cases seen : z ≡ a 16 [ZMOD 16]
    · exact ⟨z + 360, by unfold Int.ModEq; omega, by unfold Int.ModEq at *; omega⟩
    · exact ⟨z,Int.ModEq.refl _,seen⟩
  have xy : (x:ℤ) ≡ y [ZMOD 24] :=
    hz.trans (keep.of_dvd (by decide : (24 : ℤ) ∣ 360))
  obtain ⟨d,hd,hit⟩ := forced_seven a ha hx24 ne y xy
  rcases mem_union.mp (sub hd) with inU | extra
  · have divides : ∀ j ∈ U, j ∣ 360 := by decide
    have dv : (d : ℤ) ∣ 360 := Int.natCast_dvd_natCast.mpr (divides d inU)
    exact ⟨d,mem_inter.mpr ⟨hd,inU⟩,(keep.of_dvd dv).trans hit⟩
  · simp only [mem_insert, mem_singleton] at extra
    rcases extra with rfl | rfl | rfl
    · have eq : x%12 = res a 12 12 :=
        res_of_hit ((xy.of_dvd (by decide : (12:ℤ) ∣ 24)).trans hit)
      omega
    · exact (miss16 hit).elim
    · have eq : x%24 = res a 48 24 :=
        res_of_hit (xy.trans (hit.of_dvd (by decide : (24:ℤ) ∣ 48)))
      omega

theorem three_obstruction : ¬ Covers (coreSet 3 ∪ G) := by
  rintro ⟨b,hb⟩
  let z := 16*b 15 + 9*b 40
  let a := fun d => b d - z
  have ha : ∀ x : ℤ, ∃ d ∈ coreSet 3 ∪ G, x ≡ a d [ZMOD (d:ℤ)] := by
    intro x
    obtain ⟨d,hd,hit⟩ := hb (x+z)
    exact ⟨d,hd,by simpa only [a,add_sub_cancel_right] using hit.sub (Int.ModEq.refl z)⟩
  have z15 : res a 15 3 = 0 := by unfold res a z; norm_num; omega
  have z40 : res a 40 8 = 0 := by unfold res a z; norm_num; omega
  let N := coreSet 3 ∩ U
  let W := (holes24 N a).erase (sevenResidue a)
  have lo : 6 ≤ W.card := holes_wide3 N a (by unfold N; decide +kernel) _
  have tail : ∀ x ∈ W, x ∈ missed N a := fun x hx => mem_of_mem_erase
    (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hx)))
  have contain : W ⊆ range 24 := fun x hx =>
    (mem_filter.mp (mem_erase.mp (tail x hx)).2).1
  have hi := zone_bound inter_subset_right z15 z40 contain (fun x hx =>
    local_grid inter_subset_right a x (lifted_seven a ha hx) (missed_nohit (tail x hx)))
  omega

theorem lower24 {k v : ℕ} (hk : 24 ≤ k) (h : v ∈ Largest k) : 60 ≤ v := by
  obtain ⟨S,hs,hc,rfl⟩ := h
  by_contra low
  have sub := Subset.trans ((pool_spec hs).mpr (show S.sup id ≤ 59 by omega)) p59
  have nG : G.card = 7 := by decide +kernel
  obtain ⟨d,hd,rfl⟩ := full_shape hs sub (by omega) (by omega)
  simp only [mem_insert,mem_singleton] at hd
  rcases hd with rfl | rfl | rfl
  · exact three_obstruction hs.2.1
  · exact hs.2.2 _ (by decide +kernel) augmented4
  · exact hs.2.2 _ (by decide +kernel) augmented6

#print axioms lower24
end E1189.HighLow
