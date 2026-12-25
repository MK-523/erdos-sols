import HighLow
import MoreGap
namespace E1189.HighLow
open Finset E1189.Zones

def holes24 (N : Finset ℕ) (a : ℕ → ℤ) :=
  (((missed N a).erase (res a 12 12)).erase (res a 12 12 + 12)).erase (res a 48 24)

theorem holes_wide (N : Finset ℕ) (a : ℕ → ℤ)
    (absent : 3 ∉ N ∨ 4 ∉ N ∨ 6 ∉ N) : 6 ≤ (holes24 N a).card := by
  have bound : 10 ≤ (baseGap N a).card := by
    apply wide _ (val_lt N a 3 (by decide)) _ (val_lt N a 4 (by decide))
      _ (val_lt N a 6 (by decide)) _ (val_lt N a 8 (by decide))
    rcases absent with h | h | h <;> simp [valAt,h]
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
  unfold holes24
  unfold missed at *
  omega

theorem hole_lift {S : Finset ℕ} (sub : S ⊆ U ∪ {12,16,48})
    (a : ℕ → ℤ) (ha : ∀ z : ℤ, ∃ d ∈ S, z ≡ a d [ZMOD (d:ℤ)])
    {x : ℕ} (hx : x ∈ holes24 (S ∩ U) a) :
    ∀ z : ℤ, (x:ℤ) ≡ z [ZMOD 24] →
       ∃ d ∈ S ∩ U, z ≡ a d [ZMOD (d:ℤ)] := by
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
  obtain ⟨d,hd,hit⟩ := ha y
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

theorem obstruction {S : Finset ℕ} (sub : S ⊆ U ∪ {12,16,48})
    (absent : 3 ∉ S ∨ 4 ∉ S ∨ 6 ∉ S) : ¬ Covers S := by
  rintro ⟨b, hb⟩
  let z := 16*b 15 + 9*b 40
  let a := fun d => b d - z
  have ha : ∀ x : ℤ, ∃ d ∈ S, x ≡ a d [ZMOD (d:ℤ)] := by
    intro x
    obtain ⟨d,hd,hit⟩ := hb (x+z)
    exact ⟨d,hd,by simpa only [a,add_sub_cancel_right] using hit.sub (Int.ModEq.refl z)⟩
  have z15 : res a 15 3 = 0 := by unfold res a z; norm_num; omega
  have z40 : res a 40 8 = 0 := by unfold res a z; norm_num; omega
  have missing : 3 ∉ S ∩ U ∨ 4 ∉ S ∩ U ∨ 6 ∉ S ∩ U := by
    rcases absent with h | h | h <;> simp [h]
  have lo := holes_wide (S ∩ U) a missing
  have tail : ∀ x ∈ holes24 (S ∩ U) a, x ∈ missed (S ∩ U) a :=
    fun x hx => mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hx))
  have contain : holes24 (S ∩ U) a ⊆ range 24 :=
    fun x hx => (mem_filter.mp (mem_erase.mp (tail x hx)).2).1
  have hi := zone_bound inter_subset_right z15 z40 contain (fun x hx =>
    local_grid inter_subset_right a x (hole_lift sub a ha hx) (missed_nohit (tail x hx)))
  omega

theorem lower17 {k v : ℕ} (hk : 17 ≤ k) (h : v ∈ Largest k) : 56 ≤ v := by
  obtain ⟨S, hs, hc, rfl⟩ := h
  by_contra low
  obtain ⟨d,hd,eq⟩ := exceptional hs (by omega) (by omega)
  apply obstruction _ _ hs.2.1
  · rw [eq]
    exact Subset.trans (erase_subset _ _) (by decide : u55.erase 2 ⊆ U ∪ {12,16,48})
  · rw [eq]
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl | rfl | rfl <;> decide

#print axioms lower17
end E1189.HighLow
