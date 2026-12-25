import FinishGap

/-! Reduced pools through 69. Each contains at most two moduli
outside the pool at 59. At the thresholds below every admissible
system must omit two specific moduli from the pool at 55. -/
namespace E1189.HighLow
open Finset

set_option maxHeartbeats 50000000
set_option maxRecDepth 64000

def G : Finset ℕ := {7,14,21,28,35,42,56}
def H : Finset ℕ := G ∪ {60,63}
def coreSet (d : ℕ) := (u55.erase 2).erase d

theorem p59 : pool 59 ⊆ u55 ∪ G := by decide +kernel
theorem p69 : pool 69 ⊆ u55 ∪ H := by decide +kernel

theorem unblock {S : Finset ℕ} (hn : ¬ Covers S) (hb : blocked S=true) : False := by
  obtain ⟨T, ht, hs⟩ := List.any_eq_true.mp hb
  exact hn (mono (of_decide_eq_true hs).1 (known_covers T ht))

theorem core_shape {S : Finset ℕ} (hs : ¬ Covers S) (sub : S ⊆ u55)
    (size : 17 ≤ S.card) : ∃ d ∈ ({3,4,6} : Finset ℕ), S = coreSet d := by
  have len : u55.card = 19 := by decide +kernel
  have few := card_le_card sub
  by_cases full : S.card = 19
  · have eq := eq_of_subset_of_card_le sub (by omega)
    exact (unblock hs (by rw [eq]; exact b55)).elim
  by_cases one : S.card = 18
  · obtain ⟨d, hd, eq⟩ := one_missing sub (by omega)
    exact (unblock hs (by rw [eq]; exact b55a d hd)).elim
  have proper : S ⊂ u55 := Finset.ssubset_iff_subset_ne.mpr ⟨sub, by
    intro eq; rw [eq] at size one full; omega⟩
  obtain ⟨d, hd, no⟩ := exists_of_ssubset proper
  have len' := card_erase_of_mem hd
  obtain ⟨e,he,eq⟩ := one_missing (subset_erase.mpr ⟨sub,no⟩) (by omega)
  obtain ⟨ne, mem⟩ := mem_erase.mp he
  rcases lt_or_gt_of_ne ne with ed | de
  · rw [erase_right_comm] at eq
    rcases b55b e mem d hd ed with ⟨rfl, good⟩ | bad
    · exact ⟨d,good,eq⟩
    · exact (unblock hs (eq.symm ▸ bad)).elim
  · rcases b55b d hd e mem de with ⟨rfl, good⟩ | bad
    · exact ⟨e,good,eq⟩
    · exact (unblock hs (eq.symm ▸ bad)).elim

theorem full_shape {S W : Finset ℕ} (hs : Irred S) (sub : S ⊆ u55 ∪ W)
    (large : 20 ≤ S.card) (size : 17 + W.card ≤ S.card) :
    ∃ d ∈ ({3,4,6} : Finset ℕ), S = coreSet d ∪ W := by
  have split : S ⊆ (S ∩ u55) ∪ W := by
    intro d hd
    exact mem_union.mpr ((mem_union.mp (sub hd)).imp_left (fun h => mem_inter.mpr ⟨hd,h⟩))
  have small := (card_le_card split).trans (card_union_le _ _)
  have len : u55.card = 19 := by decide +kernel
  have proper : S ∩ u55 ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left,by
    intro eq
    have h := card_le_card (show S ∩ u55 ⊆ u55 from inter_subset_right)
    rw [eq] at h
    omega⟩
  obtain ⟨d,hd,e⟩ := core_shape (hs.2.2 _ proper) inter_subset_right (by omega)
  have num : ∀ d ∈ ({3,4,6} : Finset ℕ), (coreSet d).card = 17 := by decide +kernel
  rw [e] at split
  exact ⟨d,hd,eq_of_subset_of_card_le split ((card_union_le _ _).trans (by rw [num d hd]; exact size))⟩

/-- The seven moduli in G suffice to cover any progression modulo 120. -/
theorem expand120 {D : Finset ℕ} (disj : Disjoint D G)
    (hc : Covers (insert 120 D)) : Covers (D ∪ G) := by
  obtain ⟨a,ha⟩ := hc
  let j := fun d : ℕ => if d = 56 then 7 else d/7
  let f := fun d => if d ∈ D then a d else a 120 + 120 * (j d:ℤ)
  refine ⟨f,fun x => ?_⟩
  obtain ⟨d,hd,h⟩ := ha x
  rcases mem_insert.mp hd with rfl | mem
  · have eq := Int.modEq_iff_dvd.mp h.symm
    obtain ⟨t,ht⟩ := eq
    have rep : ∀ i ∈ range 7, ∃ g ∈ G, j g % 7 = i ∧ g ∣ 840 := by unfold j; decide +kernel
    obtain ⟨g,hg,e,dv⟩ := rep (t%7).toNat (mem_range.mpr (by omega))
    have out : g ∉ D := fun hg' => disjoint_left.mp disj hg' hg
    refine ⟨g,mem_union_right _ hg, ?_⟩
    simp only [f,if_neg out]
    apply Int.ModEq.of_dvd (show (g:ℤ) ∣ 840 from Int.natCast_dvd_natCast.mpr dv)
    unfold Int.ModEq
    norm_num at ht
    omega
  · exact ⟨d,mem_union_left _ mem,by simpa only [f,if_pos mem] using h⟩

def aug4 : Assignment := [(3,0),(5,0),(6,1),(8,0),(9,2),(10,1),(12,10),(15,2),(16,4),
  (18,8),(20,3),(24,4),(30,29),(36,14),(40,13),(48,44),(120,113)]
def aug6 : Assignment := [(3,0),(4,0),(5,0),(8,2),(9,1),(10,1),(12,1),(15,2),(16,6),
  (18,7),(20,3),(24,14),(30,29),(36,31),(40,13),(48,46),(120,113)]
def aug3 : Assignment := [(4,0),(5,0),(6,1),(8,2),(9,0),(10,1),(12,2),(15,2),(16,6),
  (18,3),(20,3),(24,22),(30,29),(36,33),(40,13),(45,24),(48,30),(60,27),(120,113)]

theorem augmented4 : Covers ((coreSet 4).erase 45 ∪ G) := by
  apply expand120 (by decide +kernel)
  exact mono (by decide +kernel : mods aug4 ⊆ _) (cert (L:=720) (by decide +kernel))

theorem augmented6 : Covers ((coreSet 6).erase 45 ∪ G) := by
  apply expand120 (by decide +kernel)
  exact mono (by decide +kernel : mods aug6 ⊆ _) (cert (L:=720) (by decide +kernel))

theorem augmented3 : Covers (insert 60 (coreSet 3) ∪ G) := by
  apply expand120 (by decide +kernel)
  exact mono (by decide +kernel : mods aug3 ⊆ _) (cert (L:=720) (by decide +kernel))

theorem lower26 {k v : ℕ} (hk : 26 ≤ k) (h : v ∈ Largest k) : 70 ≤ v := by
  obtain ⟨S, hs, hc, rfl⟩ := h
  by_contra low
  have sub := Subset.trans ((pool_spec hs).mpr (show S.sup id ≤ 69 by omega)) p69
  have nH : H.card = 9 := by decide +kernel
  obtain ⟨d,hd,rfl⟩ := full_shape hs sub (by omega) (by omega)
  simp only [mem_insert,mem_singleton] at hd
  rcases hd with rfl | rfl | rfl
  · exact hs.2.2 _ (by decide +kernel) augmented3
  · exact hs.2.2 _ (by decide +kernel) augmented4
  · exact hs.2.2 _ (by decide +kernel) augmented6

#print axioms lower26
end E1189.HighLow
