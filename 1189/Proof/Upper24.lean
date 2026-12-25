import Rows24
import BigWins
namespace E1189.TwentyFour
open Finset Zones Seven FiveWays

variable {N : Finset ℕ} {a : ℕ → ℤ}

theorem feasibleBound (h : Normal a) {e : ℕ} (he : e ∈ insert 0 F) (hn : e ∉ N) :
    (feasible N a).card ≤ bound e (subRow N a) ∧
    (60 ∉ N → (feasible N a).card ≤ 4) := by
  let u := res a 10 2
  let v := res a 20 4
  let w := res a 30 6
  let r := res a 60 12
  let s := subRow N a
  have hu : u ∈ range 2 := res_lt _ _ _ (by decide)
  have hv : v ∈ range 4 := res_lt _ _ _ (by decide)
  have hw : w ∈ range 6 := res_lt _ _ _ (by decide)
  have hr : r ∈ range 12 := res_lt _ _ _ (by decide)
  have hs : s ∈ range 7 := subRowBound N a
  have aux (x : ℕ) (hx : x ∈ feasible N a) :
      5 ≤ points e u v w s x + if 60 ∈ N ∧ x%12 = r then 1 else 0 := by
    have hc := colBound h hn x
    have hh := (mem_filter.mp hx).2
    unfold points
    dsimp only [u,v,w,r,s]
    omega
  constructor
  · refine le_trans (card_le_card ?_) (scoreCap he hu hv hw hs hr)
    intro x hx
    refine mem_filter.mpr ⟨(mem_filter.mp hx).1,?_⟩
    have h₁ := aux x hx
    by_cases h₂ : x%12 = r
    · rw [if_pos h₂]
      exact h₁.trans (Nat.add_le_add_left (by split <;> decide) _)
    · rw [if_neg h₂]
      simpa [h₂] using h₁
  · intro h60
    refine le_trans (card_le_card ?_) (scoreCheck _ he _ hu _ hv _ hw _ hs).1
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,by simpa [h60] using aux x hx⟩

theorem allForced (hs : N ⊆ All24) (hc : Covers N) : All24 ⊆ N := by
  obtain ⟨a,hn,ha⟩ := normalized hc
  have h0 : 0 ∉ N := fun h => (by decide : 0 ∉ All24) (hs h)
  obtain ⟨hfeas,h60⟩ := feasibleBound hn (mem_insert_self _ _) h0
  have hlim : (feasible N a).card ≤ 5 := hfeas.trans (by unfold bound; split <;> decide)
  have h₁ := simple N a 12 2 (by decide +kernel)
  have h₂ := simple N a 24 1 (by decide +kernel)
  have b0 := (card_union_le _ _).trans (Nat.add_le_add h₁ h₂)
  have b1 := (card_union_le _ _).trans (Nat.add_le_add b0 (eBound N a))
  have b2 := (card_union_le _ _).trans (Nat.add_le_add b1 (zBound N a))
  have b3 := (card_union_le _ _).trans (Nat.add_le_add b2 (le_refl (feasible N a).card))
  have hgap := (card_le_card (covered24 hs ha)).trans b3
  have h12lim : (if 12 ∈ N then 2 else 0) ≤ 2 := by split <;> decide
  have h24lim : (if 24 ∈ N then 1 else 0) ≤ 1 := by split <;> decide
  have helim : (if E ⊆ N then 1 else 0) ≤ 1 := by split <;> decide
  have hzlim : (if Z ⊆ N then 1 else 0) ≤ 1 := by split <;> decide
  have bound10 : (gaps (valAt N a 3) (valAt N a 4) (valAt N a 8)).card ≤ 10 := by omega
  obtain ⟨hten,h3,h4,h8⟩ := gapCheck _ (val_lt N a 3 (by decide))
    _ (val_lt N a 4 (by decide)) _ (val_lt N a 8 (by decide)) bound10
  have must (d : ℕ) (h : valAt N a d < d) : d ∈ N := by
    by_contra hh
    simp [valAt,hh] at h
  have hstart : Start ⊆ N := by
    have h12 : 12 ∈ N := by by_contra h; rw [if_neg h] at hgap; omega
    have h24 : 24 ∈ N := by by_contra h; rw [if_neg h] at hgap; omega
    exact union_subset
      (insert_subset (must _ h3) (insert_subset (must _ h4) (singleton_subset_iff.mpr (must _ h8))))
      (insert_subset h12 (singleton_subset_iff.mpr h24))
  have he : E ⊆ N := by by_contra h; rw [if_neg h] at hgap; omega
  have hz : Z ⊆ N := by by_contra h; rw [if_neg h] at hgap; omega
  have h5 : 5 ≤ (feasible N a).card := by omega
  have h60' : 60 ∈ N := by by_contra h; have := h60 h; omega
  have htw : Twin ⊆ N ∧ 45 ∈ N := by
    by_contra h
    simp [subRow,h,bound] at hfeas
    omega
  have hF : F ⊆ N := by
    intro d hd
    by_contra h
    have hd0 : d ≠ 0 := fun e => (by decide : 0 ∉ F) (e ▸ hd)
    have hlt := (feasibleBound hn (mem_insert_of_mem hd) h).1
    simp [bound,hd0] at hlt
    omega
  have hm := union_subset (union_subset (union_subset (union_subset hstart he) htw.1)
    (insert_subset h60' hF)) (singleton_subset_iff.mpr htw.2)
  exact union_subset hm hz

end E1189.TwentyFour

namespace E1189
open Finset TwentyFour

theorem irred24 : Irred All24 := by
  refine ⟨?_,?_,fun N hs hc => hs.2 (allForced hs.1 hc)⟩
  · unfold Valid
    decide +kernel
  · exact mono (by decide +kernel :
      ({3,4,5,7,8,9,10,12,14,15,16,18,20,21,24,28,30,35,40,42,45,48,56,60} : Finset ℕ) ⊆ All24) bigwin24

theorem witness24 : 60 ∈ Largest 24 := ⟨All24,irred24,by decide,by decide⟩
theorem upper24 : leastModulus 24 ≤ 60 := (exact_minimum 24 (by decide)).2 witness24
#print axioms upper24

end E1189
