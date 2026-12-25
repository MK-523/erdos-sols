import PoolSlack
namespace E1189.HighLow
open Finset
set_option maxHeartbeats 50000000
set_option maxRecDepth 64000

def U95 := A60 ∪ {63,70,72,80,84,90}

theorem prune95 {S : Finset ℕ} (hs : Irred S) (small : S.sup id ≤ 95) : S ⊆ U95 := by
  let V := (range 96).filter fun d => 1 < d
  let bad := [64,32,81,27,25,49,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89]
  have hv : S ⊆ V := fun d hd => mem_filter.mpr ⟨mem_range.mpr
    (Nat.lt_succ_of_le ((show d ≤ S.sup id from Finset.le_sup (f:=id) hd).trans small)),
    hs.1 d hd⟩
  exact Subset.trans (prune_safe hs V bad hv) (by unfold V bad; decide +kernel)

/-- The union of the system and the 27-element core requires at least k+3 slots. -/
theorem short_cutoff {k v x : ℕ} (hk : 26 ≤ k) (h : v ∈ Largest k)
    (hx : 60 ≤ x) (hl : x ≤ 95) (hc : (U95.filter (· ≤ x)).card ≤ k + 2) :
    x + 1 ≤ v := by
  by_contra low
  obtain ⟨S,hs,hcS,rfl⟩ := h
  have sub : S ∪ A60 ⊆ U95.filter (· ≤ x) := by
    intro d hd
    rcases mem_union.mp hd with h | h
    · have hd : d ≤ S.sup id := Finset.le_sup (f:=id) h
      exact mem_filter.mpr ⟨prune95 hs (by omega) h,by omega⟩
    · have small : ∀ d ∈ A60, d ≤ 60 := by decide +kernel
      exact mem_filter.mpr ⟨mem_union_left _ h,(small d h).trans hx⟩
  have h := card_le_card sub
  have c := card_union_add_card_inter S A60
  have a : A60.card = 27 := by decide +kernel
  have b := core_restriction hs (by omega)
  omega
theorem lower27 {k v : ℕ} (hk : 27 ≤ k) (h : v ∈ Largest k) : 72 ≤ v :=
  short_cutoff (x:=71) (by omega) h (by decide) (by decide)
    ((show (U95.filter (· ≤ 71)).card ≤ 29 by decide +kernel).trans (by omega))

theorem lower28_basic {k v : ℕ} (hk : 28 ≤ k) (h : v ∈ Largest k) : 80 ≤ v :=
  short_cutoff (x:=79) (by omega) h (by decide) (by decide)
    ((show (U95.filter (· ≤ 79)).card ≤ 30 by decide +kernel).trans (by omega))

theorem lower29 {k v : ℕ} (hk : 29 ≤ k) (h : v ∈ Largest k) : 84 ≤ v :=
  short_cutoff (x:=83) (by omega) h (by decide) (by decide)
    ((show (U95.filter (· ≤ 83)).card ≤ 31 by decide +kernel).trans (by omega))

theorem lower30_basic {k v : ℕ} (hk : 30 ≤ k) (h : v ∈ Largest k) : 90 ≤ v :=
  short_cutoff (x:=89) (by omega) h (by decide) (by decide)
    ((show (U95.filter (· ≤ 89)).card ≤ 32 by decide +kernel).trans (by omega))

theorem lower31_basic {k v : ℕ} (hk : 31 ≤ k) (h : v ∈ Largest k) : 96 ≤ v :=
  short_cutoff (x:=95) (by omega) h (by decide) (by decide)
    ((show (U95.filter (· ≤ 95)).card ≤ 33 by decide +kernel).trans (by omega))

#print axioms lower27
#print axioms lower28_basic
#print axioms lower29
#print axioms lower30_basic
#print axioms lower31_basic
end E1189.HighLow
