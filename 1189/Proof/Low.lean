import Upper

/-! Classification of the possible sizes below 36 by a five-way compression.
A set of size at least seven with maximum at most 35 must have size nine or ten. -/
namespace E1189
open Finset
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

def base24 : Finset ℕ := {2,3,4,6,8,12,24}
def fives : Finset ℕ := {5,10,15,20,30}
def gaps : List ℕ := (List.range 24).filter fun y => y%12 != 0

theorem pool35 : pool 35 ⊆ base24 ∪ fives := by decide +kernel
theorem pool29 : (pool 29).card = 7 := by decide +kernel

theorem triple_gap : ∀ T ∈ base24.powersetCard 3, fastFill (elems T) gaps = false := by
  decide +kernel

theorem six_gap : ∀ T ∈ base24.powersetCard 6,
    coverTest T = true ∨ fastFill (elems T) gaps = false := by
  decide +kernel

theorem base_valid : Valid base24 := by
  unfold Valid
  decide +kernel

theorem fills_gaps {T : Finset ℕ} (hT : T ⊆ base24)
    (h : ∃ a : ℕ → ℤ, ∀ x : ℤ, ¬ x ≡ 0 [ZMOD 12] → ∃ d ∈ T, x ≡ a d [ZMOD (d : ℤ)]) :
    fastFill (elems T) gaps = true := by
  rw [fast_eq]
  have v : ∀ d ∈ elems T, 1 < d := fun d hd => base_valid _ (hT (mem_elems.mp hd))
  apply (fill_spec _ _ (elems_nodup _) v).mpr
  obtain ⟨a,ha⟩ := h
  refine ⟨a,fun x hx => ?_⟩
  have nh : ¬(x : ℤ) ≡ 0 [ZMOD 12] := by
    have hn := (List.mem_filter.mp hx).2
    simp only [bne_iff_ne] at hn
    unfold Int.ModEq
    omega
  obtain ⟨d,hd,hit⟩ := ha x nh
  exact ⟨d,mem_elems.mpr hd,hit⟩

theorem below36 {S : Finset ℕ} (hi : Irred S) (hl : S.sup id ≤ 35) (hc : 7 ≤ S.card) :
    S.card = 9 ∨ S.card = 10 := by
  have subs : S ⊆ base24 ∪ fives := Subset.trans ((pool_spec hi).mpr hl) pool35
  have hp : S ∩ base24 ⊂ S := by
    refine ssubset_def.mpr ⟨inter_subset_left,?_⟩
    intro h
    have hb : S ⊆ base24 := Subset.trans h inter_subset_right
    have he : S = base24 := eq_of_subset_of_card_le hb (by rw [show base24.card = 7 by decide]; assumption)
    rw [he] at hi
    exact hi.2.2 {2,3,4,6,12} (by decide +kernel) seed.2.1
  have hn := hi.2.2 _ hp
  have div : ∀ d ∈ base24, d ∣ 72 := by decide +kernel
  obtain ⟨hd,ha⟩ := compressFive div subs hi.2.1 hn
  have count : S.card = (S ∩ base24).card + 5 := by
    have he : S = S ∩ base24 ∪ fives := by
      have hh := inter_eq_left.mpr subs
      rw [inter_union_distrib_left,inter_eq_right.mpr (show fives ⊆ S from hd)] at hh
      exact hh.symm
    have dj : Disjoint (S ∩ base24) fives :=
      disjoint_of_subset_left inter_subset_right (by decide +kernel : Disjoint base24 fives)
    exact (congrArg card he).trans ((card_union_of_disjoint dj).trans
      (by rw [show fives.card = 5 by decide]))
  have l4 : 4 ≤ (S ∩ base24).card := by
    by_contra hsmall
    obtain ⟨T,hta,htb,htc⟩ := exists_subsuperset_card_eq
      (inter_subset_right (s₁:=S) (s₂:=base24)) (show (S ∩ base24).card ≤ 3 by omega)
      (by decide)
    have hh := triple_gap T (mem_powersetCard.mpr ⟨htb,htc⟩)
    obtain ⟨a,ha⟩ := ha
    have hfull : fastFill (elems T) gaps = true := by
      apply fills_gaps htb
      refine ⟨a,fun x hx => ?_⟩
      obtain ⟨d,hd,ht⟩ := ha x hx
      exact ⟨d,hta hd,ht⟩
    simp [hh] at hfull
  have l5 : (S ∩ base24).card ≤ 5 := by
    by_contra hbig
    obtain ⟨T,_,hsub,htc⟩ := exists_subsuperset_card_eq (empty_subset _) (by decide : (∅ : Finset ℕ).card ≤ 6)
      (show 6 ≤ (S ∩ base24).card by omega)
    have htb : T ⊆ base24 := Subset.trans hsub inter_subset_right
    have hv : Valid T := fun d hd => base_valid d (htb hd)
    have he := six_gap T (mem_powersetCard.mpr ⟨htb,htc⟩)
    rcases he with he|he
    · exact hn (mono hsub ((coverTest_spec hv).mp he))
    · have hne : S ∩ base24 ≠ base24 := by
        intro heq
        rw [heq] at hn
        exact hn (mono (by decide +kernel : ({2,3,4,6,12} : Finset ℕ) ⊆ base24) seed.2.1)
      have h6 := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_right,hne⟩)
      rw [show base24.card = 7 by decide] at h6
      have hts := eq_of_subset_of_card_le hsub (by omega)
      rw [hts,fills_gaps inter_subset_right ha] at he
      contradiction
  omega

theorem lower36 {k v : ℕ} (hk : 7 ≤ k) (he : k ≠ 9) (hf : k ≠ 10) (h : v ∈ Largest k) :
    36 ≤ v := by
  obtain ⟨S,hs,hc,rfl⟩ := h
  by_contra hm
  have := below36 hs (by omega) (by omega)
  omega

theorem lower30 {k v : ℕ} (hk : 8 ≤ k) (h : v ∈ Largest k) : 30 ≤ v := by
  apply cutoff_lb (x:=29) _ _ h
  rw [pool29]
  omega

end E1189

