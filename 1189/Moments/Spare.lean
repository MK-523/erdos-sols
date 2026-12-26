import Avoidance

/-!
# Detecting minimality by giving each modulus an extra unused symbol

For modulus d the residue options are 0, ..., d−1. All larger symbols
miss every integer. A second unused symbol increases the count exactly
when a proper subset suffices, even after arbitrary reassignment.
-/
namespace E1189.Moments
open Finset
open scoped Classical

private theorem good_iff {S X : Finset ℕ} {s : ℕ} {a : (d : ℕ) → d ∈ S → ℕ} :
    a ∈ good S X s ↔ (∀ d (h : d ∈ S), a d h < d+s) ∧
      ∀ x ∈ X, ∃ d, ∃ h : d ∈ S, a d h = x % d := by
  simp only [good,mem_filter,mem_pi,mem_range]

theorem spare_le (S X : Finset ℕ) : good S X 1 ⊆ good S X 2 := by
  intro a ha
  obtain ⟨hi,hc⟩ := good_iff.mp ha
  exact good_iff.mpr ⟨fun d h => (hi d h).trans (by omega),hc⟩

/-- A cover on U can be extended using symbol d+s on the remaining labels.
Conversely, those symbols never help a cover of the finite test interval. -/
private theorem unused_iff {S U : Finset ℕ} {k : ℕ} (hv : Valid S) (hk : S.card = k)
    (hu : U ⊆ S) (s : ℕ) :
    (∃ a ∈ good S (range (2^k)) (s+1), ∀ d (hd : d ∈ S), d ∉ U → a d hd = d+s) ↔
      Covers U := by
  constructor
  · rintro ⟨a,ha,hu'⟩
    have v : Valid U := fun d h => hv d (hu h)
    have len : U.card ≤ k := (card_le_card hu).trans_eq hk
    refine Packed.covers_short v len le_rfl (fun d => if h : d ∈ S then a d h else 0) ?_
    intro x hx
    obtain ⟨d,hd,e⟩ := (good_iff.mp ha).2 x (mem_range.mpr hx)
    have hdU : d ∈ U := by
      by_contra h
      have pos : 0 < d := Nat.zero_lt_one.trans (hv _ hd)
      have m := Nat.mod_lt x pos
      rw [hu' d hd h] at e
      omega
    refine ⟨d,hdU,x / d,?_⟩
    rw [dif_pos hd,e,Nat.div_add_mod]
  rintro ⟨b,hb⟩
  let a : (d : ℕ) → d ∈ S → ℕ := fun d _ =>
    if d ∈ U then (b d % (d:ℤ)).toNat else d+s
  refine ⟨a,good_iff.mpr ⟨?_,?_⟩,fun d _ h => by simp [a,h]⟩
  · intro d hd
    have pos : (0 : ℤ) < d := by have := hv d hd; omega
    have lt := Int.emod_lt_of_pos (b d) pos
    simp only [a]
    split <;> omega
  intro x _
  obtain ⟨d,hd,e⟩ := hb x
  refine ⟨d,hu hd,?_⟩
  unfold Int.ModEq at e
  simp only [a,if_pos hd,← e,← Int.natCast_emod,Int.toNat_natCast]

theorem good_pos {S : Finset ℕ} {k : ℕ} (hv : Valid S) (hk : S.card = k) :
    0 < (good S (range (2^k)) 1).card ↔ Covers S := by
  rw [card_pos,← unused_iff hv hk (Subset.rfl : S ⊆ S) 0]
  exact ⟨fun ⟨a,h⟩ => ⟨a,h,fun d hd hn => (hn hd).elim⟩,
    fun ⟨a,h,_⟩ => ⟨a,h⟩⟩

theorem spare_lt {S : Finset ℕ} {k : ℕ} (hv : Valid S) (hk : S.card = k) :
    (good S (range (2^k)) 1).card < (good S (range (2^k)) 2).card ↔
      ∃ U ⊂ S, Covers U := by
  constructor
  · intro h
    have sub : good S (range (2^k)) 1 ⊂ good S (range (2^k)) 2 :=
      ssubset_def.mpr ⟨spare_le _ _,fun he => h.not_ge (card_le_card he)⟩
    obtain ⟨a,ha,no⟩ := exists_of_ssubset sub
    have lo : ¬∀ d (hd : d ∈ S), a d hd < d+1 :=
      fun h' => no (good_iff.mpr ⟨h',(good_iff.mp ha).2⟩)
    push Not at lo
    obtain ⟨d,hd,hlo⟩ := lo
    refine ⟨S.erase d,erase_ssubset hd,(unused_iff hv hk (erase_subset d S) 1).mp ⟨a,ha,?_⟩⟩
    intro e he hn
    have eq : e = d := Classical.byContradiction fun ne => hn (mem_erase.mpr ⟨ne,he⟩)
    subst e
    have := (good_iff.mp ha).1 d hd
    omega
  rintro ⟨U,hu,hc⟩
  obtain ⟨a,ha,unused⟩ := (unused_iff hv hk hu.1 1).mpr hc
  obtain ⟨d,hd,hn⟩ := exists_of_ssubset hu
  apply card_lt_card
  apply (ssubset_iff_of_subset (spare_le _ _)).mpr
  refine ⟨a,ha,fun ha' => ?_⟩
  exact ((good_iff.mp ha').1 d hd).ne (unused d hd hn)

#print axioms spare_le
#print axioms good_pos
#print axioms spare_lt
end E1189.Moments
