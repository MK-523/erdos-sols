import LowerNextLift
import LowerNextHall

/-!
# Simultaneous obstruction for prime powers in irreducible covers

For any nonempty family of occurring digits (p,a), the number of moduli
divisible by at least one p^(a+1) is strictly larger than the sum of p−1.
The proof works with all moduli in ℕ and coverage over ℤ.
-/
noncomputable section
namespace E1189.Expanded
open Finset
open scoped Classical
set_option maxHeartbeats 1500000


variable {S : Finset ℕ}

def neighbours (S : Finset ℕ) (s : Slot) := inside S (radius s.1)

theorem expansion (irr : Irred S) (V : Finset Slot) (ne : V.Nonempty)
    (h : ∀ s ∈ V, standard s ∧ (neighbours S s).Nonempty) :
    V.card < (V.biUnion (neighbours S)).card := by
  by_contra! deficit
  obtain ⟨U,uv,une,f,inj,matchF⟩ := orient (neighbours S) V ne deficit
  let T := U.biUnion (neighbours S)
  have tn : T.Nonempty := by
    obtain ⟨s,hs⟩ := une
    obtain ⟨d,hd⟩ := (h s (uv hs)).2
    exact ⟨d,mem_biUnion.mpr ⟨s,hs,hd⟩⟩
  have proper : S \ T ⊂ S := by
    obtain ⟨d,hd⟩ := tn
    obtain ⟨s,_,sd⟩ := mem_biUnion.mp hd
    exact ssubset_def.mpr ⟨sdiff_subset,fun rev =>
      (mem_sdiff.mp (rev (mem_filter.mp sd).1)).2 hd⟩
  obtain ⟨a,ha⟩ := irr.2.1
  have hit : Covers (S \ T) := by
    refine ⟨a,fun x => ?_⟩
    let L := period (elems (S \ T))
    have ndiv (s : Slot) (hs : s ∈ U) : ¬radius s.1 ∣ L := by
      apply power_period (h s (uv hs)).1.1
      intro d hd dv
      obtain ⟨ds,dt⟩ := mem_sdiff.mp (mem_elems.mp hd)
      exact dt (mem_biUnion.mpr ⟨s,hs,mem_filter.mpr ⟨ds,dv⟩⟩)
    let _ : Nonempty ↥T := ⟨tn.choose,tn.choose_spec⟩
    let b : Slot → ℤ := fun s => a (Function.invFun f s).val
    obtain ⟨z,xz,avoids⟩ := avoid U (fun s hs => (h s (uv hs)).1) ndiv x b
    obtain ⟨d,ds,hz⟩ := ha z
    have dt : d ∉ T := by
      intro hd
      let y : ↥T := ⟨d,hd⟩
      obtain ⟨hu,du⟩ := matchF y
      have dvd : radius (f y).1 ∣ d := (mem_filter.mp du).2
      have miss := avoids (f y) hu
      unfold b at miss
      rw [Function.leftInverse_invFun inj y] at miss
      exact miss (hz.of_dvd (Int.natCast_dvd_natCast.mpr dvd))
    have good : d ∈ S \ T := mem_sdiff.mpr ⟨ds,dt⟩
    have dvd : d ∣ L := dvd_period (mem_elems.mpr good)
    exact ⟨d,good,(xz.of_dvd (Int.natCast_dvd_natCast.mpr dvd)).trans hz⟩
  exact irr.2.2 _ proper hit

#print axioms expansion

def slots (t : Digit) : Finset Slot := {t} ×ˢ range (t.1-1)

theorem slots_size (A : Finset Digit) :
    (A.biUnion slots).card = ∑ t ∈ A, (t.1-1) := by
  have dis : (↑A : Set Digit).PairwiseDisjoint slots := by
    intro i _ j _ ne
    rw [Function.onFun,disjoint_left]
    intro s hi hj
    have a := mem_singleton.mp (mem_product.mp hi).1
    have b := mem_singleton.mp (mem_product.mp hj).1
    exact ne (a.symm.trans b)
  rw [card_biUnion dis]
  simp [slots]

theorem touches (irr : Irred S) (A : Finset Digit) (ne : A.Nonempty)
    (h : ∀ t ∈ A, t.1.Prime ∧ ∃ d ∈ S, radius t ∣ d) :
    (∑ t ∈ A, (t.1-1)) + 1 ≤ (S.filter (fun d => ∃ t ∈ A, radius t ∣ d)).card := by
  have pos : (A.biUnion slots).Nonempty := by
    obtain ⟨t,ht⟩ := ne
    have hp := (h t ht).1.two_le
    exact ⟨(t,0),mem_biUnion.mpr ⟨t,ht,mem_product.mpr
      ⟨mem_singleton_self _,mem_range.mpr (show 0 < t.1-1 by omega)⟩⟩⟩
  have ext (s : Slot) (hs : s ∈ A.biUnion slots) : s.1 ∈ A ∧ s.2 < s.1.1-1 := by
    obtain ⟨t,ht,st⟩ := mem_biUnion.mp hs
    have eq := mem_singleton.mp (mem_product.mp st).1
    rw [eq]
    exact ⟨ht,mem_range.mp (mem_product.mp st).2⟩
  have ex := expansion irr _ pos (fun s hs => by
    obtain ⟨mem,lt⟩ := ext s hs
    obtain ⟨pr,d,hd,dv⟩ := h _ mem
    exact ⟨⟨pr,lt⟩,⟨d,mem_filter.mpr ⟨hd,dv⟩⟩⟩)
  rw [slots_size] at ex
  apply Nat.le_trans ex
  apply card_le_card
  intro d hd
  obtain ⟨s,hs,hds⟩ := mem_biUnion.mp hd
  obtain ⟨mem,dv⟩ := mem_filter.mp hds
  exact mem_filter.mpr ⟨mem,s.1,(ext s hs).1,dv⟩

#print axioms touches
end E1189.Expanded
