import WideScale
import WideSharper
import WideTune
import ForceScale

/-! Each of the 17 groups consists of 23 successive prime intervals. -/
noncomputable section
namespace E1189.Wide
open Finset Construct Construct.Data Chain
open scoped Classical
set_option exponentiation.threshold 5000
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
variable {u r w k s : ℕ}

def indices := Ico 802 1193
def pool (u : ℕ) := (range (u^1193+1)).filter fun p => p.Prime ∧ u^802 < p
abbrev Big (u : ℕ) := ↥(pool u)
def groupIx (r : ℕ) : Fin 17 := ⟨((r-802)/23)%17,Nat.mod_lt _ (by decide)⟩
def side (p : Big u) := groupIx (Nat.log u (p.val-1))

theorem group_index (hr : r ∈ indices) :
    (groupIx r).val = (r-802)/23 := by
  obtain ⟨l,r⟩ := mem_Ico.mp hr
  exact Nat.mod_eq_of_lt (by omega)

theorem level {p : ℕ} (hp : p ∈ band u r) : Nat.log u (p-1) = r := by
  obtain ⟨pr,lo,hi⟩ := mem_band.mp hp
  have := pr.pos
  exact Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)

theorem prime_range (_h : Huge u) (p : Big u) :
    Nat.Prime p.val ∧ u^802 < p.val ∧ p.val ≤ u^1193 := by
  obtain ⟨lim,pr,lo⟩ := mem_filter.mp p.property
  exact ⟨pr,lo,Nat.le_of_lt_succ (mem_range.mp lim)⟩

theorem contains (h : Huge u) {p : ℕ} (hr : r ∈ indices) (hp : p ∈ band u r) :
    p ∈ pool u := by
  obtain ⟨pr,lo,hi⟩ := mem_band.mp hp
  obtain ⟨hl,hu⟩ := mem_Ico.mp hr
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hi.trans
    (Nat.pow_le_pow_right h.pos hu))),pr,(Nat.pow_le_pow_right h.pos hl).trans_lt lo⟩

theorem size (h : Huge u) : Fintype.card (Big u) ≤ u^1193 := by
  rw [Fintype.card_coe]
  have su : pool u ⊆ Icc 1 (u^1193) := by
    intro p hp
    obtain ⟨pr,_,hi⟩ := prime_range h ⟨p,hp⟩
    exact mem_Icc.mpr ⟨pr.pos,hi⟩
  simpa using card_le_card su

theorem weight (h : Huge u) : u^801 + 2 ≤ Fintype.card (Big u) := by
  rw [Fintype.card_coe]
  have more := card_le_card (show band u 802 ⊆ pool u from
    fun p hp => contains h (r:=802) (mem_Ico.mpr ⟨le_rfl,by decide⟩) hp)
  have m := band_card h (by decide : 1 ≤ 802) (by decide)
  have l := Bigger h (show 801 < 802 by decide)
  have v : 0 < u^801 := Nat.pow_pos h.pos
  omega

theorem onto (h : Huge u) : Function.Surjective (@side u) := by
  intro i
  let r := 802 + 23*i.val
  have hr : r ∈ indices := mem_Ico.mpr (by unfold r; omega)
  have g : groupIx r = i := by
    apply Fin.ext
    rw [group_index hr]
    unfold r
    omega
  have hm := band_card h (r:=r) (by unfold r;omega) (by unfold r;omega)
  have pp : 0 < u^r := Nat.pow_pos h.pos
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (band u r).card by omega)
  refine ⟨⟨p,contains h hr hp⟩,?_⟩
  change groupIx (Nat.log u (p-1)) = i
  rw [level hp,g]

def initial (a b : Big u) (p : Big u) (_ : Unit) : ℕ :=
  if p = a ∨ p = b then 0 else 1

theorem incs (h : Huge u) (a b : Big u) :
    ∃ T : Finset (Big u), (∀ p ∈ T, initial a b p () = 1) ∧ u^801 ≤ T.card := by
  refine ⟨(univ.erase a).erase b,?_,?_⟩
  · intro p hp
    simp only [mem_erase] at hp
    exact if_neg (not_or_intro hp.2.1 hp.1)
  · have c := weight h
    have erase (s : Finset (Big u)) (x : Big u) : s.card ≤ (s.erase x).card + 1 := by
      by_cases hx : x ∈ s
      · rw [card_erase_of_mem hx]
        omega
      · rw [erase_eq_of_notMem hx]
        omega
    have ha := erase univ a
    have hb := erase (univ.erase a) b
    rw [card_univ] at ha
    omega


#print axioms onto
end E1189.Wide
