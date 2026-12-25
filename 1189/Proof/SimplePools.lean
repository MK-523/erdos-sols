import SimpleScale
import SimpleTune
import ForceScale
noncomputable section
namespace E1189.Simple
open Finset Construct Construct.Data Chain
open scoped Classical
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {u r w k : ℕ}


def pool (u : ℕ) := band u 79 ∪ band u 81
abbrev Big (u : ℕ) := ↥(pool u)
def side (p : Big u) : Fin 2 := if p.val ≤ u^80 then 0 else 1

theorem prime_range (h : Huge u) (p : Big u) :
    Nat.Prime p.val ∧ u^79 < p.val ∧ p.val ≤ u^82 := by
  rcases mem_union.mp p.property with hl|hr
  · obtain ⟨pr,lo,hi⟩ := mem_band.mp hl
    exact ⟨pr,lo,hi.trans (Nat.pow_le_pow_right h.pos (by decide))⟩
  · obtain ⟨pr,lo,hi⟩ := mem_band.mp hr
    exact ⟨pr,(Nat.pow_le_pow_right h.pos (by decide)).trans_lt lo,hi⟩

theorem size (h : Huge u) : Fintype.card (Big u) ≤ u^82 := by
  rw [Fintype.card_coe]
  have su : pool u ⊆ Icc 1 (u^82) := by
    intro p hp
    obtain ⟨pr,_,hi⟩ := prime_range h ⟨p,hp⟩
    exact mem_Icc.mpr ⟨pr.pos,hi⟩
  simpa using card_le_card su

theorem weight (h : Huge u) : u^70 + 2 ≤ Fintype.card (Big u) := by
  rw [Fintype.card_coe]
  have more := card_le_card (show band u 79 ⊆ pool u from subset_union_left)
  have m := band_card h (by decide : 1 ≤ 79) (by decide)
  have l := Bigger h (show 70 < 79 by decide)
  have v : 0 < u^70 := Nat.pow_pos h.pos
  omega

def left (p : band u 79) : Big u := ⟨p.val,mem_union_left _ p.property⟩
def right (p : band u 81) : Big u := ⟨p.val,mem_union_right _ p.property⟩

theorem left0 (p : band u 79) : side (left p) = 0 :=
  if_pos (mem_band.mp p.property).2.2

theorem right1 (h : Huge u) (p : band u 81) : side (right p) = 1 :=
  if_neg (not_le.mpr ((Nat.pow_le_pow_right h.pos (show 80 ≤ 81 by decide)).trans_lt
    (mem_band.mp p.property).2.1))

theorem onto (h : Huge u) : Function.Surjective (@side u) := by
  have non {r : ℕ} (x : 1 ≤ r) (y : r ≤ 81) : (band u r).Nonempty := by
    apply card_pos.mp
    have := band_card h x y
    have : 0 < u^r := Nat.pow_pos h.pos
    omega
  obtain ⟨p,hp⟩ := non (by decide : 1 ≤ 79) (by decide)
  obtain ⟨q,hq⟩ := non (by decide : 1 ≤ 81) (by decide)
  intro i
  have hai : i = 0 ∨ i = 1 := by omega
  rcases hai with rfl|rfl
  · exact ⟨_,left0 (u:=u) ⟨p,hp⟩⟩
  · exact ⟨_,right1 h ⟨q,hq⟩⟩

def initial (a b : Big u) (p : Big u) (_ : Unit) : ℕ :=
  if p = a ∨ p = b then 0 else 1

theorem incs (h : Huge u) (a b : Big u) :
    ∃ T : Finset (Big u), (∀ p ∈ T, initial a b p () = 1) ∧ u^70 ≤ T.card := by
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

theorem high (h : Huge u) (d : Data (Fin 2) (Big u) Unit)
    (sg : d.group = side) (eq : ∀ p, d.R p = cap u p.val) :
    u^200 ≤ 360000 * d.crossCount := by
  let f : (↥(band u 79) × ↥(band u 81)) → d.Pair := fun x =>
    ⟨(left x.1,right x.2),by
      change x.1.val < x.2.val ∧ d.group (left x.1) ≠ d.group (right x.2)
      rw [sg,left0,right1 h]
      exact ⟨((mem_band.mp x.1.property).2.2.trans
        (Nat.pow_le_pow_right h.pos (show 80 ≤ 81 by decide))).trans_lt
          (mem_band.mp x.2.property).2.1,by decide⟩⟩
  have inj : Function.Injective f := by
    intro x y eq'
    exact Prod.ext (Subtype.ext (congrArg (fun z : d.Pair => z.val.1.val) eq'))
      (Subtype.ext (congrArg (fun z : d.Pair => z.val.2.val) eq'))
  let g : d.Pair → ℕ := fun z => d.R z.val.1 * d.R z.val.2
  have ub : (∑ x, g (f x)) ≤ d.crossCount := by
    rw [← sum_image inj.injOn]
    exact sum_le_sum_of_subset (subset_univ _)
  have w (r : ℕ) (lo : 79 ≤ r) (hi : r ≤ 81) :
      u^100 ≤ 600 * ∑ p : band u r, cap u p.val := by
    have hh := band_cap h lo hi
    rw [sum_subtype (band u r) (p:=fun x => x ∈ band u r) (fun x => Iff.rfl)] at hh
    exact hh
  have wm := Nat.mul_le_mul (w 79 (by decide) (by decide)) (w 81 (by decide) (by decide))
  rw [← pow_add,Nat.mul_mul_mul_comm] at wm
  apply wm.trans
  apply Nat.mul_le_mul_left 360000
  apply le_trans _ ub
  rw [Fintype.sum_prod_type,sum_mul]
  apply sum_le_sum
  intro p _
  rw [mul_sum]
  apply sum_le_sum
  intro q _
  unfold g
  rw [eq,eq]
  exact le_rfl

#print axioms high
end E1189.Simple
