import SimpleRowsCapacity
import Fiber

/-! # From typed row sizes to the integer allocation certificate -/
noncomputable section
namespace E1189.Construct.Data.SimpleRows
open Finset Chain
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
variable {P : Type} [Fintype P] [LinearOrder P]
  {d : Data (Fin 2) P Unit} {u : ℕ} (h : d.SimpleRows u)
  {e : ℕ → ℕ} {ns : List ℕ}

include h

theorem stock (supply : u^87 ≤ (Digits.available e ns (u^92)).card)
    (dense : ∀ z ≤ u^46, z ≤ 2 * (Digits.available e ns z).card) :
    ∀ r ∈ rows d.outsideProduct, (labels d.outsideProduct r).card ≤
      (stockAt e ns (u^200) r).card := by
  intro r hr
  obtain ⟨l,_,rfl⟩ := mem_image.mp hr
  rw [d.outside_of,d.fiber_count h.large h.cop]
  apply h.block_stock supply dense
  rw [← d.outside_of]
  exact Nat.zero_lt_of_lt (outer_large d.width d.supp l (d.support_used l) h.large)

theorem pin : d.H 0 ∈ rows d.outsideProduct ∧
    u^46 ≤ (labels d.outsideProduct (d.H 0)).card ∧ d.H 0 ≤ u^86 := by
  have bound : u^46 ≤ (labels d.outsideProduct (d.H 0)).card := by
    rw [← sel_product d 0,d.fiber_count h.large h.cop]
    exact h.H_room 0
  refine ⟨?_,bound,h.Hhi 0⟩
  have pos : 0 < u^46 := Nat.pow_pos (by have := h.hu; omega)
  obtain ⟨l,hl⟩ := card_pos.mp (pos.trans_le bound)
  exact mem_image.mpr ⟨l,mem_univ _,(mem_filter.mp hl).2⟩

theorem feed (base : Foundation ns e (2*u^46) (u^200)) (len : ns.length ≤ u^46)
    (apart : ∀ n ∈ ns, ∀ j, n.Coprime (d.width j))
    (supply : u^87 ≤ (Digits.available e ns (u^92)).card)
    (dense : ∀ z ≤ u^46, z ≤ 2 * (Digits.available e ns z).card) :
    d.Feed ns e (u^200) (d.H 0) (fun _ => 0) where
  large := h.large
  cop := h.cop
  apart := apart
  present := h.pin.1
  fit n hn := by
    have pos : 0 < d.H 0 := (Nat.pow_pos (by have := h.hu; omega : 0 < u)).trans_le (h.Hlo 0)
    apply (Nat.le_div_iff_mul_le pos).mpr
    have le1 := (base.bound n hn).trans ((h.twice 46).trans (h.power (show 46+1 ≤ 92 by decide)))
    have le2 := (h.Hhi 0).trans (h.power (show 86 ≤ 87 by decide))
    exact (Nat.mul_le_mul le1 le2).trans h.normal_height
  slots r _ := by
    by_cases he : r = d.H 0
    · subst r
      simpa using (len.trans h.pin.2.1)
    · simp [he]
  capacity := h.stock supply dense

theorem material (base : Foundation ns e (2*u^46) (u^200)) (len : ns.length ≤ u^46)
    (apart : ∀ n ∈ ns, ∀ j, n.Coprime (d.width j))
    (supply : u^87 ≤ (Digits.available e ns (u^92)).card)
    (dense : ∀ z ≤ u^46, z ≤ 2 * (Digits.available e ns z).card) :
    d.Material ns e (u^200) (Digits.mandatory e ns (fun _ => 0) (d.H 0)) :=
  (h.feed base len apart supply dense).material base

#print axioms stock
#print axioms pin
#print axioms material
end E1189.Construct.Data.SimpleRows

