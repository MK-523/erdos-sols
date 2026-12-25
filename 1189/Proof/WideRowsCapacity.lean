import WideRowsBase
import Fiber

/-! # The seven stock inequalities before identifying labels in each fiber -/
noncomputable section
namespace E1189.Construct.Data.WideRows
open Finset Chain
open scoped Classical
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 3500
set_option maxHeartbeats 2000000
variable {P : Type} [Fintype P] [LinearOrder P]
  {d : Data (Fin 17) P Unit} {u : ℕ} (h : d.WideRows u)
  {e : ℕ → ℕ} {ns : List ℕ}

theorem stock_le {x r z : ℕ} (pos : 0 < r) (small : z * r ≤ x) :
    (Digits.available e ns z).card ≤ (stockAt e ns x r).card := by
  apply card_le_card
  intro m hm
  obtain ⟨hp,hl,hd⟩ := Digits.mem_available.mp hm
  exact Digits.mem_available.mpr ⟨hp,hl.trans ((Nat.le_div_iff_mul_le pos).mpr small),hd⟩

include h

theorem small_or_cross (b : d.Block) :
    (d.blockProduct b ≤ u^1195 ∧ d.blockSize b ≤ u^1195) ∨
    (d.blockProduct b ≤ u^1253 ∧ d.blockSize b ≤ u^801) ∨ ∃ w, b = d.crossBlock w := by
  rcases b with _|i|q|p|⟨p,j⟩|⟨p,q⟩|w
  · left
    have hg : (∏ i, d.g i) ≤ u^1195 := by
      apply (prod_le_prod' (s:=univ) (fun i _ => h.gate i)).trans
      rw [prod_const,card_univ,Fintype.card_fin,← pow_mul]
      exact h.power (by decide)
    exact ⟨(gate_product d).trans_le hg,(gate_size d).trans hg⟩
  · left
    have hh := (h.Hhi i).trans (h.power (show 1195 ≤ 1195 by decide))
    exact ⟨(sel_product d i).trans_le hh,(Nat.sub_le _ _).trans hh⟩
  · left
    cases q
    have hm := h.med.trans (h.power (show 60 ≤ 1195 by decide))
    exact ⟨(med_product d ()).trans_le hm,(Nat.sub_le _ _).trans hm⟩
  · left
    have hp := (h.phi p).trans (h.power (show 1193 ≤ 1195 by decide))
    refine ⟨(big_product d p).trans_le hp,?_⟩
    change d.singles p ≤ _
    unfold singles
    omega
  · right; left
    refine ⟨(trig_product d p j).trans_le
      ((Nat.mul_le_mul (h.phi p) (h.trig_width p j)).trans h.mixed_power),?_⟩
    change (univ.filter fun v => d.axis p v = j).card ≤ u^801
    apply (card_le_univ _).trans
    rw [Fintype.card_fin]
    exact h.hlim p
  · right; left
    cases q
    refine ⟨(mix_product d p ()).trans_le
      ((Nat.mul_le_mul (h.phi p) h.med).trans h.mixed_power),?_⟩
    change d.t p () * d.r () ≤ _
    rw [h.r2,Nat.mul_comm]
    exact (Nat.mul_le_mul_left 2 (h.thi p)).trans
      ((h.twice 796).trans (h.power (by decide)))
  · exact Or.inr (Or.inr ⟨w,rfl⟩)

theorem pin : d.H 0 ∈ rows d.outsideProduct ∧
    u^800 ≤ (labels d.outsideProduct (d.H 0)).card ∧ d.H 0 ≤ u^1195 := by
  have bound : u^800 ≤ (labels d.outsideProduct (d.H 0)).card := by
    rw [← sel_product d 0,d.fiber_count h.large h.cop]
    exact h.H_room 0
  refine ⟨?_,bound,h.Hhi 0⟩
  have pos : 0 < u^800 := Nat.pow_pos (by have := h.hu; omega)
  obtain ⟨l,hl⟩ := card_pos.mp (pos.trans_le bound)
  exact mem_image.mpr ⟨l,mem_univ _,(mem_filter.mp hl).2⟩


end E1189.Construct.Data.WideRows
