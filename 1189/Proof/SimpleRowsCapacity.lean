import SimpleRowsBase

/-! # The seven stock inequalities before identifying labels in each fiber -/
noncomputable section
namespace E1189.Construct.Data.SimpleRows
open Finset Chain
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
variable {P : Type} [Fintype P] [LinearOrder P]
  {d : Data (Fin 2) P Unit} {u : ℕ} (h : d.SimpleRows u)
  {e : ℕ → ℕ} {ns : List ℕ}

theorem stock_le {x r z : ℕ} (pos : 0 < r) (small : z * r ≤ x) :
    (Digits.available e ns z).card ≤ (stockAt e ns x r).card := by
  apply card_le_card
  intro m hm
  obtain ⟨hp,hl,hd⟩ := Digits.mem_available.mp hm
  exact Digits.mem_available.mpr ⟨hp,hl.trans ((Nat.le_div_iff_mul_le pos).mpr small),hd⟩

include h

theorem small_or_cross (b : d.Block) :
    (d.blockProduct b ≤ u^87 ∧ d.blockSize b ≤ u^87) ∨ ∃ w, b = d.crossBlock w := by
  rcases b with _|i|q|p|⟨p,j⟩|⟨p,q⟩|w
  · left
    have hg : d.g 0 * d.g 1 ≤ u^87 := by
      apply (Nat.mul_le_mul (h.gate 0) (h.gate 1)).trans
      rw [← pow_add]
      exact h.power (by decide)
    exact ⟨(gate_product d).trans_le hg,(gate_size d).trans hg⟩
  · left
    have hh := (h.Hhi i).trans (h.power (show 86 ≤ 87 by decide))
    exact ⟨(sel_product d i).trans_le hh,(Nat.sub_le _ _).trans hh⟩
  · left
    cases q
    have hm := h.med.trans (h.power (show 5 ≤ 87 by decide))
    exact ⟨(med_product d ()).trans_le hm,(Nat.sub_le _ _).trans hm⟩
  · left
    have hp := (h.phi p).trans (h.power (show 82 ≤ 87 by decide))
    refine ⟨(big_product d p).trans_le hp,?_⟩
    change d.singles p ≤ _
    unfold singles
    omega
  · left
    refine ⟨(trig_product d p j).trans_le
      ((Nat.mul_le_mul (h.phi p) (h.trig_width p j)).trans h.mixed_power),?_⟩
    change (univ.filter fun v => d.axis p v = j).card ≤ u^87
    apply (card_le_univ _).trans
    rw [Fintype.card_fin]
    have hp := (h.phi p).trans (h.power (show 82 ≤ 87 by decide))
    have ht := h.fit.large p
    omega
  · left
    cases q
    refine ⟨(mix_product d p ()).trans_le
      ((Nat.mul_le_mul (h.phi p) h.med).trans h.mixed_power),?_⟩
    change d.t p () * d.r () ≤ _
    rw [h.r2,Nat.mul_comm]
    exact (Nat.mul_le_mul_left 2 (h.thi p)).trans
      ((h.twice 50).trans (h.power (by decide)))
  · exact Or.inr ⟨w,rfl⟩

theorem normal_height : u^92 * u^87 ≤ u^200 := by
  rw [← pow_add]
  exact h.power (by decide)

theorem cross_room (w : d.Pair) :
    2 * d.blockSize (d.crossBlock w) ≤ u^46 := by
  change 2 * (d.R w.val.1 * d.R w.val.2) ≤ _
  apply (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (h.Rhi _) (h.Rhi _))).trans
  rw [← pow_add]
  exact (h.twice _).trans (h.power (by decide))

theorem cross_height (w : d.Pair) :
    2 * d.blockSize (d.crossBlock w) * d.blockProduct (d.crossBlock w) ≤ u^200 := by
  rw [cross_product]
  let a := w.val.1
  let b := w.val.2
  change 2 * (d.R a * d.R b) * (d.p a * d.p b) ≤ _
  have hb : d.R b * d.p b ≤ u^100 := by
    apply le_trans _ (h.scale b)
    exact Nat.mul_le_mul_right _ (by omega)
  rw [show 2 * (d.R a * d.R b) * (d.p a * d.p b) =
      (2 * d.R a * d.p a) * (d.R b * d.p b) by ac_rfl]
  apply (Nat.mul_le_mul (h.scale a) hb).trans
  rw [← pow_add]

theorem block_stock (supply : u^87 ≤ (Digits.available e ns (u^92)).card)
    (dense : ∀ z ≤ u^46, z ≤ 2 * (Digits.available e ns z).card)
    (b : d.Block) (pos : 0 < d.blockProduct b) :
    d.blockSize b ≤ (stockAt e ns (u^200) (d.blockProduct b)).card := by
  rcases h.small_or_cross b with ⟨ht,hs⟩ | ⟨w,rfl⟩
  · exact (hs.trans supply).trans
      (stock_le pos ((Nat.mul_le_mul_left _ ht).trans h.normal_height))
  · apply le_trans _ (stock_le pos (h.cross_height w))
    have := dense _ (h.cross_room w)
    omega

#print axioms block_stock
end E1189.Construct.Data.SimpleRows

