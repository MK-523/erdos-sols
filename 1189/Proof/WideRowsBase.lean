import FiberBase
import Feed

/-! # Explicit stocks for seventeen groups and one medium prime -/
noncomputable section
namespace E1189.Construct.Data
open Finset Chain
open scoped Classical
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 3500
set_option maxHeartbeats 2000000
variable {P : Type} [Fintype P] [LinearOrder P]

structure WideRows (d : Data (Fin 17) P Unit) (u : ℕ) : Prop where
  hu : 10^12 ≤ u
  large : ∀ j, 1 < d.width j
  cop : ∀ i j, i ≠ j → (d.width i).Coprime (d.width j)
  fit : d.Fits
  gate : ∀ i, d.g i ≤ u^60
  selector : ∀ i j, d.s i j ≤ u^60
  med : d.q () ≤ u^60
  Hlo : ∀ i, u^1194 ≤ d.H i
  Hhi : ∀ i, d.H i ≤ u^1195
  phi : ∀ p, d.p p ≤ u^1193
  Rhi : ∀ p, d.R p ≤ u^398
  r2 : d.r () = 2
  thi : ∀ p, d.t p () ≤ u^796
  hlim : ∀ p, d.h p ≤ u^801
  num : Fintype.card P ≤ u^1193
  scale : ∀ p, 2 * d.R p * d.p p ≤ u^1200

namespace WideRows
variable {d : Data (Fin 17) P Unit} {u : ℕ} (h : d.WideRows u)

theorem gate_product (d : Data (Fin 17) P Unit) :
    d.blockProduct d.gateBlock = ∏ i, d.g i := by
  have inj : Function.Injective d.gateIx := fun _ _ eq => Sum.inl.inj eq
  unfold blockProduct Moduli gateBlock
  rw [blockSupp,prod_image inj.injOn]
  rfl

theorem gate_size (d : Data (Fin 17) P Unit) :
    d.F ≤ ∏ i, d.g i := by
  rw [← d.gates_card]
  have hm : Fintype.card d.GRow ≤ Fintype.card d.Gate :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  apply hm.trans
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  exact le_rfl

theorem sel_product (d : Data (Fin 17) P Unit) (i : Fin 17) :
    d.blockProduct (d.selBlock i) = d.H i := by
  have inj : Function.Injective (d.selIx i) := by
    intro a b
    simp [selIx]
  unfold blockProduct Moduli selBlock
  rw [blockSupp,prod_image inj.injOn]
  rfl

theorem med_product (d : Data (Fin 17) P Unit) (b : Unit) :
    d.blockProduct (d.medBlock b) = d.q b := by
  unfold blockProduct Moduli medBlock
  rw [blockSupp,prod_singleton]
  rfl

theorem big_product (d : Data (Fin 17) P Unit) (p : P) :
    d.blockProduct (d.bigBlock p) = d.p p := by
  unfold blockProduct Moduli bigBlock
  rw [blockSupp,prod_singleton]
  rfl

theorem trig_product (d : Data (Fin 17) P Unit) (p : P) (j : Option (Fin 20)) :
    d.blockProduct (d.trigBlock p j) = d.p p * d.width (d.trigIx p j) := by
  have ne : d.bigIx p ≠ d.trigIx p j := (Fits.trig_ne (d:=d) p j).symm
  unfold blockProduct Moduli trigBlock
  rw [blockSupp,prod_insert (by simpa using ne),prod_singleton]
  rfl

theorem mix_product (d : Data (Fin 17) P Unit) (p : P) (b : Unit) :
    d.blockProduct (d.mixBlock p b) = d.p p * d.q b := by
  unfold blockProduct Moduli mixBlock
  rw [blockSupp,prod_insert (by simp [medIx,bigIx]),prod_singleton]
  rfl

theorem cross_product (d : Data (Fin 17) P Unit) (w : d.Pair) :
    d.blockProduct (d.crossBlock w) = d.p w.val.1 * d.p w.val.2 := by
  unfold blockProduct Moduli crossBlock
  rw [blockSupp,prod_insert (by simp [bigIx,w.property.1.ne]),prod_singleton]
  rfl

include h

theorem power {i j : ℕ} (hij : i ≤ j) : u^i ≤ u^j :=
  Nat.pow_le_pow_right (by have := h.hu; omega) hij

theorem twice (i : ℕ) : 2 * u^i ≤ u^(i+1) := by
  rw [pow_succ,Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (by have := h.hu; omega)

theorem mixed_power : u^1193 * u^60 ≤ u^1253 := by
  rw [← pow_add]

theorem trig_width (p : P) (j : Option (Fin 20)) : d.width (d.trigIx p j) ≤ u^60 := by
  cases j with
  | none => exact h.gate _
  | some j => exact h.selector _ _

theorem J_le (i : Fin 17) : d.J i ≤ u^1193 := by
  refine le_trans ?_ h.num
  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

theorem H_room (i : Fin 17) : u^800 ≤ d.H i - d.J i := by
  have hl := h.Hlo i
  have hj := h.J_le i
  have hk := h.power (show 800 ≤ 1193 by decide)
  have hs := (h.twice 1193).trans (h.power (show 1193+1 ≤ 1194 by decide))
  omega

end WideRows
end E1189.Construct.Data
