import JointFactor
import JointProduct
noncomputable section
namespace E1189.Dense.Concrete
open Finset SharpTail Joint Chain Construct.Data Construct.Data.WideBase
open scoped Classical
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {t x b : ℕ} {s : Scale t} {m : Partition s b x}
variable {E P₀ : Finset ℕ} {n : Row m → ℕ}
namespace Data
variable (a : Data m E P₀ n)

theorem cross (hb : BaseDense.scale s.d s.r ≤ b) (he : E.card ≤ b)
    {d : ℕ} (c : Plan a.frame d (b^s.τ)) (pc : c.p = p s b) (qc : c.q = q m)
    (l : ↥a.book.labels) :
    (a.fibre l.val).card ≤ (stockAt (expo (b^s.d)) (ns E (b^s.d)) x
      (Moduli c.lengths c.axes (c.cr l))).card := by
  obtain ⟨w,eq⟩ := a.labels.mp l.property
  rw [c.cross_product l,pc,qc,←eq,a.prodL]
  have pos : 0 < (∏ i ∈ w.1.1.val, i) * a.prodM (code w) :=
    Nat.mul_pos (prod_pos fun l h => (large_primes w.1.1 l h).pos) (a.prodM_pos _)
  refine le_trans (a.serial_bound w a.layout) ?_
  rw [quota]
  split
  · next hem =>
    have md : a.prodM (code w) = 1 := by
      have h : mask w.1 = ∅ := by simp [mask,Active,hem,used]
      rw [prodM,a.md,h,prod_empty]
    have big := (mem_filter.mp w.1.1.property).2
    have up := (support_bounds a.base.base _ (large_primes w.1.1) big.separate).2
    have hi := big.allowed.high
    have small := big.allowed.size
    rw [support,card_image_of_injOn big.separate] at small
    apply le_trans (Nat.sub_le _ _)
    apply a.base.empty_stock hb he pos _ (by omega)
    rw [md,mul_one]
    exact up.trans (Nat.pow_le_pow_right a.base.pos (by omega))
  · next hne =>
    have hv := (mem_insert.mp (mem_sigma.mp w.1.2.property).1).resolve_left hne
    exact le_trans (a.bounds _ (mem_product.mpr ⟨w.1.1.property,hv⟩)).2 (a.cond w _ pos rfl)

#print axioms cross
end Data
end E1189.Dense.Concrete
