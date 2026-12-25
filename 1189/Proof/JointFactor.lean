import JointQuota
import DenseConcreteLayout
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

def prodM (l : ℕ) := ∏ j ∈ a.book.md l, q m (a.book.coord l j)

theorem prodM_pos (l : ℕ) : 0 < a.prodM l :=
  prod_pos fun j _ => (band_prime (q_mem m (a.book.coord l j))).pos

theorem prodM_le (w : Label m n) : a.prodM (code w) ≤ ∏ j ∈ w.1.2.val.1, m.U j := by
  unfold prodM
  rw [a.md]
  have e : (mask w.1).image Subtype.val = w.1.2.val.1 := used_image (sub w.1.2)
  refine le_trans (b:=∏ j ∈ mask w.1, m.U j.val) ?_ ?_
  · exact prod_le_prod' fun j _ => (m.fits j.val j.property _
      (a.book.pick (code w) j).property).1
  rw [←e,prod_image Subtype.val_injective.injOn]

theorem prodL (w : Label m n) :
    (∏ i ∈ a.book.lg (code w), p s b i) = ∏ i ∈ w.1.1.val, i := by
  rw [a.lg]
  have eq : (∏ i ∈ (lift s b w.1.1.val).image (p s b), i) =
      ∏ i ∈ lift s b w.1.1.val, p s b i := prod_image (p_inj s a.base.base).injOn
  rw [lift_image w.1.1.property] at eq
  exact eq.symm

theorem large_primes (P : Big s b) (l : ℕ) (hl : l ∈ P.val) : Nat.Prime l :=
  band_prime (mem_powerset.mp (mem_filter.mp P.property).1 hl)

theorem cond (w : Label m n) (u : ℕ) (hu : 0 < u)
    (e : u = (∏ i ∈ w.1.1.val, i) * a.prodM (code w)) :
    (caps m E w.1.1.val w.1.2.val.1).card ≤
      (stockAt (expo (b^s.d)) (ns E (b^s.d)) x u).card := by
  apply card_le_card
  intro l hl
  obtain ⟨lp,_,dv,h⟩ := (mem_filter.mp hl).2
  refine Digits.mem_available.mpr ⟨lp,(Nat.le_div_iff_mul_le hu).mpr ?_,dv⟩
  rw [e,mul_comm (∏ i ∈ w.1.1.val, i),←mul_assoc]
  exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (a.prodM_le w))) h

#print axioms cond
end Data
end E1189.Dense.Concrete
