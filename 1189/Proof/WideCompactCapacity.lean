import WideRowsCapacity
import WideHeavy
import MultiplicityPower

/-! # Fitting the cross rows at a smaller common height

Taking floor(101 n / 100) multipliers for a row of size n leaves room
for all excluded factors and for the multiplicity margin.
-/
noncomputable section
namespace E1189.Wide
open Finset Construct Construct.Data Chain
open scoped Classical
set_option exponentiation.threshold 3500
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {P : Type} [Fintype P] [LinearOrder P]
    {d : Data (Fin 17) P Unit} {u k x : ℕ} {c : Params P} {E : Finset ℕ}

theorem compact_floor {n a : ℕ}
    (ok : 101*n/100 ≤ a + 358*(101*n/100/100000)) : n + slack n ≤ a := by
  unfold slack
  by_cases h : n < 900
  · have : 101*n/100/100000 = 0 := by omega
    omega
  · omega

theorem compact_cross (b : d.WideRows u)
    (big : ∀ p ∈ E, 100000 ≤ p) (card : E.card ≤ 358)
    (hx : 101*u^2400 ≤ 400*x) (p q : P) :
    d.R p * d.R q + slack (d.R p * d.R q) ≤
    (stockAt (WideBase.expo (u^800)) (WideBase.ns E (u^800)) x (d.p p * d.p q)).card := by
  let n := d.R p * d.R q
  let r := d.p p * d.p q
  have nr : 4 * n * r ≤ u^2400 := by
    rw [show 4 * n * r = (2 * d.R p * d.p p) * (2 * d.R q * d.p q) by
      unfold n r
      rw [show 4 = 2 * 2 by decide]
      ac_rfl]
    apply (Nat.mul_le_mul (b.scale p) (b.scale q)).trans
    rw [← pow_add]
  have height : 101*n/100*r ≤ x := by
    have pay := Nat.mul_le_mul_right r (Nat.div_mul_le_self (101*n) 100)
    rw [Nat.mul_right_comm, Nat.mul_assoc 101] at pay
    rw [Nat.mul_assoc 4] at nr
    omega
  have room : 101*n/100 ≤ u^800 := by
    have h : n ≤ u^796 := (Nat.mul_le_mul (b.Rhi p) (b.Rhi q)).trans (by rw [← pow_add])
    have h' := (b.twice 796).trans (b.power (show 796+1 ≤ 800 by decide))
    omega
  have pos (a : P) : 0 < d.p a := Nat.zero_lt_of_lt (b.large (d.bigIx a))
  exact (compact_floor (n:=n) (WideBase.supply card big room)).trans
    (WideRows.stock_le (Nat.mul_pos (pos p) (pos q)) height)

theorem compact_small (h : Huge u) (hx : 101*u^2400 ≤ 400*x) : u^1202 * u^1195 ≤ x := by
  rw [← pow_add,show 1202+1195 = 2397 by decide]
  have := Bigger h (show 2397 < 2400 by decide)
  omega

theorem compact_base (h : Huge u) (big : ∀ p ∈ E, 100000 ≤ p) (card : E.card ≤ 358)
    (hx : 101*u^2400 ≤ 400*x) :
    Foundation (WideBase.ns E (u^800)) (WideBase.expo (u^800)) (2*u^800) x := by
  have old := WideBase.foundation h.big card big
  refine ⟨old.order,old.primes,old.expo,old.bound,?_,old.enough⟩
  apply le_trans _ (compact_small h hx)
  rw [← pow_add, mul_pow, ← mul_assoc]
  exact WideBase.growth h.big (le_trans (by decide) h.big) (by decide)

#print axioms compact_cross
end E1189.Wide
