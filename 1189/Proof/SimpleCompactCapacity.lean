import SimpleSharperTheorem

/-! # Fitting the cross rows at a smaller common height

Taking floor(21 n / 20) multipliers for a row of size n leaves room
for all excluded factors and for the multiplicity margin.
-/
noncomputable section
namespace E1189.Simple
open Finset Construct Construct.Data Chain
open scoped Classical
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {P : Type} [Fintype P] [LinearOrder P]
    {d : Data (Fin 2) P Unit} {u k x : ℕ} {c : Params P} {E : Finset ℕ}

theorem compact_floor {n a : ℕ}
    (ok : 21*n/20 ≤ a + 43*(21*n/20/1000)) : n + slack n ≤ a := by
  unfold slack
  by_cases h : n < 900
  · have : 21*n/20/1000 = 0 := by omega
    omega
  · omega

theorem compact_cross (b : d.SimpleRows u)
    (big : ∀ p ∈ E, 1000 ≤ p) (card : E.card ≤ 43)
    (hx : 21*u^200 ≤ 80*x) (p q : P) :
    d.R p * d.R q + slack (d.R p * d.R q) ≤
    (stockAt (SimpleBase.expo (u^46)) (SimpleBase.ns E (u^46)) x (d.p p * d.p q)).card := by
  let n := d.R p * d.R q
  let r := d.p p * d.p q
  have nr : 4 * n * r ≤ u^200 := by
    rw [show 4 * n * r = (2 * d.R p * d.p p) * (2 * d.R q * d.p q) by
      unfold n r
      rw [show 4 = 2 * 2 by decide]
      ac_rfl]
    apply (Nat.mul_le_mul (b.scale p) (b.scale q)).trans
    rw [← pow_add]
  have height : 21*n/20*r ≤ x := by
    have pay := Nat.mul_le_mul_right r (Nat.div_mul_le_self (21*n) 20)
    rw [Nat.mul_right_comm, Nat.mul_assoc 21] at pay
    rw [Nat.mul_assoc 4] at nr
    omega
  have room : 21*n/20 ≤ u^46 := by
    have h : n ≤ u^42 := (Nat.mul_le_mul (b.Rhi p) (b.Rhi q)).trans (by rw [← pow_add])
    have h' := (b.twice 42).trans (b.power (show 42+1 ≤ 46 by decide))
    omega
  have pos (a : P) : 0 < d.p a := Nat.zero_lt_of_lt (b.large (d.bigIx a))
  exact (compact_floor (n:=n) (SimpleBase.supply card big room)).trans
    (SimpleRows.stock_le (Nat.mul_pos (pos p) (pos q)) height)

theorem compact_small (h : Huge u) (hx : 21*u^200 ≤ 80*x) : u^92 * u^87 ≤ x := by
  rw [← pow_add,show 92+87 = 179 by decide]
  have := Bigger h (show 179 < 200 by decide)
  omega

theorem compact_base (h : Huge u) (big : ∀ p ∈ E, 1000 ≤ p) (card : E.card ≤ 43)
    (hx : 21*u^200 ≤ 80*x) :
    Foundation (SimpleBase.ns E (u^46)) (SimpleBase.expo (u^46)) (2*u^46) x := by
  have old := SimpleBase.foundation h.big card big
  refine ⟨old.order,old.primes,old.expo,old.bound,?_,old.enough⟩
  apply le_trans _ (compact_small h hx)
  rw [← pow_add, mul_pow, ← mul_assoc]
  exact SimpleBase.growth h.big (le_trans (by decide) h.big) (by decide)

#print axioms compact_cross
end E1189.Simple

