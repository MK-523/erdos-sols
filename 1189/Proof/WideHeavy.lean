import WideStock

/-!
# At least 48% of all labels lie in large cross rows
The aggregate cost of every other row and the discarded small cross
rows is bounded by elementary size estimates.
-/
namespace E1189.Wide
open Construct Construct.Data
set_option exponentiation.threshold 3500
set_option maxHeartbeats 1200000
variable {P : Type} [Fintype P] [LinearOrder P] {d : Data (Fin 17) P Unit}
    {u k offset M : ℕ}

theorem heavy (h : Huge u) (sz : Fintype.card P ≤ u^1193)
    (g : ∀ i, d.g i ≤ u^60) (sel : ∀ i, d.H i ≤ u^1195)
    (p : ∀ i, d.p i ≤ u^1193) (q : d.q () ≤ u^60) (r : d.r () = 2)
    (t : ∀ i, d.t i () ≤ u^796) (base : offset ≤ u^1601)
    (hk : u^2390 ≤ k) (size : offset + d.count = k)
    (many : d.crossCount ≤ M + 10000 * (Fintype.card P)^2) : 48*k ≤ 100*M := by
  have a := except_cross h sz g sel p q r t base
  have b : Fintype.card P ^ 2 ≤ u^2386 := by
    rw [pow_two,show 2386 = 1193 + 1193 by decide,pow_add]
    exact Nat.mul_le_mul sz sz
  have loss := b.trans (Nat.pow_le_pow_right h.pos (by decide : 2386 ≤ 2387))
  have scale := Bigger h (by decide : 2387 < 2390)
  omega

#print axioms heavy
end E1189.Wide
