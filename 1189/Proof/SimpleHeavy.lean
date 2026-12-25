import SimpleStock

/-!
# At least 48% of all labels lie in large cross rows
The aggregate cost of every other row and the discarded small cross
rows is bounded by elementary size estimates.
-/
namespace E1189.Simple
open Construct Construct.Data
set_option maxHeartbeats 1200000
variable {P : Type} [Fintype P] [LinearOrder P] {d : Data (Fin 2) P Unit}
    {u k offset M : ℕ}

theorem heavy (h : Huge u) (sz : Fintype.card P ≤ u^82)
    (g : ∀ i, d.g i ≤ u^5) (sel : ∀ i, d.H i ≤ u^86)
    (p : ∀ i, d.p i ≤ u^82) (q : d.q () ≤ u^5) (r : d.r () = 2)
    (t : ∀ i, d.t i () ≤ u^50) (base : offset ≤ u^100)
    (hk : u^180 ≤ k) (size : offset + d.count = k)
    (many : d.crossCount ≤ M + 10000 * (Fintype.card P)^2) : 48*k ≤ 100*M := by
  have a := except_cross h sz g sel p q r t base
  have b : Fintype.card P ^ 2 ≤ u^164 := by
    rw [pow_two,show 164 = 82 + 82 by decide,pow_add]
    exact Nat.mul_le_mul sz sz
  have loss := b.trans (Nat.pow_le_pow_right h.pos (by decide : 164 ≤ 170))
  have scale := Bigger h (by decide : 170 < 180)
  omega

#print axioms heavy
end E1189.Simple
