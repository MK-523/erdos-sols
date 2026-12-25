import BaseDenseLoad

/-! # Numerical certificates for the joint deletion tests -/
namespace E1189.Dense.Numeric
open Finset SharpTail Aux
set_option maxHeartbeats 2400000
variable {t b x K p q a m n A : ℕ} {s : Scale t} {P : Finset ℕ}

variable {I J : Type} [DecidableEq I]
variable {Q : J → Type}
variable {B : Joint.Book I Q} {N : ℕ → ℕ}

theorem parameters [Fintype J] [∀ j, Fintype (Q j)] (h : s.At b x) (hb : threshold s K ≤ b) (ha : A ≤ 2*s.r+1)
    (hj : Fintype.card J ≤ 4*K*(Nat.log 2 (b^s.c)+1))
    (layout : B.Layout s.D A (b^s.τ) x) (count : B.supports.card ≤ x) :
    B.Parameters s.D A (b^s.τ) x (b^s.β) (power s) where
  toLayout := layout
  xpos := by have := h.limit;omega
  upos := Nat.pow_pos h.pos
  count := count
  order := moment_order h
  load := moment_load hb ha hj

theorem limits (h : s.At b x) (hb : threshold s K ≤ b)
    (z : B.Frame N s.D) (hz : z.G.card ≤ s.r) :
    Joint.Book.Frame.Limits z x (b^s.τ) := by
  have sub : z.sets ⊆ z.G.powerset :=
    fun _ h => mem_powerset.mpr (z.size _ h).2.2
  have count : z.sets.card ≤ 2^s.r := by
    apply (card_le_card sub).trans
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) hz
  have info := scale_info s
  have bounds := s.bounds
  have scale := (max_le_iff.mp (max_le_iff.mp (max_le_iff.mp hb).2).2).2
  have total : 8*(z.sets.card+1)^2 ≤ b :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right count 1) 2)).trans scale
  refine ⟨total.trans (Nat.le_self_pow (by omega : s.τ ≠ 0) _),?_⟩
  exact (Nat.mul_le_mul_left 8 (Nat.le_self_pow (by decide : 2 ≠ 0) _)).trans
    (total.trans ((Nat.le_self_pow (by omega : 2*s.r ≠ 0) _).trans h.left))

#print axioms limits
#print axioms parameters
end E1189.Dense.Numeric
