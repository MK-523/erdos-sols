import RegDist
namespace E552.Pres
open E552.Defect E552.Reg
def Sub (n : Nat) (G R : Rows) (f : Nat → Nat) : Prop :=
  Simple n R ∧ (∀ x, x < n → R x ⊆ G x) ∧ ∀ x, x < n → f x ≤ (R x).length
def Spare (f : Nat → Nat) (R : Rows) (x : Nat) := f x < (R x).length
def Two (f : Nat → Nat) (R : Rows) (x y : Nat) :=
  Spare f R x ∧ Spare f R y ∧ (x = y → f x+2 ≤ (R x).length)
end E552.Pres
