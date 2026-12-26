import Defect
import Unrestricted
namespace E552.Reg
open E552.Defect
abbrev Vol (n : Nat) (R : Rows) := S (V n) (fun x => (R x).length)
def Sub (n : Nat) (G R : Rows) (d : Nat) : Prop :=
  Simple n R ∧ (∀ x, x < n → R x ⊆ G x) ∧ ∀ x, x < n → d ≤ (R x).length
def Best (n : Nat) (G R : Rows) (d : Nat) : Prop :=
  Sub n G R d ∧ ∀ T, Sub n G T d → Vol n R ≤ Vol n T
def Spare (d : Nat) (R : Rows) (x : Nat) := d < (R x).length
def Two (d : Nat) (R : Rows) (x y : Nat) :=
  Spare d R x ∧ Spare d R y ∧ (x = y → d+2 ≤ (R x).length)
def Free (G R : Rows) (x y : Nat) := y ∈ G x ∧ y ∉ R x
def Dist (x a y b : Nat) := (x ≠ y ∨ a ≠ b) ∧ (x ≠ b ∨ a ≠ y)
end E552.Reg
