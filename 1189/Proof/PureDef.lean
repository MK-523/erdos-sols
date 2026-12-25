import FixedBasis
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace E1189.Pure

inductive Arith : (ℕ → ℕ) → Prop
  | var : Arith (fun k => k)
  | lit (c : ℕ) : Arith (fun _ => c)
  | add {f g : ℕ → ℕ} : Arith f → Arith g → Arith (fun k => f k + g k)
  | sub {f g : ℕ → ℕ} : Arith f → Arith g → Arith (fun k => f k - g k)
  | mul {f g : ℕ → ℕ} : Arith f → Arith g → Arith (fun k => f k * g k)
  | div {f g : ℕ → ℕ} : Arith f → Arith g → Arith (fun k => f k / g k)
  | mod {f g : ℕ → ℕ} : Arith f → Arith g → Arith (fun k => f k % g k)
  | pow {f g : ℕ → ℕ} : Arith f → Arith g → Arith (fun k => f k ^ g k)

def pop (n : ℕ) := (Nat.digits 2 n).sum

end E1189.Pure
