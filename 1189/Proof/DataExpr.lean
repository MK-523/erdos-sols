import PureSyntax
import PureAnd

/-! A syntax tree indexed by the numerical function it computes.
The indices let Lean check the compiler one operation at a time. -/
namespace E1189.Build

inductive Expr : (ℕ → ℕ) → Type
  | var : Expr (fun k => k)
  | lit (c : ℕ) : Expr (fun _ => c)
  | add {f g : ℕ → ℕ} : Expr f → Expr g → Expr (fun k => f k + g k)
  | sub {f g : ℕ → ℕ} : Expr f → Expr g → Expr (fun k => f k - g k)
  | mul {f g : ℕ → ℕ} : Expr f → Expr g → Expr (fun k => f k * g k)
  | div {f g : ℕ → ℕ} : Expr f → Expr g → Expr (fun k => f k / g k)
  | mod {f g : ℕ → ℕ} : Expr f → Expr g → Expr (fun k => f k % g k)
  | pow {f g : ℕ → ℕ} : Expr f → Expr g → Expr (fun k => f k ^ g k)

end E1189.Build
