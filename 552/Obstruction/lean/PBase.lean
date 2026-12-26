import Init

namespace Square
def Size {α : Type} (p : α → Prop) (n : Nat) : Prop :=
  ∃ l : List α, l.Nodup ∧ l.length = n ∧ ∀ x, x ∈ l ↔ p x

structure Plane {α β : Type} (k : Nat) (I : α → β → Prop) : Prop where
  rows : ∀ x, Size (I x) (k+1)
  cols : ∀ y, Size (fun x => I x y) (k+1)
  join : ∀ x y, x ≠ y → ∃ l, I x l ∧ I y l
  meet : ∀ l m, l ≠ m → ∃ x, I x l ∧ I x m
  rect : ∀ {x y l m}, x ≠ y → I x l → I x m → I y l → I y m → l = m

theorem Plane.dual {α β : Type} {k : Nat} {I : α → β → Prop} (p : Plane k I) :
    Plane k (fun y x => I x y) where
  rows := p.cols
  cols := p.rows
  join := p.meet
  meet := p.join
  rect := by
    intro x y l m ne a b c d
    exact Classical.byContradiction fun e => ne (p.rect e a c b d)

end Square
