import Init

namespace E552

abbrev Rows := Nat → List Nat

structure Simple (N : Nat) (G : Rows) : Prop where
  nodup : ∀ x, x < N → (G x).Nodup
  bound : ∀ x, x < N → ∀ y ∈ G x, y < N
  loopless : ∀ x, x < N → x ∉ G x
  symm : ∀ x, x < N → ∀ y ∈ G x, x ∈ G y

def UniqueCommon (N : Nat) (G : Rows) : Prop :=
  ∀ x, x < N → ∀ y, y < N → x ≠ y →
    ∀ a ∈ G x, a ∈ G y → ∀ b ∈ G x, b ∈ G y → a = b

structure Avoid (N n : Nat) (G : Rows) : Prop extends Simple N G where
  unique : UniqueCommon N G
  high : ∀ x, x < N → N ≤ (G x).length + n

def ExistsAvoid (N n : Nat) : Prop := ∃ G : Rows, Avoid N n G

end E552

