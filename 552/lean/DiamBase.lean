import PosSpecCore
import ThinMatch

namespace E552.Diam
open E552.Defect E552.PosSpec

def overlap (N : Nat) (G : Rows) (u v : Nat) := hits (D N G) (D N G u) v

def triples (N : Nat) (G : Rows) (p x : Nat) : List (Nat × Nat × Nat) :=
  ((G x).flatMap fun u => (G x).flatMap fun v => (G x).map fun w => (u,v,w)).filter fun b =>
    decide (b.1 ≠ b.2.1 ∧ b.1 ≠ b.2.2 ∧ b.2.1 ≠ b.2.2 ∧
      overlap N G b.1 b.2.1 < p ∧ overlap N G b.1 b.2.2 < p ∧ overlap N G b.2.1 b.2.2 < p)

theorem mem_triples {N x u v w p : Nat} {G : Rows} :
    (u,v,w) ∈ triples N G p x ↔ u ∈ G x ∧ v ∈ G x ∧ w ∈ G x ∧ u≠v ∧ u≠w ∧ v≠w ∧
    overlap N G u v < p ∧ overlap N G u w < p ∧ overlap N G v w < p := by
  simp [triples]
  constructor
  · rintro ⟨⟨_,a,_,b,_,c,rfl,rfl,rfl⟩,h⟩
    exact ⟨a,b,c,h⟩
  · rintro ⟨a,b,c,h⟩
    exact ⟨⟨u,a,v,b,w,c,rfl,rfl,rfl⟩,h⟩

end E552.Diam
