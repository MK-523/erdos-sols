import Profile11
import Net11Equiv

namespace E552.Reserve
open E552.Defect E552.Network E552.Reg E552.Unrestricted

/-- Index i uses odd intermediate loss 2(B+1)(i+1)−1. -/
def stepLoss (B i : Nat) := 2*(B+(B+1)*i)+1

theorem spaced {B i j : Nat} (lt : i<j) : stepLoss B i+(2*B+1)<stepLoss B j := by
  have m := Nat.mul_le_mul_left (B+1) (show i+1 ≤ j from lt)
  rw [Nat.mul_add,Nat.mul_one] at m
  unfold stepLoss
  omega

theorem inRange {B i m c : Nat} (lt : i<m) (room : 2*(B+1)*m ≤ c) :
    B<stepLoss B i ∧ stepLoss B i<c := by
  have m' := Nat.mul_le_mul_left (B+1) (show i+1 ≤ m from lt)
  rw [Nat.mul_add,Nat.mul_one] at m'
  rw [Nat.mul_assoc] at room
  unfold stepLoss
  omega

def Catalogue (k c B t m : Nat) : Prop :=
  ∃ H : Nat → Rows, (∀ i, i<m → Profile k c B (stepLoss B i) t (H i)) ∧
    (∀ i j, i<j → j<m → ∀ f : Nat → Nat, ¬ Iso (k^2) (H i) (H j) f)

/-- Distinct bands of zero scores rule out all relabellings. -/
theorem catalogue {B k c t m : Nat} (kp : 0<k) (room : 2*(B+1)*m ≤ c)
    (all : ∀ i, i<m → Tuned k c B (stepLoss B i) t) : Catalogue k c B t m := by
  have each (i : Nat) : ∃ H, i<m → Profile k c B (stepLoss B i) t H := by
    by_cases hi : i<m
    · obtain ⟨H,p⟩ := all i hi
      exact ⟨H,fun _ => p⟩
    · exact ⟨fun _ => [], fun lt => False.elim (hi lt)⟩
  let H := fun i => Classical.choose (each i)
  have ok (i) (hi : i<m) : Profile k c B (stepLoss B i) t (H i) :=
    Classical.choose_spec (each i) hi
  refine ⟨H,ok,?_⟩
  intro i j lt jm f
  exact separate (ok i (by omega)) (ok j jm) kp (spaced lt)
    (Nat.le_of_lt (inRange jm room).2) f

/-- The scale here permits the loss, threshold and catalogue size all to grow. -/
def limit (c t : Nat) :=
  1+418*c^2+(pace c*pace c)^2+(pace c*c)^2+(pace c*t)^2

theorem scale {b c t k : Nat} (bc : b≤c) (big : limit c t ≤ k) :
    0<k ∧ 418*b^2≤k ∧ (pace b*pace b)^2≤k ∧ (pace b*c)^2≤k ∧ (pace b*t)^2≤k := by
  have ab : pace b ≤ pace c := Nat.mul_le_mul_left 128000 (by omega)
  have old := Nat.mul_le_mul_left 418 (Nat.pow_le_pow_left bc 2)
  have aa := Nat.pow_le_pow_left (Nat.mul_le_mul ab ab) 2
  have ac := Nat.pow_le_pow_left (Nat.mul_le_mul_right c ab) 2
  have at' := Nat.pow_le_pow_left (Nat.mul_le_mul_right t ab) 2
  unfold limit at big
  omega

#print axioms catalogue
#print axioms scale
end E552.Reserve
