import PeriodicPieces

/-! An explicit square-root lower bound on the number of pieces
needed to cover a positive fraction of the list when collisions are few. -/
namespace Credit357
open Finset
set_option maxHeartbeats 3000000
variable {S : ℕ → ℕ} {m n h C : ℕ} {U : Finset ℕ} {w : ℕ → ℕ}

private theorem round_bound (x : ℕ) : ∃ L : ℕ, x ≤ L*L ∧ L*L ≤ 4*x := by
  have ex : ∃ L : ℕ, x ≤ L*L := ⟨x+1, by rw [Nat.mul_succ]; omega⟩
  let L := Nat.find ex
  refine ⟨L,Nat.find_spec ex,?_⟩
  by_cases small : L ≤ 1
  · have low : x ≤ L*L := Nat.find_spec ex
    by_cases z : x = 0
    · have l0 : L ≤ 0 := Nat.find_min' ex (m:=0) (by omega)
      simp [show L=0 by omega]
    · have : L*L ≤ 1*1 := Nat.mul_le_mul small small
      omega
  · have a : (L-1)*(L-1) < x := Nat.lt_of_not_ge (Nat.find_min ex
      (show L-1 < L by omega))
    have b : L ≤ 2*(L-1) := by omega
    calc
      _ ≤ 2*(L-1)*(2*(L-1)) := Nat.mul_le_mul b b
      _ = 4*((L-1)*(L-1)) := by rw [show 4=2*2 by decide]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ a.le

theorem periodic_few (g : Increasing S m n) (hp : 0 < h)
    (pieces : PeriodicPieces S m h U w) (cover : n ≤ C*(∑ l ∈ U, w l))
    (few : 2*(collisions S m).card ≤ m+1) :
    n ≤ (480*C^2*U.card)^2*h^3 := by
  by_cases z : n = 0
  · simp [z]
  have np : 0 < n := by omega
  have mn : m ≤ n := by
    by_cases mm : m = 0
    · omega
    have := termLower g (i:=m-1) (by omega)
    have := g.cap (m-1) (by omega)
    omega
  have low : (collisions S m).card ≤ h*n :=
    le_trans (show _ ≤ n by omega) (Nat.le_mul_of_pos_left _ hp)
  obtain ⟨L,lo,hi⟩ := round_bound (6400*(h*n))
  let R := U.card
  have mass := periodic_mass g hp pieces lo
  have lin : n ≤ 3*C^2*R*h*L := by
    apply Nat.le_of_mul_le_mul_right _ np
    calc
      n*n = n^2 := (Nat.pow_two _).symm
      _ ≤ (C*(∑ l ∈ U, w l))^2 := Nat.pow_le_pow_left cover 2
      _ = C^2*(∑ l ∈ U, w l)^2 := Nat.mul_pow _ _ _
      _ ≤ C^2*(R*(L*(2*(h*n)+(collisions S m).card))) := Nat.mul_le_mul_left _ mass
      _ ≤ C^2*(R*(L*(3*(h*n)))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
      _ = 3*C^2*R*h*L*n := by ac_rfl
  apply Nat.le_of_mul_le_mul_right _ np
  calc
    n*n ≤ (3*C^2*R*h*L)*(3*C^2*R*h*L) := Nat.mul_le_mul lin lin
    _ = (3*C^2*R*h)*(3*C^2*R*h)*(L*L) := by ac_rfl
    _ ≤ (3*C^2*R*h)*(3*C^2*R*h)*(4*(6400*(h*n))) := Nat.mul_le_mul_left _ hi
    _ = (480*C^2*R)^2*h^3*n := by
      rw [Nat.pow_two (480*C^2*R),Nat.pow_succ h 2,Nat.pow_two h,
        show 480 = 3*160 by decide,show 6400=80*80 by decide,show 160=2*80 by decide,
        show 4=2*2 by decide]
      ac_rfl

theorem periodic_threshold (g : Increasing S m n) (hp : 0 < h)
    (pieces : PeriodicPieces S m h U w) (cover : n ≤ C*(∑ l ∈ U, w l))
    (large : (480*C^2*U.card)^2*h^3 < n) :
    m+1 < 2*(collisions S m).card := by
  by_contra! few
  exact Nat.not_lt_of_ge (periodic_few g hp pieces cover few) large

#print axioms periodic_few
#print axioms periodic_threshold
end Credit357
