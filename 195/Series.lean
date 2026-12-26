import ThinCount

/-! The condition on the actual partial sums, with denominators cleared.
No real analysis or Mathlib required. -/
namespace Erdos195.Thin
set_option maxHeartbeats 3000000

def weighted (u : Nat → Nat) : Nat → Nat
  | 0 => u 0
  | j+1 => 3 * weighted u j + u (j+1)

def Series (F : Nat → Nat) : Prop :=
  ∀ A : Nat, ∃ n : Nat, A * 3^n < weighted (fun r => F (3^r)) n

theorem identity3 {F : Nat → Nat} (m : Mono F) (k q j : Nat) :
    2 * weighted (budget F k q) j + budget F k q j =
      3 * spent F k q j + (3 * budget F k q 0) * 3^j := by
  induction j with
  | zero => simp only [spent, weighted, Nat.pow_zero, Nat.mul_one]; omega
  | succ j ih =>
    have le := increasing m k q (i:=j) (j:=j+1) (by omega)
    rw [weighted, spent, Nat.pow_succ, ← Nat.mul_assoc (3 * budget F k q 0)]
    omega

theorem comparison (F : Nat → Nat) (k q : Nat) (pos : 0 < q) (j : Nat) :
    weighted (fun r => F (3^r)) (k+j) + q ≤
      q * weighted (budget F k q) j + (weighted (fun r => F (3^r)) k + q) * 3^j := by
  induction j with
  | zero => simp only [weighted, Nat.add_zero, Nat.pow_zero, Nat.mul_one]; omega
  | succ j ih =>
    have h : F (3^(k+(j+1))) < q * budget F k q (j+1) + q := by
      unfold budget
      have r := Nat.mod_lt (F (3^(k+(j+1)))) pos
      have v := Nat.div_add_mod (F (3^(k+(j+1)))) q
      omega
    rw [← Nat.add_assoc k j, weighted, show weighted (budget F k q) (j+1) = 3*weighted (budget F k q) j + budget F k q (j+1) from rfl,
      Nat.pow_succ (3:Nat) j, ← Nat.mul_assoc (weighted _ k + q), Nat.mul_add q,
      Nat.mul_left_comm q 3, Nat.add_assoc k j 1]
    omega

theorem seriesDiv {F : Nat → Nat} (m : Mono F) (s : Series F) : Divergence F := by
  intro k q A pos
  apply Classical.byContradiction
  intro no
  let u := fun r : Nat => F (3^r)
  let T := 3*A+3*budget F k q 0
  let C := q*T + (weighted u k + q)
  obtain ⟨n,high⟩ := s C
  change C * 3^n < weighted u n at high
  by_cases x : k ≤ n
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le x
    have bound : weighted (budget F k q) j ≤ T * 3^j := by
      have low : spent F k q j ≤ A * 3^j := Nat.le_of_not_gt fun e => no ⟨j,e⟩
      have eq := identity3 m k q j
      unfold T
      rw [Nat.add_mul, Nat.mul_assoc 3 A]
      omega
    have aux := comparison F k q pos j
    change weighted u (k+j) + q ≤ q * weighted (budget F k q) j +
      (weighted u k + q) * 3^j at aux
    have last : C * 3^j < weighted u (k+j) := Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_left _ (power (by omega))) high
    unfold C at last
    rw [Nat.add_mul, Nat.mul_assoc q T] at last
    have := Nat.mul_le_mul_left q bound
    omega
  · have le : ∀ j, n ≤ j → weighted u n ≤ weighted u j := by
      intro j
      induction j with
      | zero => intro e; have : n=0 := by omega
                subst n; exact Nat.le_refl _
      | succ j ih =>
        intro e
        by_cases y : n=j+1
        · rw [y]; exact Nat.le_refl _
        · have := ih (by omega)
          rw [show weighted u (j+1) = 3*weighted u j + u (j+1) from rfl]
          omega
    have low : C ≤ C * 3^n := by
      simpa using Nat.mul_le_mul_left C (power (i:=0) (j:=n) (by omega))
    have := le k (by omega)
    have cc : weighted u k ≤ C := by unfold C; omega
    omega

theorem divSeries {F : Nat → Nat} (m : Mono F) (d : Divergence F) : Series F := by
  intro A
  obtain ⟨j,a⟩ := d 0 1 A (by decide)
  refine ⟨j,?_⟩
  have eq := identity3 m 0 1 j
  have b : budget F 0 1 = fun r => F (3^r) := by funext r; simp [budget]
  have le : budget F 0 1 j ≤ weighted (budget F 0 1) j := by
    cases j <;> rw [weighted] <;> omega
  rw [b] at eq le
  omega

theorem divLarge {F : Nat → Nat} (d : Divergence F) : Large F := by
  intro B
  apply Classical.byContradiction
  intro h
  obtain ⟨j,e⟩ := d 0 (B+1) 0 (by omega)
  have b : ∀ i, budget F 0 (B+1) i = 0 := by
    intro i
    apply Nat.div_eq_of_lt
    have l : F (3^(0+i)) < B := Nat.lt_of_not_ge (fun p => h ⟨_,p⟩)
    omega
  have z : ∀ i, spent F 0 (B+1) i = 0 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => simp [spent, ih, b]
  rw [z] at e
  omega

theorem seriesCount {F : Nat → Nat} (m : Mono F) (s : Series F) (H : Nat → Nat) :
    ∃ f : Nat → Int, Function.Injective f ∧ (∀ x, ∃ i, f i=x) ∧
      Shell.FiveFree f ∧ Counts f F ∧
      ∀ i j k l, i < j → j < k → k < l → Merge.AP (f i) (f j) (f k) (f l) →
        H (f i).natAbs + 2*(f i).natAbs < (f j-f i).natAbs :=
  sublinear m (seriesDiv m s) (divLarge (seriesDiv m s)) H

#print axioms seriesDiv
#print axioms divSeries
#print axioms seriesCount
end Erdos195.Thin
