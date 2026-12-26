import Coverage

/-! A finite reciprocal sum bound with an arbitrary integer
denominator. Taking a common multiple recovers the exact reciprocals. -/
namespace Credit357
open Finset
set_option maxHeartbeats 2400000
variable {S : ℕ → ℕ} {m n L i : ℕ}

def weight (S : ℕ → ℕ) (P L i : ℕ) :=
  if L ≤ i+1 then P / gapAt S i else 0

lemma one_weight (g : Increasing S m n) (P L : ℕ) (hi : i < m) :
    L*L*weight S P L i ≤ P*(allowed S (L*L) i + 1) := by
  unfold weight
  split
  · rename_i h
    have p := termLower g hi
    have low : i+1 ≤ gapAt S i := by unfold gapAt; omega
    have pos : 0 < gapAt S i := by omega
    have cap : L*L / gapAt S i ≤ i+1 :=
      Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self _ _).trans
        (Nat.mul_le_mul h (h.trans low))) pos
    rw [allowed,min_eq_right cap]
    have bound : L*L ≤ (L*L/gapAt S i+1)*gapAt S i :=
      ((Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)).le
    calc
      _ ≤ ((L*L/gapAt S i+1)*gapAt S i)*(P/gapAt S i) := Nat.mul_le_mul_right _ bound
      _ = (gapAt S i*(P/gapAt S i))*(L*L/gapAt S i+1) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)
  · simp

theorem reciprocal (g : Increasing S m n) (P L : ℕ) :
    2*(L*L)*(∑ i ∈ range m, weight S P L i) ≤
        P*(2*(L*L) + 2*m + (collisions S m).card) := by
  have h : (L*L)*(∑ i ∈ range m, weight S P L i) ≤
      P*((∑ i ∈ range m, allowed S (L*L) i)+m) := by
    have eq : (∑ i ∈ range m, (allowed S (L*L) i + 1)) =
        (∑ i ∈ range m, allowed S (L*L) i)+m := by simp [sum_add_distrib]
    rw [← eq,mul_sum,mul_sum]
    exact sum_le_sum fun i hi => one_weight g P L (mem_range.mp hi)
  have c := coverage g (L*L)
  rw [Nat.mul_assoc 2]
  refine (Nat.mul_le_mul_left 2 h).trans ?_
  rw [Nat.mul_left_comm 2 P]
  exact Nat.mul_le_mul_left P (by omega)

theorem reciprocal_half (g : Increasing S m n) (P L : ℕ)
    (excess : P*(4*(L*L) + 5*m + 1) < 4*(L*L)*(∑ i ∈ range m, weight S P L i)) :
    m+1 < 2*(collisions S m).card := by
  have h := reciprocal g P L
  by_contra! few
  have b : 2*(2*(L*L)+2*m+(collisions S m).card) ≤ 4*(L*L)+5*m+1 := by omega
  have c := Nat.mul_le_mul_left P b
  rw [Nat.mul_left_comm P 2] at c
  rw [Nat.mul_assoc 4] at excess
  rw [Nat.mul_assoc 2 (L*L)] at h
  omega

#print axioms reciprocal
#print axioms reciprocal_half
end Credit357
