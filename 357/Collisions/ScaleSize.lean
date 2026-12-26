import CollisionCount

namespace Credit357

/-- Choose a positive multiple of the common scale that fits inside the
sequence, with at most a factor of two lost to rounding. -/
theorem scale_size {K d n m : ℕ} (dk : 0 < d) (den : n ≤ d*m)
    (big : 2*d*(2^(2*K+1))^2 ≤ n) :
    ∃ L : ℕ, 0 < L ∧ 2^(2*K+1) ∣ L ∧ 2^(2*K+1)*L ≤ m ∧
      n ≤ 2*d*(2^(2*K+1))*L := by
  let M : ℕ := 2^(2*K+1)
  let q := m/(M*M)
  have mp : 0 < M := Nat.pow_pos (by decide)
  have mp2 : 0 < M*M := Nat.mul_pos mp mp
  have fit : M*M ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ dk
    calc
      d*(M*M) ≤ 2*d*(M*M) := Nat.mul_le_mul_right _ (by omega)
      _ = 2*d*(2^(2*K+1))^2 := by rw [Nat.pow_two]
      _ ≤ d*m := big.trans den
  have qp : 0 < q := Nat.succ_le_iff.mp ((Nat.le_div_iff_mul_le mp2).mpr
    (show 1*(M*M) ≤ m by omega))
  refine ⟨M*q, Nat.mul_pos mp qp, ⟨q,rfl⟩, ?_, ?_⟩
  · change M*(M*q) ≤ m
    rw [← Nat.mul_assoc, Nat.mul_comm (M*M)]
    exact Nat.div_mul_le_self _ _
  · have top : m < (q+1)*(M*M) :=
      (Nat.div_lt_iff_lt_mul mp2).mp (Nat.lt_succ_self _)
    calc
      n ≤ d*m := den
      _ ≤ d*((2*q)*(M*M)) := Nat.mul_le_mul_left d
        (top.le.trans (Nat.mul_le_mul_right _ (by omega)))
      _ = 2*d*M*(M*q) := by ac_rfl

/-- A quadratic estimate in the chosen block length gives a quadratic
estimate in the ambient bound. -/
theorem scale_quadratic {K d n L T : ℕ} (size : n ≤ 2*d*(2^(2*K+1))*L)
    (many : L*L ≤ T) : n*n ≤ (2*d*(2^(2*K+1)))^2 * T := by
  let c := 2*d*(2^(2*K+1))
  calc
    n*n ≤ (c*L)*(c*L) := Nat.mul_le_mul size size
    _ = c^2*(L*L) := by rw [Nat.pow_two]; ac_rfl
    _ ≤ c^2*T := Nat.mul_le_mul_left _ many

/-- A fixed quadratic lower bound eventually beats half the mark count. -/
theorem quadratic_half {m n C T : ℕ} (mn : m ≤ n) (quad : n*n ≤ C*T)
    (big : C+1 < n) : m+1 < 2*T := by
  have nt : n < T := by
    by_contra h
    have a := Nat.mul_le_mul_left C (show T ≤ n by omega)
    have b := Nat.mul_lt_mul_of_pos_right (show C < n by omega) (show 0 < n by omega)
    omega
  omega

#print axioms scale_size
#print axioms scale_quadratic
#print axioms quadratic_half
end Credit357
