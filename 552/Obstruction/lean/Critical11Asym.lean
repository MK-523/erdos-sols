import Critical11Rows

namespace Square.Critical

/-- The critical-order construction attains the leading coefficient one,
uniformly for c at least twice the requested accuracy parameter. -/
theorem asym_upper (m c : Nat) (mp : 0<m) (mc : 2*m≤c) (L : Nat) :
    ∃ k : Nat, L<k ∧ c<k ∧ ∃ F : Nat,
      Ordered (k+c) (k^2) (k-c) F ∧
      m*F ≤ (m+1)*(c^2*(k+c+1)) ∧ E552.Reg.RegularHost (k^2) (k-c) := by
  obtain ⟨k,kl,kc,h⟩ := indexed_unbounded L (c:=c) (Nat.lt_of_lt_of_le (Nat.mul_pos (by decide) mp) mc)
  refine ⟨k,kl,kc,_,h,?_,h.regular⟩
  have coef : m*(c^2+2*c) ≤ (m+1)*c^2 := by
    rw [Nat.mul_add,Nat.add_mul,Nat.one_mul,←Nat.mul_assoc m 2 c,
      Nat.mul_comm m 2,Nat.pow_two]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right c mc) _
  rw [←Nat.mul_assoc,←Nat.mul_assoc (m+1)]
  exact Nat.mul_le_mul coef (by omega)

end Square.Critical
#print axioms Square.Critical.asym_upper
