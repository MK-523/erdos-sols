import Init

namespace E552.Counting

/-- Absorb the coefficient into one power of k per vertex, and the
labelling overhead into two more, using the square order. -/
theorem power {N k c t l : Nat} (eq : N = k^2) (pos : 0<k)
    (big : (32*c*c*c)^t ≤ k) (ht : 3≤t)
    (h : k^(t*N) ≤ (32*c*c*c)^(t*N) * (l*N^N)) :
    k^((t-3)*N) ≤ l := by
  have cost : (32*c*c*c)^(t*N) ≤ k^N := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left big N
  have labels : N^N=k^(2*N) := by rw [Nat.pow_mul,←eq]
  have split : (t-3)*N+3*N=t*N := by
    rw [←Nat.add_mul,Nat.sub_add_cancel ht]
  have three : k^N*(l*N^N)=l*k^(3*N) := by
    rw [labels,Nat.mul_left_comm,←Nat.pow_add]
    exact congrArg (fun x => l*k^x) (by omega)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos pos : 0<k^(3*N))
  rw [←Nat.pow_add,split,←three]
  exact Nat.le_trans h (Nat.mul_le_mul_right _ cost)

end E552.Counting
#print axioms E552.Counting.power
