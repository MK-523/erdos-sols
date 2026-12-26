import Init

namespace E552.Ball

/-- The cost of relabelling contributes two powers of k per vertex.
The edit radius contributes a further a powers. The remaining coefficient
is bounded by v powers per vertex. -/
theorem absorbMany {N k c t a l v : Nat} (eq : N = k^2) (pos : 0<k)
    (big : (32*c*c*c)^t * 2^(c+2*a+1) ≤ k^v) (room : a+2+v≤t)
    (h : k^(t*N) ≤ (32*c*c*c)^(t*N) * (l*N^N*(2^(N*c+a*N) * ((2*k)^(a*N)*2^N)))) :
    k^((t-a-2-v)*N) ≤ l := by
  have cost := Nat.pow_le_pow_left big N
  have labels : N^N=k^(2*N) := by rw [Nat.pow_mul,←eq]
  have exp : (c+2*a+1)*N=N*c+a*N+(a*N+N) := by
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_comm c N]
    omega
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,exp,Nat.pow_add 2 (N*c+a*N),Nat.pow_add 2 (a*N)] at cost
  have count : (32*c*c*c)^(t*N) * (l*N^N*(2^(N*c+a*N) * ((2*k)^(a*N)*2^N))) ≤
      l*k^((a+2+v)*N) := by
    calc
      _ = ((32*c*c*c)^(t*N) * (2^(N*c+a*N) * (2^(a*N)*2^N))) *
          (l*k^(2*N)*k^(a*N)) := by
            rw [labels,Nat.mul_pow 2 k]
            ac_rfl
      _ ≤ (k^v)^N * (l*k^(2*N)*k^(a*N)) := Nat.mul_le_mul_right _ cost
      _ = _ := by
        rw [←Nat.pow_mul k v,
          show (a+2+v)*N=v*N+(2*N+a*N) by rw [Nat.add_mul,Nat.add_mul]; omega,
          Nat.pow_add k (v*N),Nat.pow_add k (2*N)]
        ac_rfl
  have split : (t-a-2-v)*N+(a+2+v)*N=t*N := by
    rw [←Nat.add_mul,show t-a-2-v+(a+2+v)=t by omega]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos pos : 0<k^((a+2+v)*N))
  rw [←Nat.pow_add,split]
  exact Nat.le_trans h count

theorem absorb {N k c t a l : Nat} (eq : N = k^2) (pos : 0<k)
    (big : (32*c*c*c)^t * 2^(c+2*a+1) ≤ k) (room : a+3≤t)
    (h : k^(t*N) ≤ (32*c*c*c)^(t*N) * (l*N^N*(2^(N*c+a*N) * ((2*k)^(a*N)*2^N)))) :
    k^((t-a-3)*N) ≤ l := by
  have bound := absorbMany eq pos (v:=1) (by simpa using big) (by omega) h
  rwa [show t-a-2-1=t-a-3 by omega] at bound

theorem cost {c a k : Nat} (ap : 1≤a) (ce : c = 26*a+47)
    (large : (32*c*c*c)^5 * 2^76 ≤ k) :
    (32*c*c*c)^(3*a+2) * 2^(c+2*a+1) ≤ k^a := by
  have cp : 0<c := by omega
  have pos : 0<32*c*c*c := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) cp) cp) cp
  have high := Nat.pow_le_pow_left large a
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul] at high
  exact Nat.le_trans (Nat.mul_le_mul
    (Nat.pow_le_pow_right pos (show 3*a+2≤5*a by omega))
    (Nat.pow_le_pow_right (by decide : 0<2) (show c+2*a+1≤76*a by omega))) high

end E552.Ball
#print axioms E552.Ball.absorbMany
#print axioms E552.Ball.absorb
#print axioms E552.Ball.cost
