import PureBox

/-! A nonnegative residual for two bit tests and a multiplicity. -/
namespace E1189.Pure
set_option maxHeartbeats 2000000

def gap (x y : ℕ) := x*x + y*y - 2*x*y

def residual (x y i q r s t u v a b : ℕ) :=
  gap x ((2*q+1)*2^i+r) + gap (r+s+1) (2^i) + gap y ((2*t+1)*2^i+u) +
  gap (u+v+1) (2^i) + gap (a+b+1) (2^i)

private theorem gap_step (x d : ℕ) : gap x (x+d) = d*d := by
  rw [gap,show x*x + (x+d)*(x+d) = d*d + 2*x*(x+d) by ring,Nat.add_sub_cancel]

private theorem gap_swap (x y : ℕ) : gap x y = gap y x := by
  unfold gap
  rw [add_comm,show 2*x*y = 2*y*x by ring]

theorem gap_zero {x y : ℕ} : gap x y = 0 ↔ x = y := by
  rcases le_total x y with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    simp [gap_step]
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [gap_swap]
    simp [gap_step]

theorem gap_add (x y : ℕ) : gap x y + 2*x*y = x*x+y*y := by
  rcases le_total x y with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [gap_step]
    ring
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [gap_swap,gap_step]
    ring

theorem residual_bound {n x y : ℕ} (hx : x<n) (hy : y<n) :
    ∀ i<n, ∀ q<n, ∀ r<n, ∀ s<n, ∀ t<n, ∀ u<n, ∀ v<n, ∀ a<n, ∀ b<n,
    residual x y i q r s t u v a b < 2^(100*n) := by
  intro i hi q hq r hr s hs t ht u hu v hv a ha b hb
  let N := 2^n
  have nn : n < N := Nat.lt_two_pow_self
  have ineq : 2^i ≤ N := Nat.pow_le_pow_right (by decide) hi.le
  have sq : N ≤ N^2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
  have main (z j l : ℕ) (hz : z < n) (hj : j < n) (hl : l < n) :
      gap z ((2*j+1)*2^i+l) ≤ 32*N^4 := by
    have big : (2*j+1)*2^i+l ≤ 4*N^2 := by
      have c := Nat.mul_le_mul (show 2*j+1 ≤ 3*N by omega) ineq
      rw [show 3*N*N = 3*N^2 by ring] at c
      omega
    have zle : z ≤ 4*N^2 := by omega
    exact (Nat.sub_le _ _).trans ((Nat.add_le_add (Nat.mul_le_mul zle zle)
      (Nat.mul_le_mul big big)).trans (by ring_nf;exact le_rfl))
  have aux (j l : ℕ) (hj : j < n) (hl : l < n) :
      gap (j+l+1) (2^i) ≤ 32*N^4 := by
    have big : j+l+1 ≤ 4*N^2 := by omega
    have ile : 2^i ≤ 4*N^2 := by omega
    exact (Nat.sub_le _ _).trans ((Nat.add_le_add (Nat.mul_le_mul big big)
      (Nat.mul_le_mul ile ile)).trans (by ring_nf;exact le_rfl))
  have bd : residual x y i q r s t u v a b ≤ 160*N^4 := by
    have e := main x q r hx hq hr
    have f := aux r s hr hs
    have g := main y t u hy ht hu
    have h := aux u v hu hv
    have j := aux a b ha hb
    unfold residual
    omega
  apply bd.trans_lt
  calc
    160*N^4 < 2^8*N^4 := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (Nat.two_pow_pos n))
    _ = 2^(8+n*4) := by unfold N;rw [←pow_mul,←pow_add]
    _ ≤ 2^(100*n) := Nat.pow_le_pow_right (by decide) (by omega)

#print axioms gap_zero
#print axioms gap_add
#print axioms residual_bound
end E1189.Pure
