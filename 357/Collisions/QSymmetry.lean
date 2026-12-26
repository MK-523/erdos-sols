import SpanSum

/-! Point symmetry of terms determines every odd block sum at that center. -/

namespace Credit357

variable {S : ℕ → ℕ} {m n i k K D : ℕ}

/-- A centered block has mean equal to its middle term if each pair
of equidistant terms has that same mean. -/
theorem symmetric_sum (g : Increasing S m n) (left : k ≤ i) (right : i+k < m)
    (sym : ∀ b ≤ k, termAt S (i-b) + termAt S (i+b) = 2*termAt S i) :
    S (i+k+1)-S (i-k) = (2*k+1)*termAt S i := by
  induction k with
  | zero => simp [termAt]
  | succ k ih =>
    have inner := ih (by omega) (by omega) (fun b hb => sym b (by omega))
    have outer := sym (k+1) le_rfl
    have lo := g.pos (i-(k+1)) (by omega)
    have hi := g.pos (i+(k+1)) right
    have mid := rise g (i:=i-k) (j:=i+k+1) (by omega) (by omega)
    have lower : i-(k+1)+1 = i-k := by omega
    have upper : i+(k+1) = i+k+1 := by omega
    change S (i-(k+1)+1)-S (i-(k+1)) + (S (i+(k+1)+1)-S (i+(k+1))) =
      2*termAt S i at outer
    rw [lower, upper] at outer
    rw [lower] at lo
    rw [upper] at hi
    rw [show i+k.succ = i+k+1 by omega, show i-k.succ = i-(k+1) by omega,
      show 2*k.succ+1 = (2*k+1)+2 by omega, Nat.add_mul]
    omega

/-- An arithmetic progression on the indices from i-K through i+K
has point symmetry about its middle term. -/
theorem progression_symmetry (left : K ≤ i)
    (ap : ∀ j ≤ 2*K, termAt S (i-K+j) = termAt S (i-K) + D*j) :
    ∀ b ≤ K, termAt S (i-b) + termAt S (i+b) = 2*termAt S i := by
  intro b hb
  have lo := ap (K-b) (by omega)
  have hi := ap (K+b) (by omega)
  have mid := ap K (by omega)
  rw [show i-K+(K-b) = i-b by omega] at lo
  rw [show i-K+(K+b) = i+b by omega, Nat.mul_add] at hi
  rw [Nat.sub_add_cancel left] at mid
  have balance : D*(K-b)+D*b = D*K := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hb]
  omega

/-- A progression gives the corresponding sum at every smaller radius. -/
theorem progression_centered_sum (g : Increasing S m n) (left : K ≤ i)
    (right : i+K < m)
    (ap : ∀ j ≤ 2*K, termAt S (i-K+j) = termAt S (i-K) + D*j)
    (small : k ≤ K) :
    S (i+k+1)-S (i-k) = (2*k+1)*termAt S i :=
  symmetric_sum g (small.trans left) (by omega)
    (fun b hb => progression_symmetry left ap b (hb.trans small))

#print axioms symmetric_sum
#print axioms progression_symmetry
#print axioms progression_centered_sum

end Credit357

