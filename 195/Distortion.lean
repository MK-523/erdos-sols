import Std

/-!
A finite dilation obstruction for an ordering of the integers.
Write the proposed lower bound as n/m. The hypothesis
  n² ≤ m(2n+m)
is precisely n/m ≤ 1+√2 for n,m positive. The argument uses only
three four-term progressions, and works for arbitrary injective ranks.
-/
namespace Erdos195.Distortion

def Avoids (t : Int → Nat) : Prop :=
  ∀ a b c d : Int, a+c=2*b → b+d=2*c → a≠b →
    t a < t b → t b < t c → t c < t d → False

private theorem cube (m n q p : Nat)
    (hm : 0 < m) (hn : m < n) (h : n*n ≤ m*(2*n+m))
    (hq : q = 2*n+m) (hp : p = 3*n+2*m) :
    n*(q*q*q) ≤ m*(p*p*p) := by
  have hn3 : n ≤ 3*m := by
    apply Nat.le_of_not_lt
    intro H
    have h1 := Nat.mul_lt_mul_of_pos_right H (show n > 0 by omega)
    have h2 := Nat.mul_le_mul_left m (show 2*n+m ≤ 3*n by omega)
    have eq : m*(3*n) = 3*m*n := by simp only [Nat.mul_comm, Nat.mul_left_comm]
    omega
  have e : 3*q ≤ 2*p := by omega
  have e2 := Nat.mul_le_mul e e
  have e3 := Nat.mul_le_mul e2 e
  have eq1 : (3*q)*(3*q)*(3*q) = 27*(q*q*q) := by simp only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]
  have eq2 : (2*p)*(2*p)*(2*p) = 8*(p*p*p) := by simp only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]
  have h3 : 3*(q*q*q) ≤ p*p*p := by omega
  calc
    _ ≤ 3*m*(q*q*q) := Nat.mul_le_mul_right _ hn3
    _ = m*(3*(q*q*q)) := by simp only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ h3

theorem radial_inversion (t : Int → Nat)
    (inj : ∀ a b, t a = t b → a=b) (avoid : Avoids t)
    (m n N : Nat) (hm : 0 < m) (hn : m < n)
    (h : n*n ≤ m*(2*n+m)) :
    ∃ x y : Int, N < x.natAbs ∧ x.natAbs < y.natAbs ∧
      n*x.natAbs ≤ m*y.natAbs ∧ t y < t x := by
  let q := 2*n+m
  let p := 3*n+2*m
  have hq : q = 2*n+m := rfl
  have hp : p = 3*n+2*m := rfl
  have hs : 0 < q := by omega
  have hqp : q < p := by omega
  apply Classical.byContradiction
  intro bad
  have ordered (x y : Int) (hx : N < x.natAbs) (hy : x.natAbs < y.natAbs)
      (hxy : n*x.natAbs ≤ m*y.natAbs) : t x < t y := by
    have ne : t x ≠ t y := by
      intro E
      rw [inj _ _ E] at hy
      omega
    have nlt : ¬ t y < t x := fun E => bad ⟨x,y,hx,hy,hxy,E⟩
    omega
  have scale (a b : Nat) (ha : 0 < a) (hb : N < b) : N < a*b :=
    Nat.lt_of_lt_of_le hb (Nat.le_mul_of_pos_left b ha)
  have step (r : Nat) (hr : N < r) : t ↑(p*r) < t ↑(q*r) := by
    have hr0 : 0 < r := by omega
    have lt1 := Nat.mul_lt_mul_of_pos_right hn hr0
    have lt2 := Nat.mul_lt_mul_of_pos_right (show n < q by omega) hr0
    have lt3 := Nat.mul_lt_mul_of_pos_right hqp hr0
    have H1 : t (-(↑(m*r) : Int)) < t ↑(n*r) := by
      apply ordered <;> simp only [Int.natAbs_neg, Int.natAbs_natCast]
      · exact scale m r hm hr
      · exact lt1
      · simp only [Nat.mul_left_comm, Nat.le_refl]
    have H2 : t ↑(n*r) < t ↑(q*r) := by
      apply ordered <;> simp only [Int.natAbs_natCast]
      · exact scale n r (by omega) hr
      · exact lt2
      · rw [← Nat.mul_assoc, ← Nat.mul_assoc, hq]
        exact Nat.mul_le_mul_right _ h
    have eq1 : -(↑(m*r) : Int) + ↑(q*r) = 2*↑(n*r) := by
      rw [hq, Nat.add_mul]
      simp only [Nat.mul_assoc]
      omega
    have eq2 : (↑(n*r) : Int) + ↑(p*r) = 2*↑(q*r) := by
      rw [hp, hq]
      simp only [Nat.add_mul, Nat.mul_assoc]
      omega
    have ne : t ↑(p*r) ≠ t ↑(q*r) := by
      intro E
      have := inj _ _ E
      omega
    have nlt : ¬ t ↑(q*r) < t ↑(p*r) := avoid _ _ _ _ eq1 eq2 (by omega) H1 H2
    omega
  let k := N+1
  have hk : N < k := by omega
  have hqk := scale q k hs hk
  have hpk := scale p k (by omega) hk
  have s1 := step (q*(q*k)) (scale q _ hs hqk)
  have s2 := step (p*(q*k)) (scale p _ (by omega) hqk)
  have s3 := step (p*(p*k)) (scale p _ (by omega) hpk)
  rw [Nat.mul_left_comm q p (q*k)] at s2
  rw [Nat.mul_left_comm q p (p*k), Nat.mul_left_comm q p k] at s3
  have last : t ↑(q*(q*(q*k))) < t ↑(p*(p*(p*k))) := by
    apply ordered <;> simp only [Int.natAbs_natCast]
    · exact scale q _ hs (scale q _ hs hqk)
    · have pq := Nat.mul_lt_mul_of_pos_right hqp (show 0 < k by omega)
      have pq2 := Nat.mul_lt_mul_of_pos_right hqp (show 0 < q*k by omega)
      have pq3 := Nat.mul_lt_mul_of_pos_right hqp (show 0 < q*(q*k) by
        have := scale q _ hs hqk
        omega)
      exact Nat.lt_of_lt_of_le pq3 (Nat.mul_le_mul_left p
        (Nat.le_trans (Nat.le_of_lt pq2) (Nat.mul_le_mul_left p (Nat.le_of_lt pq))))
    · have X := Nat.mul_le_mul_right k (cube m n q p hm hn h hq hp)
      simpa only [Nat.mul_assoc] using X
  omega

#print axioms radial_inversion
end Erdos195.Distortion
