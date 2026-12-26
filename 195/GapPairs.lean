import GapSpectrum

namespace Erdos195.GapSpectrum

theorem forceOne {t : Int → Nat} {n u b i j : Int}
    (fr : Frame t n) (no : NoUp t) (e : i ≠ j)
    (p : Pref t (-2*n) (-1) i) (q : Pref t n (3*n) j)
    (odd : u%2=1)
    (geo : 0 ≤ b ∧ b < u ∧ b+u < n ∧ n ≤ b+2*u ∧ b%2=j) :
    Run t (b+u) (-u) := by
  obtain ⟨pi,qi,h⟩ := p
  obtain ⟨pj,qj,g⟩ := q
  have a : t (b+u) < t b := by
    have neq : t (b+u) ≠ t b := fun e => by have := fr.inj e; omega
    apply Nat.lt_of_not_ge
    intro le
    apply no b u (by omega)
    exact ⟨by omega,fr.ac _ _ (by omega) (by omega) (by omega) (by omega),
      g _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  unfold Run
  rw [show b+u+ -u=b by omega,show b+u+2*(-u)=b-u by omega,show b+u+3*(-u)=b-2*u by omega]
  exact ⟨a,fr.ab _ _ (by omega) (by omega) (by omega) (by omega),
    h _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩

theorem liftRun {v : Int → Nat} {r b h : Int}
    (go : Run (fun x => v (2*x+r)) b (-h)) : Run v (2*b+r) (-(2*h)) := by
  unfold Run at *
  simpa only [show 2*(b+ -h)+r=2*b+r+ -(2*h) by omega,
    show 2*(b+2*(-h))+r=2*b+r+2*(-(2*h)) by omega,
    show 2*(b+3*(-h))+r=2*b+r+3*(-(2*h)) by omega] using go

/-- Simultaneous constraints on the actual gap, with no unspecified multiplier.
At least one of the two proposed starts must work. -/
theorem pairs (k : Nat) {u n b : Int} {t : Int → Nat}
    (tow : Tower t n) (no : NoUp t) (odd : u%2=1)
    (lo : 0 ≤ b)
    (lt : b+2^k < 2^k*u) (hi : b+2^k+2^k*u < n) (endpt : n ≤ b+2*(2^k*u)) :
    Run t (b+2^k*u) (-(2^k*u)) ∨ Run t (b+2^k+2^k*u) (-(2^k*u)) := by
  induction k generalizing n b t with
  | zero =>
    simp only [Int.pow_zero, Int.one_mul] at *
    have size : 5 ≤ n := by omega
    have fr := tow _ _ .root size
    obtain ⟨i,p⟩ := fr.left
    obtain ⟨j,q⟩ := fr.right
    have e := opposite size fr no p q
    by_cases bj : b%2=j
    · exact .inl (forceOne fr no e p q odd (by omega))
    · have hj := q.1
      have hj' := q.2.1
      exact .inr (forceOne fr no e p q odd (by omega))
  | succ k ih =>
    simp only [Int.pow_succ (2:Int) k,show (2:Int)^k*2=2*2^k by omega,
      show 2*2^k*u=2*(2^k*u) by rw [Int.mul_assoc]] at lt hi endpt ⊢
    have hr : b%2=0 ∨ b%2=1 := by omega
    have step := ih (n:=(n+1-b%2)/2) (b:=b/2) (follow _ hr tow)
      (recur no _) (by omega) (by omega) (by omega) (by omega)
    rcases step with a|a
    · left
      rw [show b+2*(2^k*u) = 2*(b/2+2^k*u)+b%2 by omega]
      exact liftRun a
    · right
      rw [show b+2*2^k+2*(2^k*u) = 2*(b/2+2^k+2^k*u)+b%2 by omega]
      exact liftRun a

#print axioms pairs
end Erdos195.GapSpectrum
