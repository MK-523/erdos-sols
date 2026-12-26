import Stride
import SpanSum

/-! A fixed additive change under shifting h terms yields an arithmetic
progression of sums of consecutive groups of h terms. -/

namespace Credit357

variable {S : ℕ → ℕ} {m n h l w D : ℕ}

/-- Compare corresponding partial sums of two consecutive groups. -/
private lemma periodic_partial (g : Increasing S m n) {u : ℕ}
    (top : u+h+h ≤ m)
    (step : ∀ b < h, termAt S (u+h+b) = termAt S (u+b) + D) :
    ∀ b ≤ h, S (u+h+b) - S (u+h) = S (u+b) - S u + b*D := by
  intro b hb
  induction b with
  | zero => simp
  | succ b ih =>
    have prior := ih (by omega)
    have next := step b hb
    unfold termAt at next
    have lo := rise g (i:=u) (j:=u+b) (by omega) (by omega)
    have hi := rise g (i:=u+h) (j:=u+h+b) (by omega) (by omega)
    have incLo := g.pos (u+b) (by omega)
    have incHi := g.pos (u+h+b) (by omega)
    rw [show u+h+b.succ = u+h+b+1 by omega, show u+b.succ = u+b+1 by omega,
      Nat.succ_mul b D]
    omega

/-- Grouping by a period turns a translated repetition into a progression
with common difference hD. -/
theorem periodic_group (g : Increasing S m n) (hp : 0 < h)
    (inside : l+w+2 ≤ m/h)
    (period : ∀ j, h*l ≤ j → j+h < h*(l+w+2) → termAt S (j+h) = termAt S j + D) :
    ∀ i ≤ w+1, termAt (stride S h) (l+i) = termAt (stride S h) l + (h*D)*i := by
  have top : h*(l+w+2) ≤ m := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hp).mp inside
  have delta (k : ℕ) (lo : l ≤ k) (hi : k ≤ l+w) :
      termAt (stride S h) (k+1) = termAt (stride S h) k + h*D := by
    have left := Nat.mul_le_mul_left h lo
    have right : h*k+h+h ≤ h*(l+w+2) := by
      rw [← Nat.mul_succ, ← Nat.mul_succ]
      exact Nat.mul_le_mul_left h (by omega)
    have translated (b : ℕ) (hb : b < h) :
        termAt S (h*k+h+b) = termAt S (h*k+b)+D := by
      rw [Nat.add_right_comm (h*k) h b]
      exact period (h*k+b) (by omega) (by omega)
    simp only [termAt, stride, Nat.mul_succ]
    exact periodic_partial g (right.trans top) translated h le_rfl
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show l+i.succ = l+i+1 by omega, delta (l+i) (by omega) (by omega),
      ih (by omega), Nat.mul_succ (h*D) i, Nat.add_assoc]

#print axioms periodic_group

end Credit357

