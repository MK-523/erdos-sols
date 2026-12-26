import Lean

/-!
# Discrete charges for the strengthened arm estimate

Here d = b - 2K + 2T, with T the integer arm length. For target row i
(numbered from 1), w is the integer width in equation (13) of Quarter.md.
The enhanced row supplies at least T + max (-i) (i-w) protected lengths.
Level two uses its vertex and the open edge ending at that row.
-/

namespace Erdos982.Arm

def pos (x : Int) : Int := max 0 x

def baseline (d i : Int) : Int := pos (d - 2*i)

def offset (w i : Int) : Int := max (-i) (i-w)

def enhanced (d w i : Int) : Int :=
  pos (d + 2*offset w i) +
  pos (d + 1 + offset w (i-1) + offset w i)

def width (d w : Int) : Int := max w (2*w - d)

def ramp (w i : Int) : Int := pos (2*i-w)

theorem ramp_min (d w i : Int) :
    ramp (width d w) i = pos (min (2*i-w) (d+2*i-2*w)) := by
  unfold ramp width pos
  omega

/-- Pointwise comparison including the interval crossing the midpoint. -/
theorem row_gain (d w i : Int) :
    baseline d (i-1) + baseline d i + 2*ramp (width d w) i ≤ enhanced d w i := by
  rw [ramp_min]
  unfold baseline enhanced offset pos
  by_cases h : 2*i ≤ w
  · rw [show max (-i) (i-w) = -i by omega,
        show max (-(i-1)) (i-1-w) = -(i-1) by omega]
    omega
  rw [show max (-i) (i-w) = i-w by omega]
  by_cases h' : 2*i = w+1
  · rw [show max (-(i-1)) (i-1-w) = -(i-1) by omega]
    omega
  rw [show max (-(i-1)) (i-1-w) = i-1-w by omega]
  omega

def total (f : Int → Int) : Nat → Int
  | 0 => 0
  | k+1 => total f k + f (↑(k+1 : Nat))

def potential (y : Int) : Int := y*y + 2*y

theorem ramp_step (w i : Int) :
    potential (ramp w i) ≤ potential (ramp w (i-1)) + 4 * ramp w i := by
  unfold potential ramp pos
  by_cases h : 2*i ≤ w
  · have a : max 0 (2*i-w) = 0 := by omega
    have b : max 0 (2*(i-1)-w) = 0 := by omega
    rw [a, b]
    decide
  by_cases h' : 2*i = w+1
  · have a : max 0 (2*i-w) = 1 := by omega
    have b : max 0 (2*(i-1)-w) = 0 := by omega
    rw [a, b]
    decide
  have a : max 0 (2*i-w) = 2*i-w := by omega
  have b : max 0 (2*(i-1)-w) = 2*(i-1)-w := by omega
  rw [a, b]
  grind


theorem sum_ramp (w : Int) (v : Nat) (hw : 0 ≤ w) :
    potential (ramp w v) ≤ 4 * total (ramp w) v := by
  induction v with
  | zero =>
    have h : ramp w 0 = 0 := by unfold ramp pos; omega
    change potential (ramp w 0) ≤ 4 * 0
    rw [h]
    decide
  | succ k ih =>
    have h := ramp_step w (↑(k+1 : Nat))
    rw [show (↑(k+1 : Nat) : Int) - 1 = k by omega] at h
    rw [total]
    omega

def plain (d i : Int) : Int := baseline d (i-1) + baseline d i

theorem sum_rows (d w : Int) (v : Nat) :
    total (plain d) v + 2 * total (ramp (width d w)) v ≤ total (enhanced d w) v := by
  induction v with
  | zero => simp [total]
  | succ k ih =>
    have h : plain d (↑(k+1 : Nat)) + 2*ramp (width d w) (↑(k+1 : Nat)) ≤
        enhanced d w (↑(k+1 : Nat)) := row_gain _ _ _
    simp only [total]
    omega

theorem arm_gain (d w : Int) (v : Nat) (hw : 0 ≤ w) :
    4 * (total (ramp w) v + total (enhanced d w) v - total (plain d) v)
      ≥ potential (ramp w v) + 2 * potential (ramp (width d w) v) := by
  have h₁ := sum_ramp w v hw
  have h₂ := sum_ramp (width d w) v (by unfold width; omega)
  have h₃ := sum_rows d w v
  omega

theorem baseline_step (d i : Int) :
    baseline d (i-1) * baseline d (i-1) ≤ baseline d i * baseline d i + 2*plain d i := by
  unfold plain baseline pos
  by_cases h : d - 2*i ≥ 0
  · rw [show max 0 (d-2*(i-1)) = d-2*(i-1) by omega,
        show max 0 (d-2*i) = d-2*i by omega]
    grind
  rw [show max 0 (d-2*i) = 0 by omega]
  by_cases h' : d-2*i = -1
  · rw [show max 0 (d-2*(i-1)) = 1 by omega]
    decide
  rw [show max 0 (d-2*(i-1)) = 0 by omega]
  decide

theorem sum_plain (d : Int) (v : Nat) :
    pos d * pos d ≤ baseline d v * baseline d v + 2*total (plain d) v := by
  induction v with
  | zero => simp [total, baseline]
  | succ k ih =>
    have h := baseline_step d (↑(k+1 : Nat))
    rw [show (↑(k+1 : Nat) : Int) - 1 = k by omega] at h
    rw [total]
    omega

#print axioms sum_plain
#print axioms arm_gain
#print axioms ramp_min
end Erdos982.Arm