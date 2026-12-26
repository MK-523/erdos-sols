import BlockFactor

namespace E552.Block

private theorem inflate (v t : Nat) (pos : 0 < t) : v ≤ v*t := by
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left v (show 1≤t by omega)

theorem budget_scale (a s t : Nat) (pos : 0<t) :
    budget a (s*t) ≤ budget a s * t^2 := by
  unfold budget
  rw [Nat.add_mul,Nat.pow_two t]
  apply Nat.add_le_add
  · exact Nat.le_of_eq (by ac_rfl)
  · rw [← Nat.mul_assoc 3]
    exact Nat.mul_le_mul_left _ (inflate t t pos)

private theorem quadratic_scale (a s t : Nat) (pos : 0<t) :
    s*t*(2*a+209+2*(s*t)) ≤ s*(2*a+209+2*s)*t^4 := by
  have e : 2*a+209+2*(s*t) ≤ (2*a+209+2*s)*t := by
    rw [Nat.add_mul (2*a+209), Nat.mul_assoc 2 s t]
    exact Nat.add_le_add_right (inflate (2*a+209) t pos) _
  calc
    _ ≤ s*t*((2*a+209+2*s)*t) := Nat.mul_le_mul_left _ e
    _ = s*(2*a+209+2*s)*t^2 := by rw [Nat.pow_two]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (by
      rw [show 4=2+2 by decide, Nat.pow_add]
      exact inflate _ _ (Nat.pow_pos pos))

/-- The starting loss for precision m/(m+1) grows at most quartically. -/
theorem start_bound (a m : Nat) : start a m ≤ start a 0 * (m+1)^4 := by
  let t := m+1
  have pos : 0<t := Nat.succ_pos _
  let s := rate 0
  have e : rate m = s*t := by simp [s,t,rate]
  unfold start
  dsimp only
  rw [e, Nat.add_mul _ _ ((m+1)^4), Nat.add_mul (4*a+2000)]
  refine Nat.add_le_add (Nat.add_le_add (inflate _ _ (Nat.pow_pos pos))
    (quadratic_scale a s t pos)) ?_
  change (s*t*(s*t))*(2*budget a (s*t)) ≤ (s*s)*(2*budget a s)*t^4
  calc
    _ ≤ (s*t*(s*t))*(2*(budget a s*t^2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (budget_scale a s t pos))
    _ = _ := by rw [show 4=2+2 by decide,Nat.pow_add,Nat.pow_two]; ac_rfl

end E552.Block
