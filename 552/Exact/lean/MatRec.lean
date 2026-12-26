import Frobenius
import Trace83

/-!
Trace recurrences for the cycle counts. Matrices are functions on natural
indices, and all sums are over the specified list of indices.
-/

namespace E552.PowerTrace

def mul (u : W) (A B : Matrix) : Matrix :=
  fun i j => total u (fun k => A i k * B k j)

theorem total_mul_right (u : W) (f : Nat → Nat) (b : Nat) :
    total u (fun i => f i * b) = total u f * b := by
  rw [Nat.mul_comm (total u f), ← total_mul]
  exact total_congr fun i _ => Nat.mul_comm _ _

theorem mul_assoc (u : W) (A B C : Matrix) :
    mul u (mul u A B) C = mul u A (mul u B C) := by
  funext i j
  calc
    _ = total u (fun y => total u (fun x => A i x * B x y * C y j)) := by
      apply total_congr
      intro y _
      exact (total_mul_right u (fun x => A i x * B x y) (C y j)).symm
    _ = total u (fun x => total u (fun y => A i x * B x y * C y j)) :=
      exchange u u (fun y x => A i x * B x y * C y j)
    _ = _ := by
      apply total_congr
      intro x _
      simp only [Nat.mul_assoc]
      exact total_mul u (A i x) (fun y => B x y * C y j)

theorem total_pick {u : W} {i : Nat} (hu : u.Nodup) (hi : i ∈ u) (f : Nat → Nat) :
    total u (fun j => if j = i then f j else 0) = f i := by
  induction u with
  | nil => simp at hi
  | cons a u ih =>
    obtain ⟨ha, htail⟩ := List.nodup_cons.mp hu
    change (if a = i then f a else 0) + total u (fun j => if j = i then f j else 0) = _
    by_cases eq : a = i
    · subst a
      have hz : total u (fun j => if j = i then f j else 0) = 0 := by
        refine Eq.trans ?_ (total_zero u)
        apply total_congr
        intro j hj
        exact if_neg (fun e : j = i => ha (e ▸ hj))
      simp [hz]
    · have tail := (List.mem_cons.mp hi).resolve_left (Ne.symm eq)
      rw [if_neg eq, Nat.zero_add, ih htail tail]

private theorem total_delta {u : W} {i : Nat} (hu : u.Nodup) (hi : i ∈ u)
    (f : Nat → Nat) (b : Nat) :
    total u (fun j => f j * (if j = i then b else 0)) = b * f i := by
  refine Eq.trans ?_ (total_pick hu hi (fun j => b * f j))
  apply total_congr
  intro j _
  by_cases h : j = i
  · simp [h, Nat.mul_comm]
  · simp [h]

private theorem power_split_pos (u : W) (A : Matrix) (k : Nat) :
    power u A (k + 1 + 2) = mul u (power u A (k + 1)) (mul u A A) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change mul u A (power u A (k + 1 + 2)) =
      mul u (mul u A (power u A (k + 1))) (mul u A A)
    rw [ih, mul_assoc]

/-- Multiplying by the matrix square on the right extends each walk by two
steps. The empty walk requires that the starting index occur exactly once. -/
theorem power_add_two {u : W} (hu : u.Nodup) (A : Matrix) (k : Nat)
    {i : Nat} (hi : i ∈ u) (j : Nat) :
    power u A (k + 2) i j = mul u (power u A k) (mul u A A) i j := by
  cases k with
  | zero =>
    change mul u A A i j = total u (fun t => (if i = t then 1 else 0) * mul u A A t j)
    symm
    refine Eq.trans ?_ (total_pick hu hi (fun t => mul u A A t j))
    apply total_congr
    intro t _
    by_cases h : t = i
    · simp [h]
    · simp [h, Ne.symm h]
  | succ k => rw [power_split_pos]

/-- If all row sums are d, each row of the kth power sums to d^k. -/
theorem power_row_total {u : W} {A : Matrix} {d : Nat} (hu : u.Nodup)
    (rows : ∀ i ∈ u, total u (A i) = d) (k : Nat) (i : Nat) (hi : i ∈ u) :
    total u (power u A k i) = d ^ k := by
  cases k with
  | zero =>
    rw [Nat.pow_zero]
    refine Eq.trans ?_ (total_pick hu hi (fun _ => 1))
    apply total_congr
    intro t _
    simp only [power, eq_comm]
  | succ k =>
    induction k generalizing i with
    | zero => simpa [power] using rows i hi
    | succ k ih =>
      calc
        _ = total u (fun t => total u (fun j => A i t * power u A (k + 1) t j)) :=
          exchange u u (fun j t => A i t * power u A (k + 1) t j)
        _ = total u (fun t => A i t * d ^ (k + 1)) := by
          apply total_congr
          intro t ht
          rw [total_mul, ih t ht]
        _ = _ := by
          rw [total_mul_right, rows i hi, Nat.mul_comm, Nat.pow_succ d (k + 1)]

/-- Apply a count identity for A² + P to each diagonal entry of
A^k (A² + P), using the row total for the constant-column term. -/
private theorem diagonal83 {u : W} {A P : Matrix} {ν : Nat → Nat} {d : Nat}
    (hu : u.Nodup) (rows : ∀ i ∈ u, total u (A i) = 10)
    (sq : ∀ i ∈ u, ∀ j ∈ u, mul u A A i j + P i j = (if i = j then d else 0) + ν j)
    (k : Nat) {i : Nat} (hi : i ∈ u) :
    power u A (k + 2) i i + mul u (power u A k) P i i =
      d * power u A k i i + ν i * 10 ^ k := by
  rw [power_add_two hu A k hi]
  calc
    _ = total u (fun t => power u A k i t * (if t = i then d else 0) +
        power u A k i t * ν i) := by
      change total u (fun t => power u A k i t * mul u A A t i) +
        total u (fun t => power u A k i t * P t i) = _
      rw [← total_add]
      apply total_congr
      intro t ht
      rw [← Nat.mul_add, sq t ht i hi, Nat.mul_add]
    _ = _ := by
      rw [total_add, total_delta hu hi, total_mul_right, power_row_total hu rows k i hi,
        Nat.mul_comm (10 ^ k)]

private theorem recurrence83 {u : W} {A P : Matrix} {ν : Nat → Nat} {d : Nat}
    (hu : u.Nodup) (sum : total u ν = 93) (rows : ∀ i ∈ u, total u (A i) = 10)
    (sq : ∀ i ∈ u, ∀ j ∈ u, mul u A A i j + P i j = (if i = j then d else 0) + ν j)
    (k : Nat) :
    traces u A (k + 2) + tr u (mul u (power u A k) P) =
      d * traces u A k + 93 * 10 ^ k := by
  unfold traces tr
  rw [← total_add]
  calc
    _ = total u (fun i => d * power u A k i i + ν i * 10 ^ k) :=
      total_congr fun _ hi => diagonal83 hu rows sq k hi
    _ = _ := by rw [total_add, total_mul, total_mul_right, sum]

/-- Traces on whole cycles from the square and row counts. -/
theorem cycleRec83 {u : W} {C : Matrix} {ν : Nat → Nat}
    (hu : u.Nodup) (sum : total u ν = 93) (rows : ∀ i ∈ u, total u (C i) = 10)
    (sq : ∀ i ∈ u, ∀ j ∈ u, mul u C C i j = (if i = j then 7 else 0) + ν j) :
    CycleTraceRec83 (traces u C) := by
  intro k
  have recC := recurrence83 (P := fun _ _ => 0) (d := 7) hu sum rows sq k
  simpa only [tr, mul, Nat.mul_zero, total_zero, Nat.add_zero] using recC

/-- Traces on residues within cycles, given the block return count. -/
theorem refinedRec83 {u v : W} {C D P : Matrix} {ξ : Nat → Nat}
    (hv : v.Nodup) (sum : total v ξ = 93) (rows : ∀ i ∈ v, total v (D i) = 10)
    (sq : ∀ i ∈ v, ∀ j ∈ v, mul v D D i j + P i j = (if i = j then 10 else 0) + ξ j)
    (block : ∀ k, tr v (mul v (power v D k) P) = 3 * traces u C k) :
    RefinedTraceRec83 (traces u C) (traces v D) := by
  intro k
  rw [← block k]
  exact recurrence83 hv sum rows sq k

#print axioms cycleRec83
#print axioms refinedRec83
end E552.PowerTrace
