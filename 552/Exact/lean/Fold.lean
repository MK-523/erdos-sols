import Frobenius

namespace E552.PowerTrace

/-- The row blocks indexed by v are grouped into classes indexed by u.
For a refined class i, the sum of all entries to the classes inside j
must be the corresponding entry of the coarse count matrix. -/
structure Folded (u v : W) (C D : Matrix) (π : Nat → Nat) : Prop where
  inside : ∀ i ∈ v, π i ∈ u
  three : ∀ j ∈ u, total v (fun b => if π b = j then 1 else 0) = 3
  one : ∀ i ∈ v, ∀ j ∈ u,
    total v (fun b => if π b = j then D i b else 0) = C (π i) j

private theorem pickOne {i : Nat} {u : W} (hu : u.Nodup) (hi : i ∈ u) (a : Nat → Nat) :
    total u (fun j => if i = j then a j else 0) = a i := by
  induction u with
  | nil => simp at hi
  | cons x u ih =>
    obtain ⟨nf, nd⟩ := List.nodup_cons.mp hu
    change (if i = x then a x else 0) + total u (fun j => if i = j then a j else 0) = a i
    by_cases e : i = x
    · subst x
      have z : total u (fun j => if i = j then a j else 0) = 0 := by
        rw [← total_zero u]
        apply total_congr
        intro j hj
        have ne : i ≠ j := fun h => nf (h.symm ▸ hj)
        rw [if_neg ne,total_zero]
      simp [z]
    · rw [if_neg e,Nat.zero_add]
      exact ih nd ((List.mem_cons.mp hi).resolve_left e)

private theorem distribute {u v : W} {π : Nat → Nat} (hu : u.Nodup)
    (inU : ∀ i ∈ v, π i ∈ u) (g : Nat → Nat) (f : Nat → Nat) :
    total v (fun x => g x * f (π x)) =
      total u (fun j => total v (fun x => if π x = j then g x else 0) * f j) := by
  have e : total v (fun x => g x * f (π x)) =
      total v (fun x => total u (fun j => (if π x = j then g x else 0) * f j)) := by
    apply total_congr
    intro x hx
    have p := pickOne hu (inU x hx) (fun j => g x * f j)
    rw [← p]
    apply total_congr
    intro j _
    by_cases h : π x = j <;> simp [h]
  rw [e,exchange]
  apply total_congr
  intro j _
  simp only [Nat.mul_comm _ (f j),total_mul]

def blockIndicator (π : Nat → Nat) : Matrix := fun i j => if π i = π j then 1 else 0

/-- The same folding identity persists for walks of any length. -/
theorem Folded.walks {u v : W} {C D : Matrix} {π : Nat → Nat}
    (h : Folded u v C D π) (hu : u.Nodup) (hv : v.Nodup)
    (k : Nat) (a : Nat) (ha : a ∈ v) (j : Nat) (hj : j ∈ u) :
    total v (fun b => if π b = j then power v D k a b else 0) = power u C k (π a) j := by
  induction k generalizing a with
  | zero =>
    have e := pickOne hv ha (fun b => if π b = j then 1 else 0)
    rw [power,power]
    refine Eq.trans ?_ e
    apply total_congr
    intro b _
    split <;> split <;> simp_all
  | succ k ih =>
    cases k with
    | zero => exact h.one a ha j hj
    | succ k =>
      have eq : total v (fun b => if π b = j then power v D (k+2) a b else 0) =
          total v (fun b => total v (fun x => D a x * (if π b = j then power v D (k+1) x b else 0))) := by
        apply total_congr
        intro b _
        by_cases t : π b = j
        · simpa only [if_pos t] using (show power v D (k+2) a b =
            total v (fun x => D a x * power v D (k+1) x b) from rfl)
        · simp [t]
      rw [eq, exchange]
      have ev : total v (fun x => total v (fun b => D a x * (if π b = j then power v D (k+1) x b else 0))) =
          total v (fun x => D a x * power u C (k+1) (π x) j) := by
        apply total_congr
        intro x hx
        rw [total_mul,ih x hx]
      rw [ev, distribute hu h.inside (D a) (fun z => power u C (k+1) z j)]
      change _ = total u (fun z => C (π a) z * power u C (k+1) z j)
      apply total_congr
      intro x hx
      rw [h.one a ha x hx]

theorem Folded.blockTrace {u v : W} {C D : Matrix} {π : Nat → Nat}
    (h : Folded u v C D π) (hu : u.Nodup) (hv : v.Nodup) (k : Nat) :
    tr v (fun i j => total v (fun b => power v D k i b * blockIndicator π b j)) =
      3 * traces u C k := by
  have e : tr v (fun i j => total v (fun b => power v D k i b * blockIndicator π b j)) =
      total v (fun x => 1 * power u C k (π x) (π x)) := by
    apply total_congr
    intro i hi
    rw [Nat.one_mul, ← h.walks hu hv k i hi (π i) (h.inside i hi)]
    apply total_congr
    intro j _
    by_cases t : π j = π i <;> simp [blockIndicator,t]
  rw [e, distribute hu h.inside (fun _ => 1) (fun i => power u C k i i)]
  unfold traces tr
  rw [← total_mul]
  apply total_congr
  intro j hj
  rw [h.three j hj]

end E552.PowerTrace
#print axioms E552.PowerTrace.Folded.blockTrace

