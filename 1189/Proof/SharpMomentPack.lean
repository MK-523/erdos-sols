import SharpMomentFirst

/-! # Medium assignment positions and multiplicities -/
noncomputable section
namespace E1189.SharpMoment
open Finset
open scoped Classical
set_option maxHeartbeats 1700000
variable {Q L P : Type} [DecidableEq Q] [Fintype Q]
variable {D N r : ℕ}
variable {W : Q → Type} [∀ q, Fintype (W q)]
namespace Test
variable (T : Test Q L W)

def atom (n : Q → ℕ) (q : Q) : ℚ := 1 / n q

/-- Each position is copied once per tuple of primes in its medium groups.
Bounding that number by x gives the uniform deletion margin. -/
structure Pack (n : Q → ℕ) (m : ℕ) (x : ℚ) where
  pos : L → Fin m
  sets : Fin m → Finset Q
  size : ∀ q, 0 < n q
  support : ∀ i ∈ T.labels, T.supp i = sets (pos i)
  copies : ∀ j, (T.labels.filter fun i => pos i = j).card ≤ ∏ q ∈ sets j, n q
  bound : ∀ j, ((∏ q ∈ sets j, n q) : ℕ) ≤ x

variable {T : Test Q L W} {n : Q → ℕ} {m : ℕ} {x : ℚ}
variable {f : ∀ q, W q → ℚ}

omit [DecidableEq Q] [Fintype Q] [∀ q, Fintype (W q)] in
theorem atom_nn (n : Q → ℕ) (q : Q) : 0 ≤ atom n q :=
  div_nonneg zero_le_one (Nat.cast_nonneg _)

omit [DecidableEq Q] [Fintype Q] [∀ q, Fintype (W q)] in
theorem price_atom (n : Q → ℕ) (S : Finset Q) :
    price (atom n) S = 1 / ((∏ q ∈ S, n q : ℕ) : ℚ) := by
  simp [price,atom]

omit [DecidableEq Q] [Fintype Q] [∀ q, Fintype (W q)] in
theorem Pack.total (A : T.Pack n m x) :
    (∑ i ∈ T.labels, price (atom n) (T.supp i)) ≤ m := by
  rw [← sum_fiberwise T.labels A.pos]
  calc
    _ ≤ ∑ _j : Fin m, (1:ℚ) := by
      apply sum_le_sum
      intro j _
      have pos := Nat.cast_pos (α:=ℚ) |>.mpr
        (show 0 < ∏ q ∈ A.sets j, n q from prod_pos (fun q _ => A.size q))
      have eq (i : L) (hi : i ∈ T.labels.filter fun i => A.pos i = j) :
          price (atom n) (T.supp i) = 1 / ((∏ q ∈ A.sets j, n q : ℕ) : ℚ) := by
        obtain ⟨mem,hj⟩ := mem_filter.mp hi
        rw [A.support _ mem,hj,price_atom]
      rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
      apply (div_le_iff₀ pos).mpr
      rw [one_mul]
      exact Nat.cast_le.mpr (A.copies j)
    _ = _ := by simp

omit [DecidableEq Q] [Fintype Q] [∀ q, Fintype (W q)] in
theorem Pack.big (A : T.Pack n m x) {i : L} (hi : i ∈ T.labels) :
    1/x ≤ price (atom n) (T.supp i) := by
  rw [A.support i hi,price_atom]
  have pos := Nat.cast_pos (α:=ℚ) |>.mpr (show 0 < ∏ q ∈ A.sets (A.pos i), n q from prod_pos fun q _ => A.size q)
  apply (div_le_div_iff₀ (pos.trans_le (A.bound _)) pos).mpr
  simpa using A.bound (A.pos i)

theorem Pack.first (A : T.Pack n m x) (live : Finset L)
    (hf : ∀ q v, 0 ≤ f q v) (norm : ∀ q, ∑ v, f q v = 1)
    (h : ∀ i ∈ T.labels, ∀ q ∈ T.supp i, (∑ v, f q v * T.mark i q v) ≤ atom n q) :
    (∑ w, wt f w * T.active live w) ≤ m :=
  (T.first hf norm (atom_nn n) live h).trans A.total

theorem Pack.deficit (A : T.Pack n m x) (live : Finset L)
    (hf : ∀ q v, 0 ≤ f q v) (norm : ∀ q, ∑ v, f q v = 1)
    (h : ∀ i ∈ T.labels, ∀ q ∈ T.supp i, (∑ v, f q v * T.mark i q v) ≤ atom n q)
    {i : L} (hi : i ∈ T.labels)
    (loss : i ∉ live ∨ ∃ j ∈ T.supp i, (∑ v, f j v * T.mark i j v) ≤ 3/4 * atom n j) :
    (∑ w, wt f w * T.active live w) + 1/(4*x) ≤ m :=
  (T.deficit hf norm (atom_nn n) live h hi (A.big hi) loss).trans A.total

#print axioms Pack.first
#print axioms Pack.deficit
end Test
end E1189.SharpMoment
