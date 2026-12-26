import Std

namespace S475

private theorem bandPermSum {U V : List Int} (p : U.Perm V) : U.sum = V.sum := by
  induction p with
  | nil => rfl
  | cons x _ ih => rw [List.sum_cons, List.sum_cons, ih]
  | swap x y l =>
    simp only [List.sum_cons]
    omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem bandTailSign (s z : Int) (V : List Int)
    (h : ∀ x ∈ V, (z ≤ s → x ≤ 0) ∧ (s < z → 0 ≤ x)) :
    (z ≤ s → V.sum ≤ 0) ∧ (s < z → 0 ≤ V.sum) := by
  induction V with
  | nil => simp
  | cons x V ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    rw [List.sum_cons]
    omega

/-- If no step fits, every step overshoots the same boundary.
The prescribed destination then lies outside the band. -/
private theorem bandNext (m s z x : Int) (V : List Int)
    (labels : ∀ a ∈ x :: V, -m-s ≤ a ∧ a ≤ m)
    (start : -m ≤ z ∧ z ≤ m+s)
    (dest : -m ≤ z + (x :: V).sum ∧ z + (x :: V).sum ≤ m+s) :
    ∃ a ∈ x :: V, -m ≤ z+a ∧ z+a ≤ m+s := by
  apply Classical.byContradiction
  intro noneFit
  have bad (a : Int) (ha : a ∈ x :: V) : ¬ (-m ≤ z+a ∧ z+a ≤ m+s) :=
    fun h => noneFit ⟨a, ha, h⟩
  have tail := bandTailSign s z V (by
    intro a ha
    have mem : a ∈ x :: V := List.mem_cons_of_mem _ ha
    have bounds := labels a mem
    have outside := bad a mem
    omega)
  have bounds := labels x List.mem_cons_self
  have outside := bad x List.mem_cons_self
  rw [List.sum_cons] at dest
  omega

/-- Order a list between prescribed endpoints while keeping all its heights
in the band. Labels may repeat and may be zero. -/
theorem band (m s z : Int) (U : List Int) (hs : 0 ≤ s)
    (labels : ∀ a ∈ U, -m-s ≤ a ∧ a ≤ m)
    (start : -m ≤ z ∧ z ≤ m+s)
    (dest : -m ≤ z + U.sum ∧ z + U.sum ≤ m+s) :
    ∃ w : List Int, w.Perm U ∧ ∀ a ∈ w.scanl (· + ·) z, -m ≤ a ∧ a ≤ m+s := by
  -- The argument works for either sign of s.
  have _ := hs
  induction n : U.length generalizing U z with
  | zero =>
    have empty := List.length_eq_zero_iff.mp n
    subst U
    exact ⟨[], .nil, by simpa using start⟩
  | succ k ih =>
    obtain ⟨a, ha, fit⟩ : ∃ a ∈ U, -m ≤ z+a ∧ z+a ≤ m+s := by
      cases U with
      | nil => simp at n
      | cons x V => exact bandNext m s z x V labels start dest
    have move := List.perm_cons_erase ha
    have sum := bandPermSum move
    rw [List.sum_cons] at sum
    have len : (U.erase a).length = k := by
      rw [List.length_erase_of_mem ha, n]
      simp
    obtain ⟨w, pw, safe⟩ := ih (z+a) (U.erase a)
      (fun b hb => labels b (List.mem_of_mem_erase hb)) fit (by omega) len
    refine ⟨a :: w, (pw.cons a).trans move.symm, ?_⟩
    intro b hb
    rw [List.scanl_cons, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact start
    · exact safe b hb

end S475
