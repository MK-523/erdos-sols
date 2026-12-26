import Base

namespace E552

/-! A two-step count and the handshaking lemma for the list-based graph model. -/

private theorem length_of_subset {xs ys : List Nat} (hxs : xs.Nodup)
    (hys : ys.Nodup) (h : ∀ x ∈ xs, x ∈ ys) :
    (ys.filter (fun x => decide (x ∈ xs))).length = xs.length := by
  have nd : (ys.filter (fun x => decide (x ∈ xs))).Nodup :=
    List.Nodup.sublist List.filter_sublist hys
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup nd hxs).mpr
  intro x
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun hx => hx.2, fun hx => ⟨h x hx, hx⟩⟩

private theorem bound_nodup {N : Nat} {xs : List Nat}
    (nd : xs.Nodup) (h : ∀ x ∈ xs, x < N) : xs.length ≤ N := by
  have sub : ∀ x ∈ xs, x ∈ List.range N :=
    fun x hx => List.mem_range.mpr (h x hx)
  rw [← length_of_subset nd List.nodup_range sub]
  exact Nat.le_trans (List.Sublist.length_le List.filter_sublist) (Nat.le_of_eq List.length_range)

/-- For a fixed start x the branches through different neighbors are disjoint
after the return to x is removed. -/
theorem branches {N n : Nat} {G : Rows} (g : Avoid N n G)
    (x : Nat) (hx : x < N) (ys : List Nat) (nd : ys.Nodup)
    (sub : ∀ y ∈ ys, y ∈ G x) :
    (ys.flatMap (fun y => (G y).erase x)).Nodup := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nd
    have hy := sub y (List.mem_cons.mpr (.inl rfl))
    have tail : ∀ z ∈ ys, z ∈ G x :=
      fun z hz => sub z (List.mem_cons.mpr (.inr hz))
    have hyN := g.bound x hx y hy
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨(g.nodup y hyN).erase x, ih rest tail, ?_⟩
    intro a ha b hb hab
    subst b
    obtain ⟨z, hz, haz⟩ := List.mem_flatMap.mp hb
    have hzN := g.bound x hx z (tail z hz)
    have hay : a ∈ G y := List.mem_of_mem_erase ha
    have haN := g.bound y hyN a hay
    have hxa : x ≠ a := by
      intro h
      subst a
      exact (g.nodup y hyN).not_mem_erase ha
    have eq := g.unique x hx a haN hxa y hy (g.symm y hyN a hay)
      z (tail z hz) (g.symm z hzN a (List.mem_of_mem_erase haz))
    exact fresh (eq.symm ▸ hz)

private theorem branch_length {N n d : Nat} {G : Rows} (g : Avoid N n G)
    (hN : N = n + d) (x : Nat) (hx : x < N) (ys : List Nat)
    (sub : ∀ y ∈ ys, y ∈ G x) :
    ys.length * (d - 1) ≤ (ys.flatMap (fun y => (G y).erase x)).length := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    have hy := sub y (List.mem_cons.mpr (.inl rfl))
    have high := g.high y (g.bound x hx y hy)
    have tail := ih (fun z hz => sub z (List.mem_cons.mpr (.inr hz)))
    rw [List.length_cons, Nat.succ_mul, List.flatMap_cons, List.length_append,
      List.length_erase_of_mem (g.symm x hx y hy)]
    omega

theorem twoStep {N n d : Nat} {G : Rows} (g : Avoid N n G)
    (hN : N = n + d) (x : Nat) (hx : x < N) :
    (G x).length * (d - 1) + 1 ≤ N := by
  let v := (G x).flatMap (fun y => (G y).erase x)
  have nd : (x :: v).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, branches g x hx (G x) (g.nodup x hx) (fun _ h => h)⟩
    intro h
    obtain ⟨y, hy, hxy⟩ := List.mem_flatMap.mp h
    exact (g.nodup y (g.bound x hx y hy)).not_mem_erase hxy
  have bnd : ∀ z ∈ x :: v, z < N := by
    intro z hz
    rcases List.mem_cons.mp hz with h | h
    · exact h.symm ▸ hx
    · obtain ⟨y, hy, hzy⟩ := List.mem_flatMap.mp h
      exact g.bound y (g.bound x hx y hy) z (List.mem_of_mem_erase hzy)
  have len : (G x).length * (d - 1) ≤ v.length :=
    branch_length g hN x hx (G x) (fun _ h => h)
  exact Nat.le_trans (Nat.succ_le_succ len) (bound_nodup nd bnd)

/-- Count directed incidences from a list of rows to a list of columns. -/
private def hits (G : Rows) (x : Nat) (ys : List Nat) : Nat :=
  (ys.filter (fun y => decide (y ∈ G x))).length

private def total (G : Rows) (xs ys : List Nat) : Nat :=
  (xs.map (fun x => hits G x ys)).sum

private theorem total_cons (G : Rows) (x : Nat) (xs ys : List Nat) :
    total G (x :: xs) ys = hits G x ys + total G xs ys := by
  simp [total]

private theorem total_cons_right {N : Nat} {G : Rows} (g : Simple N G)
    (xs : List Nat) (y : Nat) (ys : List Nat) (hy : y < N)
    (bnd : ∀ x ∈ xs, x < N) :
    total G xs (y :: ys) = hits G y xs + total G xs ys := by
  induction xs with
  | nil => simp [hits, total]
  | cons x xs ih =>
    have hx := bnd x (List.mem_cons.mpr (.inl rfl))
    have tail := ih (fun z hz => bnd z (List.mem_cons.mpr (.inr hz)))
    have sym : y ∈ G x ↔ x ∈ G y := ⟨g.symm x hx y, g.symm y hy x⟩
    rw [total_cons, total_cons G x xs ys, tail]
    by_cases he : x ∈ G y
    · simp [hits, he, sym.mpr he]
      omega
    · simp [hits, he, mt sym.mp he]
      omega

private theorem total_even {N : Nat} {G : Rows} (g : Simple N G)
    (xs : List Nat) (bnd : ∀ x ∈ xs, x < N) :
    total G xs xs % 2 = 0 := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have hx := bnd x (List.mem_cons.mpr (.inl rfl))
    have bs : ∀ z ∈ xs, z < N :=
      fun z hz => bnd z (List.mem_cons.mpr (.inr hz))
    have tail := ih bs
    have noLoop : hits G x (x :: xs) = hits G x xs := by
      simp [hits, g.loopless x hx]
    rw [total_cons, noLoop, total_cons_right g xs x xs hx bs]
    omega

theorem evenOverlap {N : Nat} {G : Rows} (g : Simple N G)
    (xs : List Nat) (bnd : ∀ x ∈ xs, x < N) :
    (xs.map (fun x => (xs.filter (fun y => decide (y ∈ G x))).length)).sum % 2 = 0 := total_even g xs bnd

private theorem total_regular {N d : Nat} {G : Rows} (g : Simple N G)
    (reg : ∀ x, x < N → (G x).length = d)
    (xs : List Nat) (bnd : ∀ x ∈ xs, x < N) :
    total G xs (List.range N) = xs.length * d := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have hx := bnd x (List.mem_cons.mpr (.inl rfl))
    have tail := ih (fun z hz => bnd z (List.mem_cons.mpr (.inr hz)))
    have row : hits G x (List.range N) = d := by
      have sub : ∀ z ∈ G x, z ∈ List.range N :=
        fun z hz => List.mem_range.mpr (g.bound x hx z hz)
      exact (length_of_subset (g.nodup x hx) List.nodup_range sub).trans (reg x hx)
    rw [total_cons, row, tail, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem regular_even {N d : Nat} {G : Rows} (g : Simple N G)
    (reg : ∀ x, x < N → (G x).length = d) : (N * d) % 2 = 0 := by
  have bnd : ∀ x ∈ List.range N, x < N := fun _ h => List.mem_range.mp h
  have even := total_even g (List.range N) bnd
  rw [total_regular g reg (List.range N) bnd, List.length_range] at even
  exact even

/-- A C4-free graph of the indicated order and minimum degree must be
d-regular. Its degree sum cannot be odd. -/
theorem parityUpper {N n d : Nat} (hN : N = n + d) (hd : 1 ≤ d)
    (hsize : N ≤ (d + 1) * (d - 1)) (hodd : (N * d) % 2 = 1) :
    ¬ ExistsAvoid N n := by
  rintro ⟨G, g⟩
  have reg : ∀ x, x < N → (G x).length = d := by
    intro x hx
    have lower : d - 1 < (G x).length := by
      have high := g.high x hx
      exact Nat.lt_of_lt_of_le (Nat.sub_lt hd Nat.zero_lt_one) (by omega)
    have steps := twoStep g hN x hx
    have upper : (G x).length ≤ d := by
      by_cases h : (G x).length ≤ d
      · exact h
      · have le : (d + 1) * (d - 1) ≤ (G x).length * (d - 1) :=
          Nat.mul_le_mul_right (d - 1) (Nat.lt_of_not_ge h)
        exact False.elim (Nat.not_lt_of_ge (Nat.le_trans hsize le) steps)
    omega
  have even := regular_even g.toSimple reg
  omega

end E552

#print axioms E552.parityUpper
