import Interface

/-! Counting edges and length-two walks between parts of a partition. -/

namespace E552
open PowerTrace

variable {u : W} {s : Rows} {G : Rows} {C : Matrix}

namespace Partition93

theorem totalSize (p : Partition93 u s) :
    total u (fun i => (s i).length) = 93 := by
  unfold total
  rw [← List.length_flatMap, p.cover.length_eq, List.length_range]

theorem flatClean (p : Partition93 u s) : (u.flatMap s).Nodup :=
  p.cover.symm.nodup List.nodup_range

theorem clean (p : Partition93 u s) (i : Nat) (hi : i ∈ u) : (s i).Nodup :=
  (List.pairwise_flatMap.mp p.flatClean).1 i hi

theorem disjoint (p : Partition93 u s) {i j : Nat} (hi : i ∈ u) (hj : j ∈ u)
    {x : Nat} (hx : x ∈ s i) (hy : x ∈ s j) : i = j := by
  have sep := (List.pairwise_flatMap.mp p.flatClean).2
  let R := fun i j => x ∈ s i → x ∈ s j → i = j
  have h₁ : u.Pairwise R :=
    sep.imp fun h ha hb => False.elim (h x ha x hb rfl)
  have h₂ : u.Pairwise (flip R) :=
    sep.imp fun h hb ha => False.elim (h x ha x hb rfl)
  exact List.Pairwise.forall_of_forall_of_flip (fun _ _ _ _ => rfl) h₁ h₂ hi hj hx hy

theorem bounded (p : Partition93 u s) {i x : Nat} (hi : i ∈ u) (hx : x ∈ s i) :
    x < 93 :=
  List.mem_range.mp (p.cover.mem_iff.mp (List.mem_flatMap.mpr ⟨i, hi, hx⟩))

theorem locate (p : Partition93 u s) {x : Nat} (hx : x < 93) :
    ∃ i ∈ u, x ∈ s i :=
  List.mem_flatMap.mp (p.cover.mem_iff.mpr (List.mem_range.mpr hx))

theorem sumOverlap (_p : Partition93 u s) (t : List Nat) :
    total u (fun i => overlap (s i) t) = overlap (u.flatMap s) t := by
  clear _p
  induction u with
  | nil => rfl
  | cons i u ih =>
    change overlap (s i) t + total u (fun a => overlap (s a) t) = _
    rw [ih]
    simp only [overlap, List.flatMap_cons, List.filter_append, List.length_append]

end Partition93

/-- Counting indicators is the same as filtering the list. -/
theorem totalMembership (xs ys : W) :
    total xs (fun x => if x ∈ ys then 1 else 0) = overlap xs ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (if x ∈ ys then 1 else 0) + total xs (fun a => if a ∈ ys then 1 else 0) = _
    rw [ih]
    by_cases h : x ∈ ys
    · simp [overlap, h, Nat.add_comm]
    · simp [overlap, h]

private theorem totalConst93 (xs : W) (d : Nat) :
    total xs (fun _ => d) = xs.length * d := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    change d + total xs (fun _ => d) = _
    rw [ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- Sum a function constant on each part over the vertices in a set t. -/
theorem Partition93.distribute (p : Partition93 u s) (t : W) (nd : t.Nodup)
    (bnd : ∀ x ∈ t, x < 93) (f g : Nat → Nat)
    (same : ∀ i ∈ u, ∀ x ∈ s i, f x = g i) :
    total t f = total u (fun i => overlap (s i) t * g i) := by
  calc
    _ = total t (fun x => total u (fun i => (if x ∈ s i then 1 else 0) * g i)) := by
      apply total_congr
      intro x hx
      obtain ⟨i, hi, hxi⟩ := p.locate (bnd x hx)
      rw [same i hi x hxi, ← total_pick p.nd hi g]
      apply total_congr
      intro j hj
      by_cases e : j = i
      · subst j
        simp [hxi]
      · have miss : x ∉ s j := fun h => e (p.disjoint hj hi h hxi)
        simp [e, miss]
    _ = _ := by
      rw [exchange]
      apply total_congr
      intro i hi
      rw [total_mul_right, totalMembership, overlap_symm nd (p.clean i hi)]

/-- Count the same edges in the two directions, allowing the two lists
of vertices to intersect. -/
private theorem edgeSwap93 (g : Simple 93 G) (t v : W)
    (ht : ∀ x ∈ t, x < 93) (hv : ∀ y ∈ v, y < 93) :
    total t (fun x => overlap v (G x)) = total v (fun y => overlap t (G y)) := by
  simp only [← totalMembership]
  rw [exchange]
  apply total_congr
  intro y hy
  apply total_congr
  intro x hx
  have iff : y ∈ G x ↔ x ∈ G y := ⟨g.symm x (ht x hx) y, g.symm y (hv y hy) x⟩
  simp [iff]

/-- The row sum in the quotient is the degree of a vertex in the part. -/
theorem quotientRows (h : Valid93 G) (p : Partition93 u s) (c : Counts G u s C) :
    ∀ i ∈ u, total u (C i) = 10 := by
  intro i hi
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil (s i) (p.nonempty i hi)
  have hxN := p.bounded hi hx
  rw [← total_congr (c i hi x hx), p.sumOverlap, overlap_symm p.flatClean (h.g.nodup x hxN)]
  unfold overlap
  rw [List.filter_eq_self.mpr, h.reg x hxN]
  intro y hy
  exact decide_eq_true (p.cover.mem_iff.mpr (List.mem_range.mpr (h.g.bound x hxN y hy)))

/-- Weighted symmetry of the quotient matrix. -/
theorem quotientBalance (h : Valid93 G) (p : Partition93 u s) (c : Counts G u s C) :
    ∀ i ∈ u, ∀ j ∈ u, (s i).length * C i j = (s j).length * C j i := by
  intro i hi j hj
  rw [← totalConst93, ← totalConst93]
  calc
    _ = total (s i) (fun x => overlap (s j) (G x)) :=
      total_congr fun x hx => (c i hi x hx j hj).symm
    _ = total (s j) (fun y => overlap (s i) (G y)) :=
      edgeSwap93 h.g (s i) (s j) (fun _ hx => p.bounded hi hx) (fun _ hy => p.bounded hj hy)
    _ = _ := total_congr fun y hy => c j hj y hy i hi

/-- The two-step count in the quotient includes one return correction
when the starting and target parts coincide. -/
theorem quotientSquare (h : Valid93 G) (p : Partition93 u s) (c : Counts G u s C) :
    ∀ i ∈ u, ∀ x ∈ s i, ∀ j ∈ u, mul u C C i j + overlap (s j) (defect 93 G x) =
      (if i = j then 9 else 0) + (s j).length := by
  intro i hi x hx j hj
  have hxN := p.bounded hi hx
  have bnd := h.g.bound x hxN
  have col : ∀ y ∈ s j, y < 93 := fun _ hy => p.bounded hj hy
  have walks : mul u C C i j = total (s j) (fun y => overlap (G x) (G y)) := by
    rw [← edgeSwap93 h.g (G x) (s j) bnd col,
      p.distribute (G x) (h.g.nodup x hxN) bnd _ (fun a => C a j)
        (fun a ha z hz => c a ha z hz j hj)]
    apply total_congr
    intro a ha
    rw [c i hi x hx a ha]
  have bonus : total (s j) (fun y => if y = x then 9 else 0) =
      if i = j then 9 else 0 := by
    by_cases eq : i = j
    · subst j
      rw [if_pos rfl]
      exact total_pick (p.clean i hi) hx (fun _ => 9)
    · rw [if_neg eq]
      refine Eq.trans ?_ (total_zero (s j))
      apply total_congr
      intro y hy
      exact if_neg (fun e : y = x => eq (p.disjoint hi hj hx (e ▸ hy)))
  rw [walks, ← totalMembership (s j) (defect 93 G x), ← total_add]
  calc
    _ = total (s j) (fun y => (if y = x then 9 else 0) + 1) := by
      apply total_congr
      intro y hy
      rw [common_plus_defect h.g h.u h.reg x hxN y (col y hy)]
      by_cases eq : y = x <;> simp [eq]
    _ = _ := by rw [total_add, bonus, totalConst93, Nat.mul_one]

#print axioms quotientRows
#print axioms quotientBalance
#print axioms quotientSquare
end E552
