import Interface

namespace E552

/-! Each component of the defect graph can be indexed by an integer walk.
A first positive return to the starting vertex yields a simple cycle. -/

private theorem pair_of_two {xs : List Nat} (len : xs.length = 2) :
    ∃ a b, xs = [a, b] := by
  match xs with
  | [] | [_] | _ :: _ :: _ :: _ => simp at len
  | [a,b] => exact ⟨a,b,rfl⟩

private def other (D : Rows) (a b : Nat) := ((D b).erase a).headD 0

private theorem other_perm {D : Rows} {a b : Nat} (len : (D b).length = 2)
    (adj : a ∈ D b) : (D b).Perm [a, other D a b] := by
  obtain ⟨x, y, he⟩ := pair_of_two len
  unfold other
  rw [he] at adj ⊢
  simp only [List.mem_cons, List.not_mem_nil, or_false] at adj
  rcases adj with rfl | rfl
  · simp
  · by_cases e : x = a
    · simp [e]
    · simp [e]
      exact List.Perm.swap a x []

private def walkPair (D : Rows) (a b : Nat) : Nat → Nat × Nat
  | 0 => (a, b)
  | k+1 => let p := walkPair D a b k
           (p.2, other D p.1 p.2)

private def walk (D : Rows) (a b k : Nat) := (walkPair D a b k).2

private theorem walk_ok {N : Nat} {D : Rows} (d : Simple N D)
    (len : ∀ x, x < N → (D x).length = 2) {a b : Nat} (hb : b < N) (adj : a ∈ D b) :
    (∀ k, walk D a b k < N) ∧
    (∀ k, (D (walk D a b (k+1))).Perm [walk D a b k, walk D a b (k+2)]) := by
  have inv (k : Nat) : (walkPair D a b k).2 < N ∧
      (walkPair D a b k).1 ∈ D (walkPair D a b k).2 := by
    induction k with
    | zero => exact ⟨hb, adj⟩
    | succ k ih =>
      have nb := (other_perm (len _ ih.1) ih.2).mem_iff.mpr
        (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
      exact ⟨d.bound _ ih.1 _ nb, d.symm _ ih.1 _ nb⟩
  exact ⟨fun k => (inv k).1, fun k => other_perm (len _ (inv (k+1)).1) (inv (k+1)).2⟩

private theorem index_through {G : Rows} (h : Valid93 G) (x : Nat) (hx : x < 93) :
    ∃ v : Int → Nat, v 0 = x ∧ DefectIndex 93 G v := by
  obtain ⟨d, len, _⟩ := defect93 h.g h.u h.reg
  let D := defect 93 G
  obtain ⟨a, b, e⟩ := pair_of_two (len x hx)
  have ne : a ≠ b := by
    have nd := d.nodup x hx
    rw [e] at nd
    simpa using nd
  obtain ⟨lf, pf⟩ := walk_ok d len hx (show a ∈ D x by unfold D; rw [e]; simp)
  obtain ⟨lr, pr⟩ := walk_ok d len hx (show b ∈ D x by unfold D; rw [e]; simp)
  let v : Int → Nat := fun i =>
    if 0 ≤ i then walk D a x i.toNat else walk D b x (-i).toNat
  have vp (i : Int) (hi : 0 ≤ i) : v i = walk D a x i.toNat := if_pos hi
  have vn (i : Int) (hi : i ≤ 0) : v i = walk D b x (-i).toNat := by
    by_cases hz : 0 ≤ i
    · rw [show i = 0 by omega]
      rfl
    · exact if_neg hz
  refine ⟨v, rfl, ?_, ?_⟩
  · intro i
    by_cases hi : 0 ≤ i
    · rw [vp _ hi]
      exact lf _
    · rw [vn _ (by omega)]
      exact lr _
  · intro i
    by_cases hp : 0 < i
    · rw [vp _ (by omega), vp _ (by omega), vp _ (by omega),
          show i.toNat = (i - 1).toNat + 1 by omega,
          show (i + 1).toNat = (i - 1).toNat + 2 by omega]
      exact pf _
    by_cases hn : i < 0
    · rw [vn _ (by omega), vn _ (by omega), vn _ (by omega),
          show (-i).toNat = (-(i+1)).toNat + 1 by omega,
          show (-(i-1)).toNat = (-(i+1)).toNat + 2 by omega]
      exact (pr _).trans (List.Perm.swap _ _ [])
    have eh : D x = [a,b] := e
    rw [show i = 0 by omega]
    change (D x).Perm [other D b x, other D a x]
    simp [other, eh, ne]

private theorem least_return (P : Nat → Prop) (ex : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, m < n → ¬ P m := by
  obtain ⟨n, hn⟩ := ex
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases prior : ∃ m, m < n ∧ P m
    · obtain ⟨m, lt, hm⟩ := prior
      exact ih m lt hm
    · exact ⟨n,hn,fun m lt hm => prior ⟨m,lt,hm⟩⟩

private theorem no_repetition {w : Nat → Nat} {n : Nat}
    (sep : ∀ i j, i < j → j < n → w i ≠ w j) : ((List.range n).map w).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j _ hj lt
  rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_range]
  exact sep i j lt (by simpa using hj)

private theorem simple_period {G : Rows} (g : Simple 93 G) {v : Int → Nat}
    (idx : DefectIndex 93 G v) :
    ∃ n : Nat, 3 ≤ n ∧ (∀ t : Int, v (t+n) = v t) ∧
      ((List.range n).map (fun i : Nat => v i)).Nodup := by
  let P : Nat → Prop := fun m => 0 < m ∧ v m = v 0
  have sep (n : Nat) (early : ∀ m, m < n → ¬ P m) :
      ∀ i j : Nat, i < j → j < n → v i ≠ v j := by
    intro i j lt hj eq
    have trans := idx.shift_eq g _ _ (-(i : Int)) eq
    rw [show (i : Int) + -i = 0 by omega, show (j : Int) + -i = ↑(j - i) by omega] at trans
    exact early (j-i) (by omega) ⟨by omega, trans.symm⟩
  have ex : ∃ m, P m := by
    apply Classical.byContradiction
    intro none
    have nd := no_repetition (w := fun i : Nat => v i)
      (sep 94 fun m _ hm => none ⟨m,hm⟩)
    have small := nd.length_le_of_subset (l₂ := List.range 93) (by
      intro x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact List.mem_range.mpr (idx.bound _))
    simp at small
  obtain ⟨n, ⟨pos, eq⟩, early⟩ := least_return P ex
  refine ⟨n, ?_, ?_, no_repetition (w := fun i : Nat => v i) (sep n early)⟩
  · have notone : n ≠ 1 := by
      intro e
      have nb : v (0 + 1) ∈ defect 93 G (v 0) := (idx.around 0).mem_iff.mpr (by simp)
      rw [show (0 : Int) + 1 = n by omega, eq] at nb
      exact (defect_simple g).loopless _ (idx.bound _) nb
    have nottwo : n ≠ 2 := by
      intro e
      have nd := (idx.around 1).nodup_iff.mp ((defect_simple g).nodup _ (idx.bound _))
      rw [show (1 : Int) - 1 = 0 by omega, show (1 : Int) + 1 = n by omega, eq] at nd
      simp at nd
    omega
  · intro t
    simpa [Int.add_comm] using idx.shift_eq g _ _ t eq

private def ClosedUnder (D : Rows) (L : List Nat) : Prop :=
  ∀ x ∈ L, ∀ y ∈ D x, y ∈ L

private theorem cell_closed {G : Rows} {ν : Nat → Nat} {v : Nat → Int → Nat} {i : Nat}
    (idx : DefectIndex 93 G (v i)) (low : 3 ≤ ν i)
    (per : ∀ t : Int, v i (t + ν i) = v i t) :
    ClosedUnder (defect 93 G) (cell v ν i) := by
  intro x hx y hy
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
  have lt := List.mem_range.mp hk
  rw [(idx.around k).mem_iff] at hy
  apply List.mem_map.mpr
  rcases List.mem_cons.mp hy with rfl | hz
  · by_cases z : k = 0
    · refine ⟨ν i - 1, List.mem_range.mpr (by omega), ?_⟩
      rw [show (↑(ν i - 1) : Int) = (k : Int) - 1 + ν i by omega, per]
    · exact ⟨k - 1, List.mem_range.mpr (by omega), congrArg (v i) (by omega)⟩
  · rw [List.mem_singleton.mp hz]
    by_cases last : k + 1 = ν i
    · refine ⟨0, List.mem_range.mpr (by omega), ?_⟩
      rw [show (k : Int) + 1 = (↑(0 : Nat) : Int) + ν i by omega, per]
    · exact ⟨k + 1, List.mem_range.mpr (by omega), congrArg (v i) (by omega)⟩

private theorem cell_inside {G : Rows} {ν : Nat → Nat} {v : Nat → Int → Nat} {i : Nat}
    (idx : DefectIndex 93 G (v i)) (start : v i 0 = i)
    {L : List Nat} (cl : ClosedUnder (defect 93 G) L) (hi : i ∈ L) :
    cell v ν i ⊆ L := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
  clear hx hk
  induction k with
  | zero => simpa [start] using hi
  | succ k ih =>
    apply cl _ ih
    rw [(idx.around k).mem_iff, show (↑(k + 1) : Int) = k + 1 by omega]
    simp

/-! Remove one entire closed component at a time. Symmetry ensures that
the remaining vertices are closed under taking defect neighbors as well. -/
private theorem select_cells {D s : Rows} (d : Simple 93 D)
    (seed : ∀ i, i < 93 → i ∈ s i)
    (unique : ∀ i, i < 93 → (s i).Nodup)
    (closed : ∀ i, i < 93 → ClosedUnder D (s i))
    (inside : ∀ i, i < 93 → ∀ L, ClosedUnder D L → i ∈ L → s i ⊆ L)
    (L : List Nat) (bound : ∀ i ∈ L, i < 93) (nd : L.Nodup) (cl : ClosedUnder D L) :
    ∃ u : List Nat, u.Nodup ∧ u ⊆ L ∧ (u.flatMap s).Perm L := by
  generalize hm : L.length = m
  induction m using Nat.strongRecOn generalizing L with
  | ind m ih =>
    by_cases nil : L = []
    · exact ⟨[], List.nodup_nil, List.nil_subset _, by simp [nil]⟩
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil L nil
    have bx := bound x hx
    have sx := inside x bx L cl hx
    let p : Nat → Bool := fun y => decide (y ∈ s x)
    let rest := L.filter (fun y => !p y)
    have mem (y : Nat) : y ∈ rest ↔ y ∈ L ∧ y ∉ s x := by simp [rest, p]
    have small : rest.length < m := by
      rw [← hm]
      apply List.length_filter_lt_length_iff_exists.mpr
      exact ⟨x, hx, by simp [p, seed x bx]⟩
    have restClosed : ClosedUnder D rest := by
      intro y hy z hz
      obtain ⟨hyL, hyx⟩ := (mem y).mp hy
      refine (mem z).mpr ⟨cl y hyL z hz, ?_⟩
      exact fun hzx => hyx (closed x bx z hzx y (d.symm y (bound y hyL) z hz))
    obtain ⟨u, nu, sub, perm⟩ := ih _ small rest
      (fun y hy => bound _ ((mem y).mp hy).1)
      (nd.sublist List.filter_sublist) restClosed rfl
    have front : (s x).Perm (L.filter p) := by
      apply (List.perm_ext_iff_of_nodup (unique x bx) (nd.sublist List.filter_sublist)).mpr
      intro y
      simp only [List.mem_filter, p, decide_eq_true_eq]
      exact ⟨fun hy => ⟨sx hy, hy⟩, And.right⟩
    refine ⟨x :: u, List.nodup_cons.mpr ⟨?_, nu⟩, ?_, ?_⟩
    · exact fun hin => ((mem x).mp (sub hin)).2 (seed x bx)
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hu
      · exact hx
      · exact ((mem y).mp (sub hu)).1
    · rw [List.flatMap_cons]
      exact (front.append perm).trans (List.filter_append_perm p L)

/-- The defect graph of any potential 93-vertex counterexample is a
disjoint union of simply indexed cycles of lengths at least three. -/
theorem decompose93 {G : Rows} (h : Valid93 G) : ∃ u ν v, Cycles93 G u ν v := by
  have walks : ∀ i : Nat, ∃ f : Int → Nat, ∃ n : Nat, i < 93 →
      f 0 = i ∧ DefectIndex 93 G f ∧ 3 ≤ n ∧ (∀ t : Int, f (t+n) = f t) ∧
        ((List.range n).map (fun k : Nat => f k)).Nodup := by
    intro i
    by_cases hi : i < 93
    · obtain ⟨f, start, idx⟩ := index_through h i hi
      obtain ⟨n, per⟩ := simple_period h.g idx
      exact ⟨f, n, fun _ => ⟨start, idx, per⟩⟩
    · exact ⟨fun _ => i, 0, fun bad => False.elim (hi bad)⟩
  obtain ⟨v, hv⟩ := Classical.skolem.mp walks
  obtain ⟨ν, spec⟩ := Classical.skolem.mp hv
  have seed (i : Nat) (hi : i < 93) : i ∈ cell v ν i := by
    have low := (spec i hi).2.2.1
    exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), (spec i hi).1⟩
  have unique (i : Nat) (hi : i < 93) : (cell v ν i).Nodup := (spec i hi).2.2.2.2
  have closed (i : Nat) (hi : i < 93) : ClosedUnder (defect 93 G) (cell v ν i) :=
    cell_closed (spec i hi).2.1 (spec i hi).2.2.1 (spec i hi).2.2.2.1
  have inside (i : Nat) (hi : i < 93) (L : List Nat)
      (cl : ClosedUnder (defect 93 G) L) (il : i ∈ L) : cell v ν i ⊆ L :=
    cell_inside (spec i hi).2.1 (spec i hi).1 cl il
  have d := defect_simple h.g
  obtain ⟨u, nd, sub, cov⟩ := select_cells d seed unique closed inside (List.range 93)
    (fun _ hx => List.mem_range.mp hx) List.nodup_range
    (fun x hx y hy => List.mem_range.mpr (d.bound x (List.mem_range.mp hx) y hy))
  have ok (i : Nat) (hi : i ∈ u) := spec i (List.mem_range.mp (sub hi))
  exact ⟨u, ν, v, nd, fun i hi => (ok i hi).2.2.1, fun i hi => (ok i hi).2.1,
    fun i hi => (ok i hi).2.2.2.1, cov⟩

end E552

#print axioms E552.decompose93
