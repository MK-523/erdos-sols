import Base

namespace E552

/-- Count entries of the first list that occur in the second. -/
def overlap (xs ys : List Nat) : Nat :=
  (xs.filter fun x => decide (x ∈ ys)).length

/-- Join distinct vertices that have no common neighbor in G. -/
def defect (N : Nat) (G : Rows) : Rows := fun x =>
  (List.range N).filter fun y => decide (x ≠ y ∧ overlap (G x) (G y) = 0)

theorem mem_defect {N : Nat} {G : Rows} {x y : Nat} :
    y ∈ defect N G x ↔ y < N ∧ x ≠ y ∧ overlap (G x) (G y) = 0 := by
  simp [defect]

theorem overlap_zero {xs ys : List Nat} :
    overlap xs ys = 0 ↔ ∀ z ∈ xs, z ∉ ys := by
  simp [overlap, List.filter_eq_nil_iff]

theorem overlap_symm {xs ys : List Nat} (nx : xs.Nodup) (ny : ys.Nodup) :
    overlap xs ys = overlap ys xs := by
  unfold overlap
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (nx.sublist List.filter_sublist)
    (ny.sublist List.filter_sublist)).mpr
  intro z
  simp [and_comm]

theorem defect_simple {N : Nat} {G : Rows} (g : Simple N G) :
    Simple N (defect N G) := by
  constructor
  · intro x _
    exact List.nodup_range.sublist List.filter_sublist
  · intro x _ y h
    exact (mem_defect.mp h).1
  · intro x _ h
    exact (mem_defect.mp h).2.1 rfl
  · intro x hx y h
    obtain ⟨hy, ne, zero⟩ := mem_defect.mp h
    apply mem_defect.mpr
    rw [overlap_symm (g.nodup y hy) (g.nodup x hx)]
    exact ⟨hx, ne.symm, zero⟩

/-- At most one common neighbor off the diagonal. -/
theorem common_le_one {N : Nat} {G : Rows} (g : Simple N G)
    (u : UniqueCommon N G) (x : Nat) (hx : x < N)
    (y : Nat) (hy : y < N) (ne : x ≠ y) :
    overlap (G x) (G y) ≤ 1 := by
  let zs := (G x).filter fun z => decide (z ∈ G y)
  have mem (z : Nat) : z ∈ zs ↔ z ∈ G x ∧ z ∈ G y := by simp [zs]
  have nd : zs.Nodup := (g.nodup x hx).sublist List.filter_sublist
  change zs.length ≤ 1
  by_cases hz : zs = []
  · simp [hz]
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil zs hz
  have sub : zs ⊆ [a] := by
    intro b hb
    have eq := u x hx y hy ne b ((mem b).mp hb).1 ((mem b).mp hb).2
      a ((mem a).mp ha).1 ((mem a).mp ha).2
    exact List.mem_singleton.mpr eq
  exact nd.length_le_of_subset sub

/-- Entrywise version of the identity A² + D = J + (d−1)I. -/
theorem common_plus_defect {N d : Nat} {G : Rows} (g : Simple N G)
    (u : UniqueCommon N G) (reg : ∀ v, v < N → (G v).length = d)
    (x : Nat) (hx : x < N) (y : Nat) (hy : y < N) :
    overlap (G x) (G y) + (if y ∈ defect N G x then 1 else 0) =
      if y = x then d else 1 := by
  by_cases eq : y = x
  · subst y
    have self : overlap (G x) (G x) = (G x).length := by
      unfold overlap
      rw [List.filter_eq_self.mpr (fun z hz => decide_eq_true hz)]
    simp [self, reg x hx, (defect_simple g).loopless x hx]
  · have le := common_le_one g u x hx y hy (Ne.symm eq)
    have mem : y ∈ defect N G x ↔ overlap (G x) (G y) = 0 :=
      ⟨fun h => (mem_defect.mp h).2.2, fun h => mem_defect.mpr ⟨hy, Ne.symm eq, h⟩⟩
    by_cases zero : overlap (G x) (G y) = 0
    · simp [zero, mem.mpr zero, eq]
    · rw [if_neg (mt mem.mp zero), if_neg eq]
      omega

private def tally (xs : List Nat) (f : Nat → Nat) : Nat := (xs.map f).sum

private theorem tally_cons (x : Nat) (xs : List Nat) (f : Nat → Nat) :
    tally (x :: xs) f = f x + tally xs f := by simp [tally]

private theorem tally_congr {xs : List Nat} {f g : Nat → Nat}
    (h : ∀ x ∈ xs, f x = g x) : tally xs f = tally xs g := by
  unfold tally
  rw [List.map_congr_left h]

private theorem tally_add (xs : List Nat) (f g : Nat → Nat) :
    tally xs (fun x => f x + g x) = tally xs f + tally xs g := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih =>
    rw [tally_cons, tally_cons x xs f, tally_cons x xs g, ih]
    omega

private theorem tally_const (xs : List Nat) (d : Nat) :
    tally xs (fun _ => d) = xs.length * d := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih =>
    rw [tally_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem tally_swap (xs ys : List Nat) (f : Nat → Nat → Nat) :
    tally xs (fun x => tally ys (fun y => f x y)) =
      tally ys (fun y => tally xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    change 0 = tally ys (fun _ => 0)
    rw [tally_const, Nat.mul_zero]
  | cons x xs ih =>
    simp only [tally_cons]
    rw [ih, tally_add]

private theorem tally_mem (xs ys : List Nat) :
    tally xs (fun x => if x ∈ ys then 1 else 0) = overlap xs ys := by
  induction xs with
  | nil => simp [tally, overlap]
  | cons x xs ih =>
    rw [tally_cons, ih]
    by_cases h : x ∈ ys
    · simp [overlap, h, Nat.add_comm]
    · simp [overlap, h]

private theorem tally_diag {xs : List Nat} (nd : xs.Nodup) (x d : Nat) (hd : 1 ≤ d) :
    tally xs (fun y => if y = x then d else 1) =
    xs.length + (if x ∈ xs then d - 1 else 0) := by
  induction xs with
  | nil => simp [tally]
  | cons y ys ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nd
    rw [tally_cons, ih rest, List.length_cons]
    by_cases h : y = x
    · subst y
      simp [fresh]
      omega
    · simp [h, Ne.symm h]
      omega

/-- Sum the entrywise identity over any set of columns. -/
private theorem tally_defect {N d : Nat} {G : Rows} (g : Simple N G)
    (u : UniqueCommon N G) (reg : ∀ v, v < N → (G v).length = d)
    (hd : 1 ≤ d) (x : Nat) (hx : x < N)
    (ys : List Nat) (nd : ys.Nodup) (bnd : ∀ y ∈ ys, y < N) :
    tally ys (fun y => overlap (G x) (G y)) + overlap ys (defect N G x) =
      ys.length + (if x ∈ ys then d - 1 else 0) := by
  rw [← tally_mem, ← tally_add, ← tally_diag nd x d hd]
  exact tally_congr (fun y hy => common_plus_defect g u reg x hx y (bnd y hy))

private theorem range_overlap {N : Nat} {G : Rows} (g : Simple N G)
    (x : Nat) (hx : x < N) :
    overlap (List.range N) (G x) = (G x).length := by
  rw [overlap_symm List.nodup_range (g.nodup x hx)]
  unfold overlap
  rw [List.filter_eq_self.mpr
    (fun z hz => decide_eq_true (List.mem_range.mpr (g.bound x hx z hz)))]

/-- In a regular graph the number of two-step walks from a given vertex is d². -/
private theorem all_two_steps {N d : Nat} {G : Rows} (g : Simple N G)
    (reg : ∀ v, v < N → (G v).length = d) (x : Nat) (hx : x < N) :
    tally (List.range N) (fun y => overlap (G x) (G y)) = d * d := by
  simp only [← tally_mem]
  rw [tally_swap]
  have row (z : Nat) (hz : z ∈ G x) :
      tally (List.range N) (fun y => if z ∈ G y then 1 else 0) = d := by
    have hzN := g.bound x hx z hz
    rw [← reg z hzN, ← range_overlap g z hzN, ← tally_mem]
    apply tally_congr
    intro y hy
    have hyN := List.mem_range.mp hy
    have iff : z ∈ G y ↔ y ∈ G z :=
      ⟨g.symm y hyN z, g.symm z hzN y⟩
    simp [iff]
  rw [tally_congr row, tally_const, reg x hx]

theorem defect_degree {N d : Nat} {G : Rows} (g : Simple N G)
    (u : UniqueCommon N G) (reg : ∀ v, v < N → (G v).length = d)
    (hd : 1 ≤ d) (x : Nat) (hx : x < N) :
    d * d + (defect N G x).length = N + (d - 1) := by
  have eq := tally_defect g u reg hd x hx (List.range N) List.nodup_range
    (fun _ hy => List.mem_range.mp hy)
  rw [all_two_steps g reg x hx, range_overlap (defect_simple g) x hx,
      List.length_range, if_pos (List.mem_range.mpr hx)] at eq
  exact eq

/-- Count the three-step walks from x to y in the reverse direction. -/
private theorem reverse_three_steps {N : Nat} {G : Rows} (g : Simple N G)
    (x : Nat) (hx : x < N) (y : Nat) (hy : y < N) :
    tally (G y) (fun z => overlap (G x) (G z)) =
    tally (G x) (fun w => overlap (G y) (G w)) := by
  simp only [← tally_mem]
  rw [tally_swap]
  apply tally_congr
  intro w hw
  apply tally_congr
  intro z hz
  have iff : w ∈ G z ↔ z ∈ G w :=
    ⟨g.symm z (g.bound y hy z hz) w, g.symm w (g.bound x hx w hw) z⟩
  simp [iff]

/-- The (x,y) entries of A D and D A agree. -/
theorem defect_commutes {N d : Nat} {G : Rows} (g : Simple N G)
    (u : UniqueCommon N G) (reg : ∀ v, v < N → (G v).length = d)
    (hd : 1 ≤ d) (x : Nat) (hx : x < N) (y : Nat) (hy : y < N) :
    overlap (G x) (defect N G y) = overlap (defect N G x) (G y) := by
  have left := tally_defect g u reg hd y hy (G x) (g.nodup x hx) (g.bound x hx)
  have right := tally_defect g u reg hd x hx (G y) (g.nodup y hy) (g.bound y hy)
  have iff : x ∈ G y ↔ y ∈ G x := ⟨g.symm y hy x, g.symm x hx y⟩
  rw [reg x hx] at left
  rw [reg y hy, reverse_three_steps g x hx y hy,
      overlap_symm (g.nodup y hy) ((defect_simple g).nodup x hx)] at right
  simp only [iff] at right
  omega

theorem defect93 {G : Rows} (g : Simple 93 G) (u : UniqueCommon 93 G)
    (reg : ∀ x, x < 93 → (G x).length = 10) :
    Simple 93 (defect 93 G) ∧
    (∀ x, x < 93 → (defect 93 G x).length = 2) ∧
    (∀ x, x < 93 → ∀ y, y < 93 →
      overlap (G x) (defect 93 G y) = overlap (defect 93 G x) (G y)) := by
  refine ⟨defect_simple g, ?_, defect_commutes g u reg (by decide)⟩
  intro x hx
  have eq := defect_degree g u reg (by decide) x hx
  omega

end E552

#print axioms E552.defect93
