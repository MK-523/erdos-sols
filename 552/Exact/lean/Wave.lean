import Base

/-!
Rectangular blocks indexed by positions on two cycles.
Indices run over the natural numbers and are periodic in both arguments.
All uses of the wave equation are forward shifts.
-/
namespace E552

/-- Commutation with the two cycle adjacencies. -/
def Wave (F : Nat → Nat → Nat) : Prop :=
  ∀ i j, F (i + 2) (j + 1) + F i (j + 1) = F (i + 1) j + F (i + 1) (j + 2)

structure WaveBlock (m n : Nat) (F : Nat → Nat → Nat) : Prop where
  posRow : 0 < m
  posCol : 0 < n
  row : ∀ i j, F (i + m) j = F i j
  col : ∀ i j, F i (j + n) = F i j
  wave : Wave F

/-- A rectangle of ones must repeat either a row or a column. -/
def NoRectangle (m n : Nat) (F : Nat → Nat → Nat) : Prop :=
  ∀ i k j l, F i j = 1 → F i l = 1 → F k j = 1 → F k l = 1 →
    i % m = k % m ∨ j % n = l % n

/-- Adjacency rows with at most one common neighbor induce the
rectangle exclusion on any two cycles indexed injectively modulo their lengths. -/
theorem NoRectangle.ofUniqueCommon {N m n : Nat} {G : Rows} {x y : Nat → Nat}
    (u : UniqueCommon N G) (bound : ∀ i, x i < N)
    (row : ∀ i k, x i = x k → i % m = k % m)
    (col : ∀ j l, y j = y l → j % n = l % n) :
    NoRectangle m n (fun i j => if y j ∈ G (x i) then 1 else 0) := by
  intro i k j l a b c d
  simp only [ite_eq_left_iff, Nat.zero_ne_one, imp_false, Decidable.not_not] at a b c d
  by_cases h : x i = x k
  · exact Or.inl (row i k h)
  · exact Or.inr (col j l (u _ (bound i) _ (bound k) h _ a c _ b d))

namespace WaveBlock

variable {m n : Nat} {F : Nat → Nat → Nat}

theorem transpose (b : WaveBlock m n F) : WaveBlock n m (fun j i => F i j) := by
  refine ⟨b.posCol, b.posRow, fun j i => b.col i j, fun j i => b.row i j, ?_⟩
  intro j i
  dsimp
  have := b.wave i j
  omega

/-- A sequence with constant successive differences returning to its start
after a positive number of steps has zero first difference. -/
private theorem affine (g : Nat → Nat) (hn : 0 < n) (ret : g n = g 0)
    (step : ∀ k, g (k + 2) + g k = g (k + 1) + g (k + 1)) : g 1 = g 0 := by
  have diff (k : Nat) : g (k + 1) + g 0 = g k + g 1 := by
    induction k with
    | zero => exact Nat.add_comm (g 1) (g 0)
    | succ k ih =>
      change g (k + 2) + g 0 = g (k + 1) + g 1
      have := step k
      omega
  have slope (k : Nat) : g k + k * g 0 = g 0 + k * g 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, Nat.succ_mul]
      have := diff k
      omega
  have eq := slope n
  rw [ret] at eq
  exact Nat.mul_left_cancel hn (Nat.add_left_cancel eq.symm)

private theorem repeatPeriod {f : Nat → Nat} (p : ∀ i, f (i + n) = f i) (i k : Nat) :
    f (i + k * n) = f i := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, p, ih]

/-- The forward diagonal difference propagates along the other diagonal. -/
private def delta (F : Nat → Nat → Nat) (i j : Nat) : Int :=
  (F (i + 1) (j + 1) : Int) - F i j

private theorem propagation (h : Wave F) (i j : Nat) :
    delta F (i + 1) j = delta F i (j + 1) := by
  unfold delta
  rw [Nat.add_assoc i 1 1, Nat.add_assoc j 1 1, show (1 : Nat) + 1 = 2 by rfl]
  have := h i j
  omega

/-- The row period is also a column period. -/
theorem extraCol (b : WaveBlock m n F) (i j : Nat) : F i (j + m) = F i j := by
  have transport (x y k : Nat) : delta F (x + k) y = delta F x (y + k) := by
    induction k generalizing y with
    | zero => rfl
    | succ k ih =>
      rw [← Nat.add_assoc, propagation b.wave, ih, show y + 1 + k = y + (k + 1) by omega]
  have same (x y : Nat) : delta F x (y + m) = delta F x y := by
    rw [← transport]
    unfold delta
    rw [show x + m + 1 = x + 1 + m by omega, b.row, b.row]
  let H (x y : Nat) : Int := (F x (y + m) : Int) - F x y
  have diagonal (x y : Nat) : H (x + 1) (y + 1) = H x y := by
    have eq := same x y
    unfold delta at eq
    rw [show y + m + 1 = y + 1 + m by omega] at eq
    unfold H
    omega
  have iter (x y k : Nat) : H (x + k) (y + k) = H x y := by
    induction k with
    | zero => rfl
    | succ k ih => rw [← Nat.add_assoc, ← Nat.add_assoc, diagonal, ih]
  have second (y : Nat) : F i (y + m + m) + F i y = F i (y + m) + F i (y + m) := by
    have eq := iter i y m
    unfold H at eq
    rw [b.row, b.row] at eq
    omega
  have ret : F i (j + n * m) = F i (j + 0 * m) := by
    rw [Nat.mul_comm n m, repeatPeriod (b.col i), Nat.zero_mul, Nat.add_zero]
  have calcStep (k : Nat) :
      F i (j + (k + 2) * m) + F i (j + k * m) =
      F i (j + (k + 1) * m) + F i (j + (k + 1) * m) := by
    rw [Nat.add_mul, Nat.two_mul, Nat.succ_mul, ← Nat.add_assoc, ← Nat.add_assoc,
        ← Nat.add_assoc]
    exact second _
  simpa using affine (fun k => F i (j + k * m)) b.posCol ret calcStep

/-- The column period is also a row period. -/
theorem extraRow (b : WaveBlock m n F) (i j : Nat) : F (i + n) j = F i j :=
  b.transpose.extraCol j i

private theorem periodDvd {a d r : Nat} (h : a % d = (a + r) % d) : d ∣ r := by
  obtain ⟨k, l, eq⟩ := Nat.mod_eq_mod_iff.mp h
  rw [Nat.add_assoc] at eq
  have e := Nat.add_left_cancel eq
  apply (Nat.dvd_add_iff_left (Nat.dvd_mul_left d l)).mpr
  rw [← e]
  exact Nat.dvd_mul_left _ _

/-- An edge between two cycles forces their lengths to be comparable by divisibility. -/
theorem comparable (b : WaveBlock m n F) (free : NoRectangle m n F)
    (linked : ∃ i j, F i j = 1) : m ∣ n ∨ n ∣ m := by
  obtain ⟨i, j, h⟩ := linked
  have col := (b.extraCol i j).trans h
  have row := (b.extraRow i j).trans h
  have both := (b.extraRow i (j + m)).trans col
  exact (free i (i + n) j (j + m) h col row both).imp periodDvd periodDvd

/-- A vertex on the longer cycle has at most one neighbor on the shorter one. -/
theorem shorterUnique (b : WaveBlock m n F) (free : NoRectangle m n F)
    (lt : n < m) {i j k : Nat} (hj : F i j = 1) (hk : F i k = 1) :
    j % n = k % n := by
  rcases free i (i + n) j k hj hk ((b.extraRow i j).trans hj)
    ((b.extraRow i k).trans hk) with h | h
  · exact False.elim ((Nat.not_le.mpr lt) (Nat.le_of_dvd b.posCol (periodDvd h)))
  · exact h

/-- Sum over q columns at spacing d, starting at position j. -/
def classSum (F : Nat → Nat → Nat) (d q i j : Nat) : Nat :=
  ((List.range q).map fun t => F i (j + t * d)).sum

private theorem classSum_succ (d q i j : Nat) :
    classSum F d (q + 1) i j = classSum F d q i j + F i (j + q * d) := by
  simp [classSum, List.range_succ]

private theorem shift_classSum (d q i j : Nat) :
    classSum F d q i (j + d) + F i j = classSum F d q i j + F i (j + q * d) := by
  induction q with
  | zero => simp [classSum]
  | succ q ih =>
    rw [classSum_succ, classSum_succ, Nat.succ_mul,
      show j + d + q * d = j + (q * d + d) by omega]
    omega

private theorem sumWave (h : Wave F) (d q : Nat) : Wave (classSum F d q) := by
  intro i j
  induction q with
  | zero => simp [classSum]
  | succ q ih =>
    simp only [classSum_succ, show j + 1 + q * d = j + q * d + 1 by omega,
      show j + 2 + q * d = j + q * d + 2 by omega]
    have := h i (j + q * d)
    omega

/-- Summing over a column residue class gives another wave block, with
column period equal to the spacing. -/
theorem classBlock (b : WaveBlock m n F) {d q : Nat} (hd : 0 < d) (hn : n = q * d) :
    WaveBlock m d (classSum F d q) := by
  refine ⟨b.posRow, hd, ?_, ?_, sumWave b.wave d q⟩
  · intro i j
    simp only [classSum, b.row]
  · intro i j
    have e := shift_classSum (F := F) d q i j
    rw [← hn, b.col] at e
    exact Nat.add_right_cancel e

/-- Rows in the same residue class have equal counts into every fixed
column residue class, in particular when d = 3. -/
theorem classCounts (b : WaveBlock m n F) {d q i k : Nat} (hd : 0 < d)
    (hn : n = q * d) (same : i % d = k % d) (j : Nat) :
    classSum F d q i j = classSum F d q k j := by
  let g (x : Nat) := classSum F d q x j
  have p (x : Nat) : g (x + d) = g x := (b.classBlock hd hn).extraRow x j
  obtain ⟨r, s, e⟩ := Nat.mod_eq_mod_iff.mp same
  exact (repeatPeriod p i r).symm.trans ((congrArg g e).trans (repeatPeriod p k s))

/-- The total count into the target cycle is independent of the source position. -/
theorem rowSums (b : WaveBlock m n F) (i k : Nat) :
    ((List.range n).map (F i)).sum = ((List.range n).map (F k)).sum := by
  simpa [classSum] using b.classCounts (d := 1) (q := n)
    (by decide) (by simp) (i := i) (k := k) (by omega) 0

/-- In a diagonal block, a constant main diagonal and constant first
off-diagonal force all shifts to be constant. -/
theorem circulant (b : WaveBlock m m F) (diag : ∀ i, F i i = F 0 0)
    (next : ∀ i, F i (i + 1) = F 0 1) (i j : Nat) : F (i + 1) (j + 1) = F i j := by
  have offsets (h x : Nat) : delta F x (x + h) = 0 := by
    induction h using Nat.strongRecOn generalizing x with
    | ind h ih =>
      match h with
      | 0 =>
        unfold delta
        simp only [Nat.add_zero]
        rw [diag (x + 1), diag x]
        omega
      | 1 =>
        unfold delta
        rw [next (x + 1), next x]
        omega
      | h + 2 =>
        rw [show x + (h + 2) = x + 1 + h + 1 by omega, ← propagation b.wave]
        exact ih h (by omega) (x + 1)
  have le := Nat.le_mul_of_pos_right i b.posRow
  have step := offsets (j + i * m - i) i
  rw [show i + (j + i * m - i) = j + i * m by omega] at step
  unfold delta at step
  rw [show j + i * m + 1 = j + 1 + i * m by omega,
      repeatPeriod (b.col _), repeatPeriod (b.col _)] at step
  omega

/-- The refined diagonal entries agree for every residue, regardless of the spacing. -/
theorem diagonalClassSum (circ : ∀ i j, F (i + 1) (j + 1) = F i j) (d q i : Nat) :
    classSum F d q i i = classSum F d q 0 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    refine Eq.trans ?_ ih
    unfold classSum
    apply congrArg List.sum
    apply List.map_congr_left
    intro t _
    rw [show i.succ + t * d = i + t * d + 1 by omega, circ]

/-- The three target residue classes exhaust the row. -/
theorem splitThree (F : Nat → Nat → Nat) (q i : Nat) :
    classSum F 3 q i 0 + classSum F 3 q i 1 + classSum F 3 q i 2 =
    ((List.range (q * 3)).map (F i)).sum := by
  induction q with
  | zero => simp [classSum]
  | succ q ih =>
    rw [classSum_succ, classSum_succ, classSum_succ, Nat.succ_mul]
    simp only [List.range_succ, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      Nat.zero_add, Nat.add_comm 1 (q * 3), Nat.add_comm 2 (q * 3)]
    omega

/-- The trace contribution from this cycle after refinement is three
times a single refined count. That count is at most the original diagonal entry. -/
theorem refinedContribution (circ : ∀ i j, F (i + 1) (j + 1) = F i j) (q : Nat) :
    classSum F 3 q 0 0 + classSum F 3 q 1 1 + classSum F 3 q 2 2 =
      3 * classSum F 3 q 0 0 ∧
    classSum F 3 q 0 0 ≤ ((List.range (q * 3)).map (F 0)).sum := by
  rw [diagonalClassSum circ 3 q 1, diagonalClassSum circ 3 q 2]
  have := splitThree F q 0
  omega

private theorem twoShifts (symm : ∀ i j, F i j = F j i)
    (circ : ∀ i j, F (i + 1) (j + 1) = F i j) (free : NoRectangle m m F)
    {a b : Nat} (ha : a < m) (hb : b < m) (e : a ≠ b)
    (fa : F 0 a = 1) (fb : F 0 b = 1) : b = m - a := by
  have shift (u v : Nat) : F (u + v) v = F 0 u := by
    induction v with
    | zero => exact symm _ _
    | succ v ih => exact (circ (u + v) v).trans ih
  have e₁ : F (a + b) a = 1 := by rw [Nat.add_comm, shift, fb]
  have e₂ : F (a + b) b = 1 := (shift a b).trans fa
  rcases free 0 (a + b) a b fa fb e₁ e₂ with eq | eq
  · rw [Nat.zero_mod] at eq
    by_cases h : a + b < m
    · rw [Nat.mod_eq_of_lt h] at eq
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : a + b ≥ m), Nat.mod_eq_of_lt
        (by omega : a + b - m < m)] at eq
      omega
  · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at eq
    contradiction

/-- A symmetric circulant block with no rectangle has at most two shifts. -/
theorem shiftBound (symm : ∀ i j, F i j = F j i)
    (circ : ∀ i j, F (i + 1) (j + 1) = F i j) (free : NoRectangle m m F) :
    ((List.range m).filter fun j => decide (F 0 j = 1)).length ≤ 2 := by
  let shifts := (List.range m).filter fun j => decide (F 0 j = 1)
  have mem (a : Nat) : a ∈ shifts ↔ a < m ∧ F 0 a = 1 := by simp [shifts]
  have nd : shifts.Nodup := List.nodup_range.sublist List.filter_sublist
  change shifts.length ≤ 2
  by_cases h : shifts = []
  · rw [h]
    decide
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil shifts h
  have sub : shifts ⊆ [a, m - a] := by
    intro b hb
    obtain ⟨ha', fa⟩ := (mem a).mp ha
    obtain ⟨hb', fb⟩ := (mem b).mp hb
    by_cases e : a = b
    · simp [e]
    · have := twoShifts symm circ free ha' hb' e fa fb
      simp [this]
  exact nd.length_le_of_subset sub

private theorem binarySum (f : Nat → Nat) (binary : ∀ i, f i ≤ 1) (xs : List Nat) :
    (xs.map f).sum = (xs.filter fun i => decide (f i = 1)).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have := binary a
    by_cases h : f a = 1
    · simp [h, ih, Nat.add_comm]
    · simp [ih, show f a = 0 by omega]

/-- Consequently the diagonal entry of the whole-cycle quotient is at most two. -/
theorem diagonalBound (b : WaveBlock m m F) (free : NoRectangle m m F)
    (binary : ∀ i j, F i j ≤ 1) (symm : ∀ i j, F i j = F j i)
    (diag : ∀ i, F i i = F 0 0) (next : ∀ i, F i (i + 1) = F 0 1) (i : Nat) :
    ((List.range m).map (F i)).sum ≤ 2 := by
  rw [b.rowSums i 0, binarySum (F 0) (binary 0)]
  exact shiftBound symm (b.circulant diag next) free

end WaveBlock

end E552

#print axioms E552.NoRectangle.ofUniqueCommon
#print axioms E552.WaveBlock.extraRow
#print axioms E552.WaveBlock.extraCol
#print axioms E552.WaveBlock.comparable
#print axioms E552.WaveBlock.shorterUnique
#print axioms E552.WaveBlock.rowSums
#print axioms E552.WaveBlock.classCounts
#print axioms E552.WaveBlock.diagonalBound
#print axioms E552.WaveBlock.refinedContribution
