import Defect

namespace E552

/-- Commutation with a pair of cycles in integer indices. -/
def CycleWave (F : Int → Int → Nat) : Prop :=
  ∀ i j, F (i - 1) j + F (i + 1) j = F i (j - 1) + F i (j + 1)

/-- The one-step case of simultaneous translation. The two initial
diagonals are fixed by looplessness and the local parity condition. -/
private theorem diagonal_step {F : Int → Int → Nat} (wave : CycleWave F)
    (diag : ∀ i, F i i = 0) (sym : ∀ i j, F i j = F j i)
    (bit : ∀ i j, F i j ≤ 1)
    (even : ∀ i, (F i (i - 1) + F i (i + 1)) % 2 = 0) :
    ∀ i j, F (i + 1) (j + 1) = F i j := by
  have aux : ∀ k : Nat, ∀ i j : Int, j - i = k → F (i + 1) (j + 1) = F i j := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro i j h
      by_cases zero : k = 0
      · have eq : i = j := by omega
        subst j
        rw [diag, diag]
      by_cases one : k = 1
      · have eq : i + 1 = j := by omega
        have par := even j
        rw [show j - 1 = i by omega] at par
        rw [eq, sym i j]
        have l := bit j i
        have r := bit j (j + 1)
        omega
      have prev := ih (k - 2) (by omega) (i + 1) (j - 1) (by omega)
      rw [show j - 1 + 1 = j by omega] at prev
      have recF := wave (i + 1) j
      rw [show i + 1 - 1 = i by omega] at recF
      omega
  intro i j
  by_cases le : i ≤ j
  · exact aux (j - i).toNat i j (by omega)
  · rw [sym (i + 1) (j + 1), sym i j]
    exact aux (i - j).toNat j i (by omega)

/-- All entries depend only on the difference of the two positions. -/
theorem diagonal_circulant {F : Int → Int → Nat} (wave : CycleWave F)
    (diag : ∀ i, F i i = 0) (sym : ∀ i j, F i j = F j i)
    (bit : ∀ i j, F i j ≤ 1)
    (even : ∀ i, (F i (i - 1) + F i (i + 1)) % 2 = 0)
    (i j t : Int) : F (i + t) (j + t) = F i j := by
  have step := diagonal_step wave diag sym bit even
  have aux (k : Nat) (x y : Int) : F (x + k) (y + k) = F x y := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show x + (↑(k + 1) : Int) = (x + k) + 1 by omega,
        show y + (↑(k + 1) : Int) = (y + k) + 1 by omega, step, ih]
  by_cases h : 0 ≤ t
  · have eq := aux t.toNat i j
    rwa [Int.toNat_of_nonneg h] at eq
  · have eq := aux (-t).toNat (i + t) (j + t)
    rw [show i + t + ↑(-t).toNat = i by omega,
      show j + t + ↑(-t).toNat = j by omega] at eq
    exact eq.symm

/-! Derive the parity hypothesis from the original graph. -/

private def links (G : Rows) (xs ys : List Nat) : Nat :=
  (xs.map (fun x => overlap ys (G x))).sum

private theorem links_cons (G : Rows) (x : Nat) (xs ys : List Nat) :
    links G (x :: xs) ys = overlap ys (G x) + links G xs ys := by simp [links]

private theorem links_right {N : Nat} {G : Rows} (g : Simple N G)
    (xs : List Nat) (y : Nat) (ys : List Nat) (hy : y < N)
    (bnd : ∀ x ∈ xs, x < N) :
    links G xs (y :: ys) = overlap xs (G y) + links G xs ys := by
  induction xs with
  | nil => simp [links, overlap]
  | cons x xs ih =>
    have hx := bnd x (List.mem_cons.mpr (.inl rfl))
    have tail := ih (fun z hz => bnd z (List.mem_cons.mpr (.inr hz)))
    have sym : y ∈ G x ↔ x ∈ G y := ⟨g.symm x hx y, g.symm y hy x⟩
    rw [links_cons, links_cons G x xs ys, tail]
    by_cases he : x ∈ G y
    · simp [overlap, he, sym.mpr he]
      omega
    · simp [overlap, he, mt sym.mp he]
      omega

private theorem links_even {N : Nat} {G : Rows} (g : Simple N G)
    (xs : List Nat) (bnd : ∀ x ∈ xs, x < N) : links G xs xs % 2 = 0 := by
  induction xs with
  | nil => simp [links]
  | cons x xs ih =>
    have hx := bnd x (List.mem_cons.mpr (.inl rfl))
    have bs : ∀ z ∈ xs, z < N :=
      fun z hz => bnd z (List.mem_cons.mpr (.inr hz))
    have tail := ih bs
    have noLoop : overlap (x :: xs) (G x) = overlap xs (G x) := by
      simp [overlap, g.loopless x hx]
    rw [links_cons, noLoop, links_right g xs x xs hx bs]
    omega

/-- Among the neighbors of x, the number not paired in a triangle
has the same parity as the degree of x. -/
theorem defect_overlap_parity {N d : Nat} {G : Rows} (g : Simple N G)
    (u : UniqueCommon N G) (reg : ∀ v, v < N → (G v).length = d)
    (x : Nat) (hx : x < N) : overlap (G x) (defect N G x) % 2 = d % 2 := by
  have count (ys : List Nat) (sub : ∀ y ∈ ys, y ∈ G x) :
      links G ys (G x) + overlap ys (defect N G x) = ys.length := by
    induction ys with
    | nil => simp [links, overlap]
    | cons y ys ih =>
      have hy := sub y (List.mem_cons.mpr (.inl rfl))
      have tail := ih (fun z hz => sub z (List.mem_cons.mpr (.inr hz)))
      have ne : y ≠ x := fun eq => g.loopless x hx (eq ▸ hy)
      have step := common_plus_defect g u reg x hx y (g.bound x hx y hy)
      rw [if_neg ne] at step
      rw [links_cons, List.length_cons]
      have split : overlap (y :: ys) (defect N G x) =
          (if y ∈ defect N G x then 1 else 0) + overlap ys (defect N G x) := by
        by_cases he : y ∈ defect N G x <;> simp [overlap, he, Nat.add_comm]
      rw [split]
      omega
  have sum := count (G x) (fun _ h => h)
  rw [reg x hx] at sum
  have even := links_even g (G x) (g.bound x hx)
  omega

/-- A cycle read in either orientation, with integer positions. -/
structure DefectIndex (N : Nat) (G : Rows) (v : Int → Nat) : Prop where
  bound : ∀ i, v i < N
  around : ∀ i, (defect N G (v i)).Perm [v (i - 1), v (i + 1)]

def blockBit (G : Rows) (v w : Int → Nat) (i j : Int) : Nat :=
  if w j ∈ G (v i) then 1 else 0

private theorem index_sum {N : Nat} {G : Rows} {w : Int → Nat}
    (cw : DefectIndex N G w) (v : Int → Nat) (i j : Int) :
    overlap (defect N G (w j)) (G (v i)) =
      blockBit G v w i (j - 1) + blockBit G v w i (j + 1) := by
  unfold overlap
  rw [((cw.around j).filter (fun z => decide (z ∈ G (v i)))).length_eq]
  by_cases a : w (j - 1) ∈ G (v i) <;> by_cases b : w (j + 1) ∈ G (v i) <;>
    simp [blockBit, a, b]

private theorem block_symm {N : Nat} {G : Rows} (g : Simple N G) {v w : Int → Nat}
    (cv : DefectIndex N G v) (cw : DefectIndex N G w) (i j : Int) :
    blockBit G v w i j = blockBit G w v j i := by
  have iff : w j ∈ G (v i) ↔ v i ∈ G (w j) :=
    ⟨g.symm (v i) (cv.bound i) (w j), g.symm (w j) (cw.bound j) (v i)⟩
  simp [blockBit, iff]

/-- The wave equation holds even for two different cycles. -/
theorem block_wave {N d : Nat} {G : Rows} (g : Simple N G)
    (u : UniqueCommon N G) (reg : ∀ v, v < N → (G v).length = d)
    (hd : 1 ≤ d) {v w : Int → Nat} (cv : DefectIndex N G v) (cw : DefectIndex N G w) :
    CycleWave (blockBit G v w) := by
  intro i j
  have eq := defect_commutes g u reg hd (v i) (cv.bound i) (w j) (cw.bound j)
  rw [overlap_symm (g.nodup _ (cv.bound i)) ((defect_simple g).nodup _ (cw.bound j)),
    index_sum cw v i j, index_sum cv w j i, block_symm g cw cv j (i - 1),
    block_symm g cw cv j (i + 1)] at eq
  exact eq.symm

/-- For a cycle's own adjacency block, all shifts preserve adjacency. -/
theorem cycle_circulant {N d : Nat} {G : Rows} (g : Simple N G)
    (u : UniqueCommon N G) (reg : ∀ v, v < N → (G v).length = d)
    (hd : 1 ≤ d) (even : d % 2 = 0) {v : Int → Nat} (cv : DefectIndex N G v)
    (i j t : Int) : v (j + t) ∈ G (v (i + t)) ↔ v j ∈ G (v i) := by
  have diag (z : Int) : blockBit G v v z z = 0 := by
    simp [blockBit, g.loopless _ (cv.bound z)]
  have bit (z w : Int) : blockBit G v v z w ≤ 1 := by
    unfold blockBit
    split <;> omega
  have par (z : Int) :
      (blockBit G v v z (z - 1) + blockBit G v v z (z + 1)) % 2 = 0 := by
    rw [← index_sum cv v z z, overlap_symm ((defect_simple g).nodup _ (cv.bound z))
      (g.nodup _ (cv.bound z)), defect_overlap_parity g u reg _ (cv.bound z), even]
  have eq := diagonal_circulant (block_wave g u reg hd cv cv) diag
    (block_symm g cv cv) bit par i j t
  unfold blockBit at eq
  by_cases left : v (j + t) ∈ G (v (i + t)) <;> by_cases right : v j ∈ G (v i) <;>
    simp_all only [if_true, if_false, Nat.zero_ne_one, Nat.one_ne_zero]

/-! The local indexing assumptions already ensure consistent orientation
when a vertex occurs at more than one integer position. -/
theorem DefectIndex.shift_eq {N : Nat} {G : Rows} (g : Simple N G)
    {v : Int → Nat} (cv : DefectIndex N G v) (i j t : Int) (h : v i = v j) :
    v (i + t) = v (j + t) := by
  have distinct (a : Int) : v (a - 1) ≠ v (a + 1) := by
    have nd := (cv.around a).nodup_iff.mp ((defect_simple g).nodup _ (cv.bound a))
    exact fun eq => (List.nodup_cons.mp nd).1 (List.mem_singleton.mpr eq)
  have next (a b : Int) (eq : v a = v b) :
      v (a + 1) = v (b - 1) ∨ v (a + 1) = v (b + 1) := by
    have adj : v (a + 1) ∈ defect N G (v a) := (cv.around a).mem_iff.mpr (by simp)
    rw [eq, (cv.around b).mem_iff] at adj
    simpa using adj
  have forward (a b : Int) (le : a ≤ b) (eq : v a = v b) :
      v (a + 1) = v (b + 1) := by
    rcases next a b eq with flip | good
    · have rev (k : Nat) : v (a + k) = v (b - k) ∧
          v (a + k + 1) = v (b - k - 1) := by
        induction k with
        | zero => simpa using And.intro eq flip
        | succ k ih =>
          rw [show a + (↑(k + 1) : Int) = a + k + 1 by omega,
            show b - (↑(k + 1) : Int) = b - k - 1 by omega]
          refine ⟨ih.2, ?_⟩
          rcases next _ _ ih.2 with ok | bad
          · exact ok
          · rw [show b - k - 1 + 1 = b - k by omega, ← ih.1] at bad
            have no := distinct (a + k + 1)
            rw [show a + k + 1 - 1 = a + k by omega] at no
            exact False.elim (no bad.symm)
      let k := (b - a).toNat / 2
      obtain ⟨here, after⟩ := rev k
      have mid : b - k = a + k ∨ b - k = a + k + 1 := by unfold k; omega
      rcases mid with centre | edge
      · rw [centre] at after
        exact False.elim (distinct (a + k) after.symm)
      · rw [edge] at here
        have adj : v (a + k + 1) ∈ defect N G (v (a + k)) :=
          (cv.around (a + k)).mem_iff.mpr (by simp)
        rw [← here] at adj
        exact False.elim ((defect_simple g).loopless _ (cv.bound _) adj)
    · exact good
  have step (a b : Int) (eq : v a = v b) : v (a + 1) = v (b + 1) := by
    by_cases le : a ≤ b
    · exact forward a b le eq
    · exact (forward b a (by omega) eq.symm).symm
  have back (a b : Int) (eq : v a = v b) : v (a - 1) = v (b - 1) := by
    have adj : v (a - 1) ∈ defect N G (v a) := (cv.around a).mem_iff.mpr (by simp)
    rw [eq, (cv.around b).mem_iff] at adj
    rcases List.mem_cons.mp adj with same | other
    · exact same
    · have wrong := List.mem_singleton.mp other
      exact False.elim (distinct a (wrong.trans (step a b eq).symm))
  have aux (k : Nat) : v (i + k) = v (j + k) ∧ v (i - k) = v (j - k) := by
    induction k with
    | zero => simpa using And.intro h h
    | succ k ih =>
      rw [show i + (↑(k + 1) : Int) = i + k + 1 by omega,
        show j + (↑(k + 1) : Int) = j + k + 1 by omega,
        show i - (↑(k + 1) : Int) = i - k - 1 by omega,
        show j - (↑(k + 1) : Int) = j - k - 1 by omega]
      exact ⟨step _ _ ih.1, back _ _ ih.2⟩
  by_cases pos : 0 ≤ t
  · have plus := (aux t.toNat).1
    rwa [Int.toNat_of_nonneg pos] at plus
  · have minus := (aux (-t).toNat).2
    rwa [show i - ↑(-t).toNat = i + t by omega,
      show j - ↑(-t).toNat = j + t by omega] at minus

/-- Distinct neighbors of the same vertex inside its own cycle
must occupy opposite offsets. -/
theorem cycle_opposite {N d : Nat} {G : Rows} (g : Simple N G)
    (u : UniqueCommon N G) (reg : ∀ v, v < N → (G v).length = d)
    (hd : 1 ≤ d) (even : d % 2 = 0) {v : Int → Nat} (cv : DefectIndex N G v)
    (i a b : Int) (ha : v a ∈ G (v i)) (hb : v b ∈ G (v i))
    (ne : v a ≠ v b) : v (a + b - i) = v i := by
  have aa := (cycle_circulant g u reg hd even cv i a (b - i)).mpr ha
  have bb := (cycle_circulant g u reg hd even cv i b (a - i)).mpr hb
  rw [show i + (b - i) = b by omega, show a + (b - i) = a + b - i by omega] at aa
  rw [show i + (a - i) = a by omega, show b + (a - i) = a + b - i by omega] at bb
  apply Decidable.byContradiction
  intro diff
  have same := u _ (cv.bound _) _ (cv.bound _) diff
    (v a) (g.symm _ (cv.bound _) _ bb) ha (v b) (g.symm _ (cv.bound _) _ aa) hb
  exact ne same

/-- Any list of distinct vertices of the indexed cycle contains at most
two neighbors of each vertex of that cycle. -/
theorem cycle_at_most_two {N d : Nat} {G : Rows} (g : Simple N G)
    (u : UniqueCommon N G) (reg : ∀ v, v < N → (G v).length = d)
    (hd : 1 ≤ d) (even : d % 2 = 0) {v : Int → Nat} (cv : DefectIndex N G v)
    (i : Int) (nodes : List Nat) (nd : nodes.Nodup)
    (inside : ∀ x ∈ nodes, ∃ a, v a = x) :
    overlap nodes (G (v i)) ≤ 2 := by
  let ns := nodes.filter fun x => decide (x ∈ G (v i))
  have valid : ∀ x ∈ ns, (∃ a, v a = x) ∧ x ∈ G (v i) := by
    intro x hx
    obtain ⟨hin, hit⟩ := List.mem_filter.mp hx
    exact ⟨inside x hin, of_decide_eq_true hit⟩
  have clean : ns.Nodup := nd.sublist List.filter_sublist
  change ns.length ≤ 2
  by_cases nil : ns = []
  · simp [nil]
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil ns nil
  obtain ⟨⟨a, rfl⟩, ha⟩ := valid x hx
  have sub : ns ⊆ [v a, v (2 * i - a)] := by
    intro y hy
    obtain ⟨⟨b, rfl⟩, hb⟩ := valid y hy
    by_cases eq : v a = v b
    · exact List.mem_cons.mpr (.inl eq.symm)
    · have opp := cycle_opposite g u reg hd even cv i a b ha hb eq
      have shift := cv.shift_eq g _ _ (i - a) opp
      rw [show a + b - i + (i - a) = b by omega, show i + (i - a) = 2 * i - a by omega] at shift
      exact List.mem_cons.mpr (.inr (List.mem_singleton.mpr shift))
  exact clean.length_le_of_subset sub

end E552

#print axioms E552.cycle_circulant
#print axioms E552.cycle_at_most_two
