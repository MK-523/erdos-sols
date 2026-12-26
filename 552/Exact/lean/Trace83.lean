import Base

/-!
Integer consequences of the cycle and trace counts for 83 leaves.
These lemmas take the combinatorial identities as hypotheses.
-/

namespace E552

/-- Traces of the powers of the quotient on whole cycles. -/
def CycleTraceRec83 (C : Nat → Nat) : Prop :=
  ∀ k, C (k + 2) = 7 * C k + 93 * 10 ^ k

/-- Traces after splitting every cycle into three residue classes. -/
def RefinedTraceRec83 (C D : Nat → Nat) : Prop :=
  ∀ k, D (k + 2) + 3 * C k = 10 * D k + 93 * 10 ^ k

/-- The trace identity obtained by rotating closed walks of length 61. -/
def TraceMod83 (T : Nat → Nat) : Prop :=
  T 61 % 61 = T 1 % 61

/-- Iterate a recurrence for the difference of two sequences, keeping
both sides in the natural numbers. -/
private theorem oddPowers83 {T U : Nat → Nat} {b : Nat}
    (step : ∀ k, T (k + 2) + b * U k = b * T k + U (k + 2)) (n : Nat) :
    T (2 * n + 1) + b ^ n * U 1 = b ^ n * T 1 + U (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have scaled := congrArg (fun x => b * x) ih
    simp only [Nat.mul_add, ← Nat.mul_assoc] at scaled
    have next := step (2 * n + 1)
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by omega, Nat.pow_succ, Nat.mul_comm (b ^ n) b]
    omega

private theorem transfer83 {T U : Nat → Nat} {b : Nat}
    (step : ∀ k, T (k + 2) + b * U k = b * T k + U (k + 2))
    (res : b ^ 30 % 61 = 60) (t : TraceMod83 T) (u : TraceMod83 U) :
    T 1 % 61 = U 1 % 61 := by
  have eq := congrArg (fun x => x % 61) (oddPowers83 step 30)
  change (T 61 + b ^ 30 * U 1) % 61 = (b ^ 30 * T 1 + U 61) % 61 at eq
  rw [Nat.add_mod, Nat.add_mod (b ^ 30 * T 1) (U 61), Nat.mul_mod,
      Nat.mul_mod (b ^ 30) (T 1), res, t, u] at eq
  omega

/-- The trace on whole cycles must be exactly ten. -/
theorem cycleTrace83 {C : Nat → Nat} (recC : CycleTraceRec83 C)
    (modC : TraceMod83 C) (boundC : C 1 ≤ 62) : C 1 = 10 := by
  have step : ∀ k, C (k + 2) + 7 * 10 ^ k = 7 * C k + 10 ^ (k + 2) := by
    intro k
    rw [recC k, Nat.pow_add]
    change 7 * C k + 93 * 10 ^ k + 7 * 10 ^ k = 7 * C k + 10 ^ k * 100
    omega
  have h := transfer83 (U := fun k => 10 ^ k) step (by decide) modC (by unfold TraceMod83; decide)
  change C 1 % 61 = 10 at h
  omega

/-- If every cycle splits into three residue classes with the indicated
counts, the two trace recurrences are incompatible. -/
theorem traceContradiction83 {C D : Nat → Nat}
    (recC : CycleTraceRec83 C) (recD : RefinedTraceRec83 C D)
    (modC : TraceMod83 C) (modD : TraceMod83 D)
    (boundC : C 1 ≤ 62) (boundD : D 1 ≤ 3 * C 1)
    (divD : 3 ∣ D 1) : False := by
  have c := cycleTrace83 recC modC boundC
  have step : ∀ k, D (k + 2) + 10 * C k = 10 * D k + C (k + 2) := by
    intro k
    have hd := recD k
    have hc := recC k
    omega
  have h := transfer83 step (by decide) modD modC
  omega


/-- Minimal among the occurring lengths under divisibility. -/
def MinimalLength83 (L : List Nat) (a : Nat) : Prop :=
  a ∈ L ∧ ∀ n ∈ L, n ∣ a → a ≤ n

/-- Repeat lengths with their cycle multiplicities. Its sum is the number
of vertices on cycles whose lengths are not divisible by a. -/
def exceptionalLengths83 (L : List Nat) (a : Nat) : List Nat :=
  L.filter (fun n => decide (¬ a ∣ n))

private theorem exceptionalMem83 {L : List Nat} {a n : Nat} :
    n ∈ exceptionalLengths83 L a ↔ n ∈ L ∧ ¬ a ∣ n := by
  simp [exceptionalLengths83]

private theorem exceptionalMod83 (L : List Nat) (a : Nat) :
    (exceptionalLengths83 L a).sum % a = L.sum % a := by
  induction L with
  | nil => rfl
  | cons n L ih =>
    by_cases h : a ∣ n
    · have he : exceptionalLengths83 (n :: L) a = exceptionalLengths83 L a := by
        simp [exceptionalLengths83, h]
      rw [he, ih, List.sum_cons, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp h,
        Nat.zero_add, Nat.mod_mod]
    · have he : exceptionalLengths83 (n :: L) a = n :: exceptionalLengths83 L a := by
        simp [exceptionalLengths83, h]
      rw [he, List.sum_cons, List.sum_cons, Nat.add_mod, ih, ← Nat.add_mod]

private theorem lowerSum83 {L : List Nat} {a : Nat} (lo : ∀ n ∈ L, a ≤ n) :
    L.length * a ≤ L.sum := by
  induction L with
  | nil => simp
  | cons n L ih =>
    have hn := lo n (List.mem_cons.mpr (.inl rfl))
    have ht := ih (fun i hi => lo i (List.mem_cons.mpr (.inr hi)))
    rw [List.length_cons, List.sum_cons, Nat.succ_mul]
    omega

private theorem lowerMember83 {L : List Nat} {n : Nat} (mem : n ∈ L) :
    n ≤ L.sum := by
  induction L with
  | nil => simp at mem
  | cons i L ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp mem with h | h
    · omega
    · have := ih h
      omega

/-- If each summand is at least a, a positive total below twice a
is the single element of the list. -/
private theorem singleSum83 {L : List Nat} {a : Nat} (lo : ∀ n ∈ L, a ≤ n)
    (pos : 0 < L.sum) (small : L.sum < 2 * a) : L.sum ∈ L := by
  cases L with
  | nil => simp at pos
  | cons i L =>
    cases L with
    | nil => simp
    | cons j L =>
      have hi := lo i (by simp)
      have hj := lo j (by simp)
      rw [List.sum_cons, List.sum_cons] at small
      omega

/-- A length below twice the shortest one has no smaller occurring divisor. -/
private theorem shortMinimal83 {L : List Nat} {a n : Nat}
    (lo : ∀ i ∈ L, a ≤ i) (mem : n ∈ L) (small : n < 2 * a) :
    MinimalLength83 L n := by
  refine ⟨mem, ?_⟩
  intro i hi dvd
  have li := lo i hi
  obtain ⟨k, hk⟩ := dvd
  by_cases h : k ≤ 1
  · have le := Nat.mul_le_mul_left i h
    rw [Nat.mul_one] at le
    omega
  · have le := Nat.mul_le_mul_left i (show 2 ≤ k by omega)
    omega

private theorem shortestLength83 (L : List Nat) (ne : L ≠ []) :
    ∃ a ∈ L, ∀ n ∈ L, a ≤ n := by
  induction L with
  | nil => exact False.elim (ne rfl)
  | cons n L ih =>
    by_cases empty : L = []
    · subst L
      exact ⟨n, by simp, by simp⟩
    obtain ⟨a, ma, lo⟩ := ih empty
    by_cases h : n ≤ a
    · refine ⟨n, by simp, ?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with eq | m
      · omega
      · exact Nat.le_trans h (lo i m)
    · refine ⟨a, List.mem_cons.mpr (.inr ma), ?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with eq | m
      · omega
      · exact lo i m

/-- Integer part of the minimal-cycle argument. The graph inputs are odd
minimal lengths and two bounds from the distinct common-neighbor maps. -/
theorem cycleLengths83 {L : List Nat} (total : L.sum = 93) (many : 5 ≤ L.length)
    (lower : ∀ n ∈ L, 3 ≤ n)
    (odd : ∀ a, MinimalLength83 L a → a % 2 = 1)
    (small : ∀ a, MinimalLength83 L a → (∃ n ∈ L, ¬ a ∣ n) → a ≤ 10)
    (few : ∀ a, MinimalLength83 L a → a ≤ 10 →
      (exceptionalLengths83 L a).sum ≤ 10) :
    ∀ n ∈ L, 3 ∣ n := by
  have ne : L ≠ [] := by
    intro h
    rw [h, List.sum_nil] at total
    omega
  obtain ⟨a, ma, lo⟩ := shortestLength83 L ne
  have amin : MinimalLength83 L a := ⟨ma, fun i hi _ => lo i hi⟩
  have la := lower a ma
  suffices all : ∀ n ∈ L, a ∣ n by
    have empty : exceptionalLengths83 L a = [] := by
      cases h : exceptionalLengths83 L a with
      | nil => rfl
      | cons n rest =>
        have hn : n ∈ exceptionalLengths83 L a := h.symm ▸ List.mem_cons.mpr (.inl rfl)
        obtain ⟨mem, bad⟩ := exceptionalMem83.mp hn
        exact False.elim (bad (all n mem))
    have dv := exceptionalMod83 L a
    rw [empty, List.sum_nil, Nat.zero_mod, total] at dv
    have size := Nat.le_trans (Nat.mul_le_mul_right a many) (lowerSum83 lo)
    have bound : a < 19 := by omega
    have classify : ∀ i : Fin 19, 3 ≤ i.val → 93 % i.val = 0 → i.val = 3 := by decide
    have eq : a = 3 := classify ⟨a, bound⟩ la dv.symm
    rw [eq] at all
    exact all
  intro n hn
  apply Decidable.byContradiction
  intro bad
  have aa := small a amin ⟨n, hn, bad⟩
  have pa := odd a amin
  let X := exceptionalLengths83 L a
  have cap : X.sum ≤ 10 := few a amin aa
  have gap : X.sum % a = 93 % a := (exceptionalMod83 L a).trans (by rw [total])
  have pos : a ≤ X.sum :=
    Nat.le_trans (lo n hn) (lowerMember83 (L := X) (exceptionalMem83.mpr ⟨hn, bad⟩))
  have start : ∀ i ∈ X, a ≤ i := fun i hi => lo i (exceptionalMem83.mp hi).1
  by_cases three : a = 3
  · rw [three] at gap
    have five : ∀ i ∈ X, 5 ≤ i := by
      intro i hi
      obtain ⟨hiL, hnd⟩ := exceptionalMem83.mp hi
      have li := lo i hiL
      rw [three] at hnd
      by_cases h : i < 5
      · have pi := odd i (shortMinimal83 lo hiL (by omega))
        omega
      · omega
    have mem := singleSum83 five (by omega) (by omega)
    exact (exceptionalMem83.mp mem).2 (Nat.dvd_iff_mod_eq_zero.mpr (by rw [three]; omega))
  have cases : a = 5 ∨ a = 7 ∨ a = 9 := by omega
  rcases cases with h | h | h
  · rw [h] at gap
    have mem := singleSum83 start (by omega) (by omega)
    have px := odd X.sum (shortMinimal83 lo (exceptionalMem83.mp mem).1 (by omega))
    omega
  · rw [h] at gap
    have mem := singleSum83 start (by omega) (by omega)
    have nine : X.sum = 9 := by omega
    have mn := shortMinimal83 lo (exceptionalMem83.mp mem).1 (by omega)
    rw [nine] at mn
    have cap9 := few 9 mn (by decide)
    have gap9 := exceptionalMod83 L 9
    rw [total] at gap9
    have pos9 := lowerMember83 (L := exceptionalLengths83 L 9)
      (exceptionalMem83.mpr ⟨ma, by omega⟩)
    omega
  · rw [h] at gap
    omega


/-- The pair count on a minimal cycle supplies the oddness hypothesis. -/
theorem oddMinimal83 {a : Nat} (length : 3 ≤ a) (counts : List Nat)
    (pairs : a - 3 = (counts.map (fun k => k * (k - 1))).sum) : a % 2 = 1 := by
  have even : (counts.map (fun k => k * (k - 1))).sum % 2 = 0 := by
    clear pairs
    induction counts with
    | nil => rfl
    | cons k ks ih =>
      have h : k * (k - 1) % 2 = 0 := by
        rw [Nat.mul_mod]
        by_cases he : k % 2 = 0
        · rw [he, Nat.zero_mul]
        · rw [show (k - 1) % 2 = 0 by omega, Nat.mul_zero]
      rw [List.map_cons, List.sum_cons, Nat.add_mod, h, ih]
  omega

/-- Combine the numerical stages. The refined counts are required only
after divisibility by three has been established. -/
theorem cycleTraceEndgame83 {L : List Nat} {C : Nat → Nat}
    (total : L.sum = 93) (lower : ∀ n ∈ L, 3 ≤ n)
    (odd : ∀ a, MinimalLength83 L a → a % 2 = 1)
    (small : ∀ a, MinimalLength83 L a → (∃ n ∈ L, ¬ a ∣ n) → a ≤ 10)
    (few : ∀ a, MinimalLength83 L a → a ≤ 10 →
      (exceptionalLengths83 L a).sum ≤ 10)
    (recC : CycleTraceRec83 C) (modC : TraceMod83 C)
    (diag : C 1 ≤ 2 * L.length)
    (refineCounts : (∀ n ∈ L, 3 ∣ n) → ∃ D, RefinedTraceRec83 C D ∧
      TraceMod83 D ∧ D 1 ≤ 3 * C 1 ∧ 3 ∣ D 1) : False := by
  have size := lowerSum83 lower
  have boundC : C 1 ≤ 62 := by omega
  have c := cycleTrace83 recC modC boundC
  have all := cycleLengths83 total (by omega) lower odd small few
  obtain ⟨D, recD, modD, boundD, divD⟩ := refineCounts all
  exact traceContradiction83 recC recD modC modD boundC boundD divD

#print axioms cycleTrace83
#print axioms traceContradiction83
#print axioms cycleLengths83
#print axioms oddMinimal83
#print axioms cycleTraceEndgame83
end E552
