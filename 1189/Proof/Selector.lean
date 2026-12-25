import Std

/-!
# The selector argument for irreducible covers

This file proves a finite counting statement from Section 4. No probability
library is needed. The good outcomes form a list with repetitions allowed.
`Projection.rigidity` uses a concentration inequality as a hypothesis.
`Projection.grid_rigidity` derives it from finite-coordinate data via
a moment estimate. The arithmetic construction and estimates proving
these parameters work for large sizes are outside this file.
-/
namespace Selector

section Sums
variable {α β : Type}

/-- Sum a natural-valued function on a list, counting multiplicities. -/
def total : List α → (α → Nat) → Nat
  | [], _ => 0
  | x :: xs, f => f x + total xs f

theorem total_mono {xs : List α} {f g : α → Nat}
    (h : ∀ x ∈ xs, f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem total_const (xs : List α) (n : Nat) :
    total xs (fun _ => n) = xs.length * n := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.length_cons, ih, Nat.add_mul, Nat.one_mul]
    omega

theorem total_zero (xs : List α) : total xs (fun _ => 0) = 0 := by
  rw [total_const, Nat.mul_zero]

theorem total_add (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total, ih]
    omega

theorem total_mul (xs : List α) (f : α → Nat) (m : Nat) :
    total xs (fun x => f x * m) = total xs f * m := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [total, ih, Nat.add_mul]

theorem total_mul_left (xs : List α) (m : Nat) (f : α → Nat) :
    total xs (fun x => m * f x) = m * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [total, ih, Nat.mul_add]

theorem total_swap (xs : List α) (ys : List β) (f : α → β → Nat) :
    total xs (fun x => total ys (f x)) =
    total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [total, total_zero]
  | cons x xs ih =>
    simp only [total, ih, total_add]

/-- A deficit at just one summand propagates to the whole sum. -/
theorem total_gap {xs : List α} {f g : α → Nat} {d : Nat}
    (h : ∀ x ∈ xs, f x ≤ g x)
    {a : α} (ha : a ∈ xs) (gap : f a + d ≤ g a) :
    total xs f + d ≤ total xs g := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    have ht : ∀ y ∈ xs, f y ≤ g y := fun y hy => h y (by simp [hy])
    have hx := h x (by simp)
    simp only [total]
    rcases List.mem_cons.mp ha with he | he
    · subst a
      have := total_mono ht
      omega
    · have := ih ht he
      omega

end Sums

section Pigeonhole
variable {α β : Type}

private theorem cut {x : α} {xs : List α} (h : x ∈ xs) :
    ∃ ys : List α, ys.length + 1 = xs.length ∧
      (∀ y ∈ ys, y ∈ xs) ∧ (∀ y ∈ xs, y ≠ x → y ∈ ys) := by
  induction xs with
  | nil => simp at h
  | cons u us ih =>
    rcases List.mem_cons.mp h with he | he
    · subst u
      refine ⟨us, rfl, fun y hy => ?_, fun y hy ne => ?_⟩
      · exact List.mem_cons.mpr (.inr hy)
      · exact (List.mem_cons.mp hy).resolve_left ne
    · obtain ⟨ys, len, sub, keep⟩ := ih he
      refine ⟨u :: ys, ?_, ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      · intro y hy
        exact List.mem_cons.mpr ((List.mem_cons.mp hy).imp_right (sub y))
      · intro y hy ne
        exact List.mem_cons.mpr ((List.mem_cons.mp hy).imp_right (fun h' => keep y h' ne))

/-- Every pattern needs a prime and a prime can serve at most one pattern.
If there are at least as many patterns as primes, every prime serves. -/
theorem saturation {ps : List α} {ws : List β} (R : α → β → Prop)
    (distinct : ws.Nodup)
    (cover : ∀ w ∈ ws, ∃ p ∈ ps, R p w)
    (unique : ∀ p ∈ ps, ∀ w ∈ ws, ∀ v ∈ ws, R p w → R p v → w = v)
    (many : ps.length ≤ ws.length) :
    ps.length = ws.length ∧ ∀ p ∈ ps, ∃ w ∈ ws, R p w := by
  induction ws generalizing ps with
  | nil =>
    cases ps with
    | nil => simp
    | cons p ps => simp at many
  | cons w ws ih =>
    obtain ⟨p, hp, hr⟩ := cover w (by simp)
    obtain ⟨ys, len, sub, keep⟩ := cut hp
    obtain ⟨notIn, nodup⟩ := List.nodup_cons.mp distinct
    have tailCover : ∀ v ∈ ws, ∃ q ∈ ys, R q v := by
      intro v hv
      obtain ⟨q, hq, rel⟩ := cover v (by simp [hv])
      refine ⟨q, keep q hq ?_, rel⟩
      intro e
      subst q
      have eq := unique p hp w (by simp) v (by simp [hv]) hr rel
      exact notIn (eq.symm ▸ hv)
    have tailUnique : ∀ q ∈ ys, ∀ v ∈ ws, ∀ u ∈ ws, R q v → R q u → v = u :=
      fun q hq v hv u hu => unique q (sub q hq) v (by simp [hv]) u (by simp [hu])
    simp only [List.length_cons] at many
    obtain ⟨same, full⟩ := ih nodup tailCover tailUnique (by omega)
    refine ⟨by simp only [List.length_cons]; omega, ?_⟩
    intro q hq
    by_cases eq : q = p
    · subst q
      exact ⟨w, by simp, hr⟩
    · obtain ⟨v, hv, rel⟩ := full q (keep q hq eq)
      exact ⟨v, by simp [hv], rel⟩

end Pigeonhole

/-- Convert the allowed number of bad outcomes into both integer margins. -/
theorem margins {n g A m : Nat} (gn : g ≤ n) (mp : 0 < m)
    (rare : (n - g) * (A + 1) * m < n) :
    0 < g ∧ n * A < g * (A + 1) ∧ n * A * m < g * A * m + n := by
  have bd : (n - g) * (A + 1) < n := by
    have h := Nat.mul_le_mul_left ((n - g) * (A + 1)) (show 1 ≤ m from mp)
    rw [Nat.mul_one] at h
    exact Nat.lt_of_le_of_lt h rare
  have split : n * A = (n - g) * A + g * A := by
    rw [← Nat.add_mul, Nat.sub_add_cancel gn]
  have scaled : n * A * m = (n - g) * A * m + g * A * m := by
    rw [split, Nat.add_mul]
  have lo := Nat.mul_le_mul_right m (Nat.mul_le_mul_left (n - g) (show A ≤ A + 1 from Nat.le_succ A))
  rw [Nat.mul_add, Nat.mul_one] at bd
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- The one-coordinate double count. There are `n` equally likely outcomes.
A match at q can contribute at most one hit per class in each q-fibre.
Thus `e * seats ≤ n * pairs` where e counts hits on just the good outcomes.
The strict alternative subtracts the same integer n for every defective
pair, after multiplying by a common upper bound m for the seat counts. -/
theorem pair_account {e n seats r t pairs m : Nat}
    (rp : 0 < r) (tp : 0 < t) (lo : r ≤ seats) (hi : seats ≤ m)
    (avail : pairs ≤ r * t) (freq : e * seats ≤ n * pairs) :
    e ≤ n * t ∧ (e * m + n ≤ n * t * m ∨ (seats = r ∧ pairs = r * t)) := by
  have hle : pairs ≤ seats * t := Nat.le_trans avail (Nat.mul_le_mul_right t lo)
  have key : n * (seats * t) = n * t * seats := by
    rw [Nat.mul_comm seats, Nat.mul_assoc]
  have fine := Nat.le_trans freq (Nat.mul_le_mul_left n hle)
  rw [key] at fine
  have en : e ≤ n * t := Nat.le_of_mul_le_mul_right fine (by omega)
  refine ⟨en, ?_⟩
  by_cases gap : pairs < seats * t
  · left
    have far := Nat.mul_le_mul_left n (show pairs + 1 ≤ seats * t from gap)
    rw [key, Nat.mul_add, Nat.mul_one] at far
    have pad := Nat.mul_le_mul_right (m - seats) en
    have split (x : Nat) : x * m = x * seats + x * (m - seats) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hi]
    rw [split e, split (n*t)]
    omega
  · right
    have eq : seats = r := by
      by_cases lt : r < seats
      · have := Nat.mul_lt_mul_of_pos_right lt tp
        omega
      · omega
    subst seats
    omega

/-- Numerical form of the projection at one surviving base residue.
P and Q index primes, W indexes selector patterns, and G indexes
simultaneous choices of surviving q-residues. Only the good choices
are listed. `n` counts all choices, including the bad ones.

`missP`, `missQ` and `missS` count absent or inactive classes in the
pd, qd and psd rows. `paired` counts active pqd classes. `hit p q g`
counts their matching q coordinates at outcome g. `C p w` counts
active psd classes agreeing with the selector pattern w. -/
structure Projection (P Q W G : Type) where
  ps : List P
  qs : List Q
  ws : List W
  good : List G
  n : Nat
  m : Nat
  slots : Nat
  active : Nat
  h : P → Nat
  r : Q → Nat
  t : P → Q → Nat
  missP : P → Nat
  missQ : Q → Nat
  missS : P → Nat
  seats : Q → Nat
  paired : P → Q → Nat
  C : P → W → Nat
  hit : P → Q → G → Nat

variable {P Q W G : Type}
namespace Projection
variable (d : Projection P Q W G)

def A (p : P) : Nat := total d.qs (d.t p)
def X (p : P) (g : G) : Nat := total d.qs (fun q => d.hit p q g)
def E (p : P) (q : Q) : Nat := total d.good (d.hit p q)

def Needed (g : G) (p : P) (w : W) : Prop :=
  d.A p + d.h p + d.missP p ≤ d.C p w + d.X p g

/-- Assumptions on the projected counts. In the paper, m can be a
common upper bound on q.
The `slots` possible Hd classes plus the p primes count all patterns. -/
structure Local : Prop where
  someP : ∃ p, p ∈ d.ps
  distinct : d.ws.Nodup
  activeBound : d.active ≤ d.slots
  missed : d.ps.length + d.slots ≤ d.ws.length + d.active
  enough : ∀ g ∈ d.good, ∀ w ∈ d.ws, ∃ p ∈ d.ps, d.Needed g p w
  tall : ∀ p ∈ d.ps, 40 ≤ d.h p
  trig : ∀ p ∈ d.ps, ∀ w ∈ d.ws, d.C p w + d.missS p ≤ d.h p
  separate : ∀ p ∈ d.ps, ∀ w ∈ d.ws, ∀ v ∈ d.ws, w ≠ v →
    d.C p w + d.C p v + d.h p / 20 ≤ 2 * d.h p
  rpos : ∀ q ∈ d.qs, 0 < d.r q
  tpos : ∀ p ∈ d.ps, ∀ q ∈ d.qs, 0 < d.t p q
  leftover : ∀ q ∈ d.qs, d.r q + d.missQ q ≤ d.seats q
  maxSeats : ∀ q ∈ d.qs, d.seats q ≤ d.m
  avail : ∀ p ∈ d.ps, ∀ q ∈ d.qs, d.paired p q ≤ d.r q * d.t p q
  mp : 0 < d.m

structure Valid : Prop extends d.Local where
  light : ∀ p ∈ d.ps, ∀ g ∈ d.good, 100 * d.X p g < d.h p
  freq : ∀ p ∈ d.ps, ∀ q ∈ d.qs, d.E p q * d.seats q ≤ d.n * d.paired p q
  gn : d.good.length ≤ d.n
  rare : ∀ p ∈ d.ps, (d.n - d.good.length) * (d.A p + 1) * d.m < d.n

/-- Every non-base row is active. The good choices also force a single
eligible pattern for each p. -/
def Full : Prop :=
  d.active = d.slots ∧ d.ws.length = d.ps.length ∧
  (∀ q ∈ d.qs, d.missQ q = 0 ∧ d.seats q = d.r q) ∧
  (∀ p ∈ d.ps, d.missP p = 0 ∧ d.missS p = 0 ∧
    (∀ q ∈ d.qs, d.paired p q = d.r q * d.t p q) ∧
    ∃ w ∈ d.ws, ∀ g ∈ d.good, d.Needed g p w)

variable {d : Projection P Q W G}

/-- Two distinct missed patterns cannot both be the responsibility
of one prime, even on different good outcomes. -/
theorem pattern_unique (ok : d.Valid)
    {p : P} (hp : p ∈ d.ps) {w v : W} (hw : w ∈ d.ws) (hv : v ∈ d.ws)
    {g k : G} (hg : g ∈ d.good) (hk : k ∈ d.good)
    (first : d.Needed g p w) (second : d.Needed k p v) : w = v := by
  by_cases eq : w = v
  · exact eq
  · have := ok.separate p hp w hw v hv eq
    have high := ok.tall p hp
    have small := ok.light p hp g hg
    have small' := ok.light p hp k hk
    unfold Needed at first second
    omega

/-- The pigeonhole step at a fixed good outcome. -/
theorem pattern_use (ok : d.Valid) {g : G} (hg : g ∈ d.good) :
    d.ps.length = d.ws.length ∧
    ∀ p ∈ d.ps, ∃ w ∈ d.ws, d.Needed g p w := by
  have hm := ok.missed
  have ha := ok.activeBound
  exact saturation (d.Needed g) ok.distinct (ok.enough g hg)
    (fun p hp w hw v hv => pattern_unique ok hp hw hv hg hg) (by omega)

/-- Each prime needs the same pattern on every good outcome. -/
theorem assignment (ok : d.Valid) {p : P} (hp : p ∈ d.ps) :
    ∃ w ∈ d.ws, ∀ g ∈ d.good, d.Needed g p w := by
  have pos := (margins ok.gn ok.mp (ok.rare p hp)).1
  obtain ⟨g, hg⟩ := List.exists_mem_of_length_pos pos
  obtain ⟨w, hw, first⟩ := (pattern_use ok hg).2 p hp
  refine ⟨w, hw, ?_⟩
  intro k hk
  obtain ⟨v, hv, second⟩ := (pattern_use ok hk).2 p hp
  have eq := pattern_unique ok hp hw hv hg hk first second
  exact eq.symm ▸ second

/-- Bounds on the q-summands of the good-outcome count. -/
theorem summand (ok : d.Valid) {p : P} (hp : p ∈ d.ps) {q : Q} (hq : q ∈ d.qs) :
    d.E p q ≤ d.n * d.t p q ∧
      (d.E p q * d.m + d.n ≤ d.n * d.t p q * d.m ∨
        (d.seats q = d.r q ∧ d.paired p q = d.r q * d.t p q)) := by
  have := ok.leftover q hq
  exact pair_account (ok.rpos q hq) (ok.tpos p hp q hq) (by omega) (ok.maxSeats q hq)
    (ok.avail p hp q hq) (ok.freq p hp q hq)

/-- The lower bound on X at every good outcome, and its upper
bound in the count over all good outcomes. -/
theorem squeeze (ok : d.Valid) {p : P} (hp : p ∈ d.ps) :
    d.good.length * (d.A p + d.missP p + d.missS p) ≤ total d.qs (d.E p) ∧
    total d.qs (d.E p) ≤ d.n * d.A p := by
  obtain ⟨w, hw, always⟩ := assignment ok hp
  have cap := ok.trig p hp w hw
  constructor
  · have lower : ∀ g ∈ d.good, d.A p + d.missP p + d.missS p ≤ d.X p g := by
      intro g hg
      have h := always g hg
      unfold Needed at h
      omega
    rw [← total_const]
    unfold E
    rw [total_swap d.qs d.good (d.hit p)]
    exact total_mono (f := fun _ => d.A p + d.missP p + d.missS p) (g := d.X p) lower
  · unfold A
    rw [← total_mul_left]
    exact total_mono (fun q hq => (summand ok hp hq).1)

/-- A missing pd or psd class would add a whole unit to the lower
bound at every good outcome. -/
theorem single_full (ok : d.Valid) {p : P} (hp : p ∈ d.ps) :
    d.missP p = 0 ∧ d.missS p = 0 := by
  have bound := (margins ok.gn ok.mp (ok.rare p hp)).2.1
  obtain ⟨low, high⟩ := squeeze ok hp
  by_cases pos : 0 < d.missP p + d.missS p
  · have := Nat.mul_le_mul_left d.good.length
      (show d.A p + 1 ≤ d.A p + d.missP p + d.missS p by omega)
    omega
  · omega

/-- A missing pqd or qd class would cause an integer deficit in
the upper bound after scaling by the common seat bound. -/
theorem pair_full (ok : d.Valid) {p : P} (hp : p ∈ d.ps) {q : Q} (hq : q ∈ d.qs) :
    d.seats q = d.r q ∧ d.paired p q = d.r q * d.t p q := by
  rcases (summand ok hp hq).2 with gap | done
  · have scale : ∀ u ∈ d.qs, d.E p u * d.m ≤ d.n * d.t p u * d.m :=
      fun u hu => Nat.mul_le_mul_right d.m (summand ok hp hu).1
    have far := total_gap (xs := d.qs) (f := fun u => d.E p u * d.m)
      (g := fun u => d.n * d.t p u * d.m) scale hq gap
    rw [total_mul, total_mul, total_mul_left] at far
    have bound := (margins ok.gn ok.mp (ok.rare p hp)).2.2
    have low := (squeeze ok hp).1
    have lo := Nat.mul_le_mul_left d.good.length
      (show d.A p ≤ d.A p + d.missP p + d.missS p by omega)
    have scaled := Nat.mul_le_mul_right d.m (Nat.le_trans lo low)
    unfold A at bound scaled
    omega
  · exact done

/-- Finite selector rigidity, conditional on the explicit projection
and concentration inequalities in `Valid`. -/
theorem rigidity (ok : d.Valid) : d.Full := by
  obtain ⟨p, hp⟩ := ok.someP
  have pos := (margins ok.gn ok.mp (ok.rare p hp)).1
  obtain ⟨g, hg⟩ := List.exists_mem_of_length_pos pos
  have same := (pattern_use ok hg).1
  have hm := ok.missed
  have ha := ok.activeBound
  refine ⟨by omega, same.symm, ?_, ?_⟩
  · intro q hq
    have eq := (pair_full ok hp hq).1
    have lo := ok.leftover q hq
    exact ⟨by omega, eq⟩
  · intro u hu
    have both := single_full ok hu
    exact ⟨both.1, both.2, fun q hq => (pair_full ok hu hq).2, assignment ok hu⟩

end Projection


/-- Apply rigidity at every surviving base residue. If a base class
is missing, the greedy digit construction produces two different
survivors (`branch`). The prescribed top powers distinguish them
(`distinguish`). These two facts about the arithmetic construction
are explicit inputs here. -/
theorem all_rows {Y : Type} (survives : Y → Prop)
    (proj : Y → Projection P Q W G)
    (baseMissing : Nat)
    (existsBase : ∃ y, survives y)
    (valid : ∀ y, survives y → (proj y).Valid)
    (branch : 0 < baseMissing →
      ∃ y z, survives y ∧ survives z ∧ y ≠ z)
    (distinguish : ∀ y z, survives y → survives z →
      (proj y).active = (proj y).slots →
      (proj z).active = (proj z).slots → y = z) :
    baseMissing = 0 ∧ (∃ y, survives y ∧ (proj y).Full) ∧
      (∀ y, survives y → (proj y).Full) := by
  have every : ∀ y, survives y → (proj y).Full :=
    fun y hy => Projection.rigidity (valid y hy)
  obtain ⟨y, hy⟩ := existsBase
  refine ⟨?_, ⟨y, hy, every y hy⟩, every⟩
  by_cases pos : 0 < baseMissing
  · obtain ⟨u, v, hu, hv, ne⟩ := branch pos
    exact False.elim (ne (distinguish u v hu hv (every u hu).1 (every v hv).1))
  · omega

end Selector


/-!
## A finite moment bound

This replaces the use of exp and Markov's inequality in Section 4 by
an elementary moment estimate. All outcomes have equal weight. For
each q we assume a decomposition into lines along the q coordinate.
On a line, other coordinates contribute the same number of hits.
-/
namespace Selector

variable {P Q W G : Type}

theorem total_append (xs ys : List G) (f : G → Nat) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total, ih, Nat.add_assoc]

theorem total_perm {xs ys : List G} (perm : xs.Perm ys) (f : G → Nat) :
    total xs f = total ys f := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp [total, ih]
  | swap x y xs => simp only [total]; omega
  | trans _ _ ih ij => exact Eq.trans ih ij

theorem total_filter (xs : List G) (keep : G → Bool) (f : G → Nat) :
    total (xs.filter keep) f ≤ total xs f := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    cases h : keep x <;> simp [List.filter, h, total] <;> omega

theorem total_lines {xs : List G} {lines : List (List G)}
    (perm : lines.flatten.Perm xs) {f g : G → Nat}
    (line : ∀ l ∈ lines, total l f ≤ total l g) :
    total xs f ≤ total xs g := by
  rw [← total_perm perm f, ← total_perm perm g]
  clear perm
  induction lines with
  | nil => exact Nat.le_refl _
  | cons l ls ih =>
    rw [List.flatten_cons, total_append, total_append]
    exact Nat.add_le_add (line l (by simp)) (ih (fun w hw => line w (by simp [hw])))

/-- For each fixed p,q, decompose the product space into lines. On
each line there are as many outcomes as available q residues, at most
`pairs` hits from q, and a fixed number of hits from other coordinates. -/
structure Lines (xs : List G) (X hit : G → Nat) (seats pairs : Nat) : Prop where
  partition : ∃ lines : List (List G), lines.flatten.Perm xs ∧
    ∀ l ∈ lines, l.length = seats ∧ total l hit ≤ pairs ∧
      ∃ z : Nat, ∀ g ∈ l, X g = z + hit g

namespace Lines
variable {xs : List G} {X hit : G → Nat} {seats pairs : Nat}

theorem freq (ls : Lines xs X hit seats pairs) (keep : G → Bool) :
    total (xs.filter keep) hit * seats ≤ xs.length * pairs := by
  obtain ⟨lines, perm, info⟩ := ls.partition
  apply Nat.le_trans (Nat.mul_le_mul_right seats (total_filter xs keep hit))
  rw [← total_mul, ← total_const]
  apply total_lines perm
  intro l hl
  obtain ⟨size, cap, _⟩ := info l hl
  rw [total_mul, total_const, size, Nat.mul_comm seats]
  exact Nat.mul_le_mul_right seats cap

/-- The single-coordinate step in the moment recursion. -/
theorem shift {t B : Nat} (ls : Lines xs X hit seats pairs)
    (budget : pairs ≤ seats * t)
    (bounded : ∀ g ∈ xs, hit g ≤ B) (s d : Nat) :
    total xs (fun g => (X g + s)^d * hit g) ≤
      total xs (fun g => (X g + (s+B))^d) * t := by
  obtain ⟨lines, perm, info⟩ := ls.partition
  rw [← total_mul]
  apply total_lines perm
  intro l hl
  obtain ⟨size, cap, z, hz⟩ := info l hl
  have lhs : total l (fun g => (X g + s)^d * hit g) ≤
      total l (fun g => (z+(s+B))^d * hit g) := by
    apply total_mono
    intro g hg
    have eq := hz g hg
    have mem := perm.subset (List.mem_flatten.mpr ⟨l, hl, hg⟩)
    have le := bounded g mem
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
  have rhs : total l (fun _ => (z+(s+B))^d * t) ≤
      total l (fun g => (X g + (s+B))^d * t) := by
    apply total_mono
    intro g hg
    have eq := hz g hg
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
  apply Nat.le_trans lhs
  apply Nat.le_trans _ rhs
  rw [total_mul_left, total_const, size, Nat.mul_left_comm seats]
  exact Nat.mul_le_mul_left _ (Nat.le_trans cap budget)
end Lines

/-- If the q-coordinate terms are at most B and average at most t(q)
on each q-line, the d-th moment of X+s is at most (A+s+dB)^d,
where A is the sum of the t(q). -/
theorem moment (xs : List G) (qs : List Q) (X : G → Nat) (hit : Q → G → Nat)
    (t : Q → Nat) (B : Nat)
    (split : ∀ g, X g = total qs (fun q => hit q g))
    (shift : ∀ q ∈ qs, ∀ s d : Nat,
       total xs (fun g => (X g + s)^d * hit q g) ≤
       total xs (fun g => (X g + (s+B))^d) * t q)
    (s d : Nat) :
    total xs (fun g => (X g + s)^d) ≤ xs.length * (total qs t + s + d*B)^d := by
  induction d generalizing s with
  | zero => simp [total_const]
  | succ d ih =>
    let f (g : G) := (X g + s)^d
    let V := total xs (fun g => (X g + (s+B))^d)
    have parts : total xs (fun g => f g * X g) ≤ V * total qs t := by
      have expand : (fun g => f g * X g) =
          (fun g => total qs (fun q => f g * hit q g)) := by
        funext g
        rw [total_mul_left, split g]
      rw [expand, total_swap xs qs (fun g q => f g * hit q g), ← total_mul_left]
      exact total_mono (f := fun q => total xs (fun g => f g * hit q g))
        (g := fun q => V * t q) (fun q hq => shift q hq s d)
    have extra : total xs f ≤ V := by
      apply total_mono
      intro g _
      exact Nat.pow_le_pow_left (by omega) _
    have step : total xs (fun g => (X g + s)^d.succ) ≤ V * (total qs t + s) := by
      simp only [Nat.pow_succ, Nat.mul_add, total_add, total_mul]
      exact Nat.add_le_add parts (Nat.mul_le_mul_right _ extra)
    have prior : V ≤ xs.length * (total qs t + s + d.succ * B)^d := by
      have ee : total qs t + s + d.succ * B = total qs t + (s+B) + d*B := by
        rw [Nat.succ_mul]
        omega
      rw [ee]
      exact ih (s+B)
    apply Nat.le_trans step
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    exact Nat.mul_le_mul prior (by omega)

/-- A failed threshold test gets weight 2^d. -/
def tail (h d x : Nat) := if h ≤ 100*x then 2^d else 0

theorem markov {xs : List G} {X : G → Nat} {L h d : Nat}
    (pos : 0 < L) (gap : 200 * L ≤ h)
    (bound : total xs (fun g => X g ^ d) ≤ xs.length * L^d) :
    total xs (fun g => tail h d (X g)) ≤ xs.length := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := d) pos)
  apply Nat.le_trans _ bound
  rw [← total_mul]
  apply total_mono
  intro g _
  unfold tail
  split
  · rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  · simp

def keep (ps : List P) (h : P → Nat) (X : P → G → Nat) (g : G) : Bool :=
  ps.all (fun p => decide (100 * X p g < h p))

theorem union_tail (ps : List P) (h : P → Nat) (X : P → G → Nat)
    (xs : List G) (d : Nat)
    (bounds : ∀ p ∈ ps, total xs (fun g => tail (h p) d (X p g)) ≤ xs.length) :
    (xs.length - (xs.filter (keep ps h X)).length) * 2^d ≤ ps.length * xs.length := by
  let bad (g : G) := if keep ps h X g then 0 else 2^d
  have count (ys : List G) : total ys bad + (ys.filter (keep ps h X)).length * 2^d =
      ys.length * 2^d := by
    induction ys with
    | nil => simp [total]
    | cons g ys ih =>
      unfold bad at ih
      cases hk : keep ps h X g <;>
        simp only [bad, hk, total, List.filter, List.length_cons, Bool.false_eq_true,
          if_false, if_true, Nat.succ_mul] <;> omega
  have one : ∀ g ∈ xs, bad g ≤ total ps (fun p => tail (h p) d (X p g)) := by
    intro g _
    unfold bad
    split
    · exact Nat.zero_le _
    · rename_i failed
      unfold keep at failed
      have present : ∃ p ∈ ps, h p ≤ 100 * X p g := by
        apply Classical.byContradiction
        intro none
        apply failed
        apply List.all_eq_true.mpr
        intro p hp
        exact decide_eq_true (Nat.lt_of_not_ge (fun ge => none ⟨p,hp,ge⟩))
      obtain ⟨p, hp, ge⟩ := present
      have gap := total_gap (xs := ps) (f := fun _ => 0)
        (g := fun q => tail (h q) d (X q g)) (d := 2^d)
        (fun _ _ => Nat.zero_le _) hp (by simp [tail, ge])
      simpa only [total_zero, Nat.zero_add] using gap
  have compare := total_mono (xs := xs) (f := bad)
    (g := fun g => total ps (fun p => tail (h p) d (X p g))) one
  rw [total_swap xs ps (fun g p => tail (h p) d (X p g))] at compare
  have up := total_mono (xs := ps)
    (f := fun p => total xs (fun g => tail (h p) d (X p g)))
    (g := fun _ => xs.length) bounds
  rw [total_const] at up
  have how := count xs
  rw [Nat.mul_sub_right_distrib]
  omega

theorem small_exception {bad n Psize A m d : Nat}
    (npos : 0 < n)
    (tails : bad * 2^d ≤ Psize*n)
    (degree : Psize * (A+1) * m < 2^d) :
    bad * (A+1) * m < n := by
  apply Nat.lt_of_mul_lt_mul_right (a := 2^d)
  calc
    _ = (bad * 2^d) * (A+1) * m := by ac_rfl
    _ ≤ (Psize*n) * (A+1) * m := Nat.mul_le_mul_right m (Nat.mul_le_mul_right _ tails)
    _ = n * (Psize * (A+1) * m) := by ac_rfl
    _ < _ := Nat.mul_lt_mul_of_pos_left degree npos

namespace Projection
variable (d : Projection P Q W G)

/-- An elementary input to the finite theorem, with no concentration
hypothesis. Take the full choice list xs, a positive bound B(p) on the
number of classes per pair, and a common moment degree k. In the intended
application k is a sufficiently large constant times log P, and B(p) is
the maximum pair-block size. The last two inequalities are precisely
the numerical conditions used in this version of the proof. -/
structure Grid (xs : List G) (B : P → Nat) (k : Nat) : Prop where
  positive : 0 < xs.length
  count : d.n = xs.length
  selected : d.good = xs.filter (keep d.ps d.h d.X)
  lines : ∀ p ∈ d.ps, ∀ q ∈ d.qs,
    Lines xs (d.X p) (d.hit p q) (d.seats q) (d.paired p q)
  bpos : ∀ p ∈ d.ps, 0 < B p
  degreePos : 0 < k
  bound : ∀ p ∈ d.ps, ∀ q ∈ d.qs, d.paired p q ≤ B p
  scale : ∀ p ∈ d.ps, 200 * (d.A p + k * B p) ≤ d.h p
  degree : ∀ p ∈ d.ps, d.ps.length * (d.A p + 1) * d.m < 2^k

variable {d : Projection P Q W G} {xs : List G} {B : P → Nat} {k : Nat}

private theorem at_most {l : List G} {g : G} (f : G → Nat) (mem : g ∈ l) :
    f g ≤ total l f := by
  have h := total_gap (xs := l) (f := fun _ => 0) (g := f)
    (d := f g) (fun _ _ => Nat.zero_le _) mem (by omega)
  simpa only [total_zero, Nat.zero_add] using h

theorem tail_bound (ok : d.Local) (grid : d.Grid xs B k) {p : P} (hp : p ∈ d.ps) :
    total xs (fun g => tail (d.h p) k (d.X p g)) ≤ xs.length := by
  have pos := Nat.mul_pos grid.degreePos (grid.bpos p hp)
  apply markov (L := d.A p + k * B p) (by omega) (grid.scale p hp)
  have shift : ∀ q ∈ d.qs, ∀ s i : Nat,
      total xs (fun g => (d.X p g + s)^i * d.hit p q g) ≤
      total xs (fun g => (d.X p g + (s+B p))^i) * d.t p q := by
    intro q hq s i
    have row := grid.lines p hp q hq
    apply row.shift
    · have lo := ok.leftover q hq
      exact Nat.le_trans (ok.avail p hp q hq) (Nat.mul_le_mul_right _ (by omega))
    · intro g hg
      obtain ⟨ls, perm, info⟩ := row.partition
      obtain ⟨l, hl, hin⟩ := List.mem_flatten.mp (perm.symm.subset hg)
      exact Nat.le_trans (at_most _ hin)
        (Nat.le_trans (info l hl).2.1 (grid.bound p hp q hq))
  have mom := moment xs d.qs (d.X p) (d.hit p) (d.t p) (B p)
    (fun _ => rfl) shift 0 k
  simpa only [A, Nat.add_zero] using mom

/-- The moment bound and the union bound discharge all the frequency
and concentration assumptions of the abstract rigidity theorem. -/
theorem validate (ok : d.Local) (grid : d.Grid xs B k) : d.Valid := by
  refine ⟨ok, ?_, ?_, ?_, ?_⟩
  · intro p hp g hg
    rw [grid.selected] at hg
    have yes := (List.mem_filter.mp hg).2
    exact of_decide_eq_true (List.all_eq_true.mp yes p hp)
  · intro p hp q hq
    unfold E
    rw [grid.selected, grid.count]
    exact (grid.lines p hp q hq).freq _
  · rw [grid.selected, grid.count]
    exact List.length_filter_le _ _
  · intro p hp
    rw [grid.selected, grid.count]
    have tails := union_tail d.ps d.h d.X xs k
      (fun u hu => tail_bound ok grid hu)
    exact small_exception grid.positive tails (grid.degree p hp)

/-- The selector conclusion from local incidence inequalities and
finite lines, using integer arithmetic throughout. -/
theorem grid_rigidity (ok : d.Local) (grid : d.Grid xs B k) : d.Full :=
  rigidity (validate ok grid)

end Projection
end Selector

#print axioms Selector.Projection.rigidity
#print axioms Selector.all_rows
#print axioms Selector.Projection.grid_rigidity
