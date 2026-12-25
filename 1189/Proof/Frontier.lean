import Std

/-!
# Hit-set automaton on finite products

A label specifies a box by prescribing one value on each coordinate in
its support. A coordinate is given by its alphabet size and the mask of
labels that prescribe a value. The proof is independent of the source of
these supports, so it applies to arbitrary finite products.

The frontier is stored by its dominance closure. Each state is the
upward closure of a family of hit sets. No minimization of row sets,
or tie breaking between equivalent states, is required.
-/

namespace HitFrontier
variable {k : Nat}

structure Digit (k : Nat) where
  radix : Nat
  positive : 0 < radix
  active : Fin k → Bool

/-- All product coordinates, including the unconstrained ones. -/
def Row : List (Digit k) → Type
  | [] => Unit
  | d :: ds => Fin d.radix × Row ds

/-- The arbitrary coordinates of `a` outside a label's support are ignored. -/
def Hit : (ds : List (Digit k)) → Row ds → Row ds → Fin k → Prop
  | [], _, _, _ => True
  | d :: ds, a, x, i =>
      (d.active i = true → a.1 = x.1) ∧ Hit ds a.2 x.2 i

abbrev Assignment (ds : List (Digit k)) := Fin k → Row ds
abbrev Mask (k : Nat) := Fin k → Prop
abbrev State (k : Nat) := Mask k → Prop

def Covers (ds : List (Digit k)) (a : Assignment ds) (S : Mask k) : Prop :=
  ∀ x : Row ds, ∃ i, S i ∧ Hit ds (a i) x i

def AllLabels (k : Nat) : Mask k := fun _ => True

def Coverable (ds : List (Digit k)) : Prop :=
  ∃ a : Assignment ds, Covers ds a (AllLabels k)

/-- Every proper subfamily fails, with fresh choices allowed throughout. -/
def Irreducible (ds : List (Digit k)) : Prop :=
  Coverable ds ∧ ∀ (S : Mask k) (a : Assignment ds), Covers ds a S → ∀ i, S i

/-- A private row for label i hits that label and no other. -/
def Private (ds : List (Digit k)) (a : Assignment ds) (i : Fin k) : Prop :=
  ∃ x : Row ds, Hit ds (a i) x i ∧ ∀ j, Hit ds (a j) x j → j = i

/-- Every successful realization needs private rows for every label. -/
theorem irreducible_iff_private (ds : List (Digit k)) :
    Irreducible ds ↔ Coverable ds ∧
      ∀ a : Assignment ds, Covers ds a (AllLabels k) → ∀ i, Private ds a i := by
  classical
  constructor
  · rintro ⟨hcov, hmin⟩
    refine ⟨hcov, ?_⟩
    intro a ha i
    apply Classical.byContradiction
    intro h
    have hdel : Covers ds a (fun j => j ≠ i) := by
      intro x
      apply Classical.byContradiction
      intro hbad
      have only : ∀ j, Hit ds (a j) x j → j = i := by
        intro j hj
        apply Classical.byContradiction
        intro hne
        exact hbad ⟨j, hne, hj⟩
      obtain ⟨j, _, hj⟩ := ha x
      have heq := only j hj
      subst j
      exact h ⟨x, hj, only⟩
    exact hmin _ a hdel i rfl
  · rintro ⟨hcov, hp⟩
    refine ⟨hcov, ?_⟩
    intro S a ha i
    have hfull : Covers ds a (AllLabels k) := by
      intro x
      obtain ⟨j, _, hj⟩ := ha x
      exact ⟨j, trivial, hj⟩
    obtain ⟨x, _, hx⟩ := hp a hfull i
    obtain ⟨j, hS, hj⟩ := ha x
    exact (hx j hj) ▸ hS

/-- Upward closure of all actual row hit sets. -/
def Hits (ds : List (Digit k)) (a : Assignment ds) : State k :=
  fun U => ∃ x : Row ds, ∀ i, Hit ds (a i) x i → U i

/-- The family of minimal hit sets of F dominates that of G. -/
def Dominates (F G : State k) : Prop := ∀ U, F U → G U

/-- Preimage of a target mask after one new digit and a row value b. -/
def liftMask (d : Digit k) (c : Fin k → Fin d.radix)
    (b : Fin d.radix) (U : Mask k) : Mask k :=
  fun i => (d.active i = true → c i = b) → U i

/-- One common labeling of the new digit, with all possible row values. -/
def step (d : Digit k) (c : Fin k → Fin d.radix) (F : State k) : State k :=
  fun U => ∃ b, F (liftMask d c b U)

theorem step_mono (d : Digit k) (c : Fin k → Fin d.radix)
    {F G : State k} (h : Dominates F G) :
    Dominates (step d c F) (step d c G) := by
  rintro U ⟨b, hb⟩
  exact ⟨b, h _ hb⟩

/-- Coordinate assignments are partitions into (possibly empty) fibers.
Only the family of fibers matters. -/
theorem step_invariant (d : Digit k) (c c' : Fin k → Fin d.radix)
    (h : ∀ b, ∃ b', ∀ i, d.active i = true → (c i = b ↔ c' i = b'))
    (F : State k) : Dominates (step d c F) (step d c' F) := by
  rintro U ⟨b, hb⟩
  obtain ⟨b', he⟩ := h b
  have heq : liftMask d c b U = liftMask d c' b' U := by
    funext i
    apply propext
    constructor
    · intro h₁ h₂
      exact h₁ (fun hi => (he i hi).mpr (h₂ hi))
    · intro h₁ h₂
      exact h₁ (fun hi => (he i hi).mp (h₂ hi))
  exact ⟨b', heq ▸ hb⟩

/-- A closed frontier represents all states dominated by some available one. -/
def frontier : List (Digit k) → State k → Prop
  | [], G => Dominates (fun U => ∀ i, U i) G
  | d :: ds, G => ∃ (F : State k) (c : Fin k → Fin d.radix),
      frontier ds F ∧ Dominates (step d c F) G

theorem hits_step (d : Digit k) (ds : List (Digit k))
    (a : Assignment (d :: ds)) :
    Hits (d :: ds) a =
      step d (fun i => (a i).1) (Hits ds (fun i => (a i).2)) := by
  funext U
  apply propext
  constructor
  · rintro ⟨⟨b, x⟩, h⟩
    refine ⟨b, x, ?_⟩
    intro i htail hhead
    exact h i ⟨hhead, htail⟩
  · rintro ⟨b, x, h⟩
    refine ⟨(b, x), ?_⟩
    intro i hi
    exact h i hi.2 hi.1

theorem frontier_spec (ds : List (Digit k)) (G : State k) :
    frontier ds G ↔ ∃ a : Assignment ds, Dominates (Hits ds a) G := by
  induction ds generalizing G with
  | nil =>
    constructor
    · intro h
      refine ⟨fun _ => (), ?_⟩
      rintro U ⟨_, hu⟩
      exact h U (fun i => hu i trivial)
    · rintro ⟨a, ha⟩
      exact fun U hu => ha U ⟨(), fun i _ => hu i⟩
  | cons d ds ih =>
    rw [frontier]
    constructor
    · rintro ⟨F, c, hf, hg⟩
      obtain ⟨a, ha⟩ := (ih F).mp hf
      let a' : Assignment (d :: ds) := fun i => (c i, a i)
      refine ⟨a', ?_⟩
      rw [hits_step d ds a']
      exact fun U hu => hg U (step_mono d c ha U hu)
    · rintro ⟨a, ha⟩
      rw [hits_step] at ha
      refine ⟨Hits ds (fun i => (a i).2), fun i => (a i).1, ?_, ha⟩
      exact (ih _).mpr ⟨fun i => (a i).2, fun _ h => h⟩

/-- The upward closure of the singletons. -/
def Singletons (k : Nat) : State k := fun U => ∃ i, U i

theorem hits_cover (ds : List (Digit k)) (a : Assignment ds) :
    Dominates (Hits ds a) (Singletons k) ↔ Covers ds a (AllLabels k) := by
  constructor
  · intro h x
    obtain ⟨i, hi⟩ := h (fun i => Hit ds (a i) x i) ⟨x, fun _ hu => hu⟩
    exact ⟨i, trivial, hi⟩
  · rintro h U ⟨x, hx⟩
    obtain ⟨i, _, hi⟩ := h x
    exact ⟨i, hx i hi⟩

theorem frontier_cover (ds : List (Digit k)) :
    frontier ds (Singletons k) ↔ Coverable ds := by
  rw [frontier_spec]
  exact exists_congr (fun a => hits_cover ds a)

/-- Acceptance means that the maximal frontier consists of the singleton
family alone. Expressing it by closure also handles the empty alphabet of labels. -/
def Accepts (ds : List (Digit k)) : Prop :=
  ∀ G, frontier ds G ↔ Dominates (Singletons k) G

theorem accepts_iff_irreducible (ds : List (Digit k)) :
    Accepts ds ↔ Irreducible ds := by
  classical
  constructor
  · intro h
    have hcov := (frontier_cover ds).mp ((h _).mpr (fun _ hu => hu))
    refine ⟨hcov, ?_⟩
    intro S a ha i
    have hdom : Dominates (Singletons k) (Hits ds a) :=
      (h _).mp ((frontier_spec ds _).mpr ⟨a, fun _ hu => hu⟩)
    obtain ⟨x, hx⟩ := hdom (fun j => j = i) ⟨i, rfl⟩
    obtain ⟨j, hj, hh⟩ := ha x
    exact (hx j hh) ▸ hj
  · rintro ⟨hcov, hmin⟩ G
    constructor
    · intro h
      obtain ⟨a, ha⟩ := (frontier_spec ds G).mp h
      rintro U ⟨i, hi⟩
      apply ha U
      apply Classical.byContradiction
      intro hx
      have hc : Covers ds a (fun j => ¬U j) := by
        intro x
        apply Classical.byContradiction
        intro hn
        apply hx
        refine ⟨x, ?_⟩
        intro j hj
        apply Classical.byContradiction
        intro hnU
        exact hn ⟨j, hnU, hj⟩
      exact hmin _ a hc i hi
    · intro h
      obtain ⟨a, ha⟩ := hcov
      exact (frontier_spec ds G).mpr
        ⟨a, fun U hu => h U ((hits_cover ds a).mpr ha U hu)⟩

theorem accepts_iff_all_private (ds : List (Digit k)) :
    Accepts ds ↔ Coverable ds ∧
      ∀ a : Assignment ds, Covers ds a (AllLabels k) → ∀ i, Private ds a i :=
  (accepts_iff_irreducible ds).trans (irreducible_iff_private ds)

end HitFrontier

/-!
## Executable version

The code below uses only lists and Booleans. It prunes twice, first
within a state by removing nonminimal row masks, and then across states
by dominance. The proof identifies the result with the mathematical
frontier above.
-/
namespace HitFrontier
variable {k : Nat}

def thin {α : Type} (r : α → α → Bool) : List α → List α
  | [] => []
  | a :: xs =>
      let ys := thin r xs
      if ys.any (fun b => r b a) then ys
      else a :: ys.filter (fun b => !(r a b))

theorem thin_subset {α : Type} (r : α → α → Bool)
    (xs : List α) (a : α) (ha : a ∈ thin r xs) : a ∈ xs := by
  induction xs with
  | nil => simp [thin] at ha
  | cons s xs ih =>
    simp only [thin] at ha
    split at ha
    · exact List.mem_cons.mpr (.inr (ih ha))
    · rcases List.mem_cons.mp ha with h | h
      · exact List.mem_cons.mpr (.inl h)
      · exact List.mem_cons.mpr (.inr (ih (List.mem_filter.mp h).1))

theorem thin_rep {α : Type} (r : α → α → Bool)
    (refl : ∀ a, r a a = true)
    (trans : ∀ a b c, r a b = true → r b c = true → r a c = true)
    (xs : List α) (a : α) (ha : a ∈ xs) : ∃ b ∈ thin r xs, r b a = true := by
  induction xs with
  | nil => simp at ha
  | cons s xs ih =>
    rw [thin]
    by_cases h : (thin r xs).any (fun b => r b s) = true
    · simp only [h, if_true]
      rcases List.mem_cons.mp ha with h' | h'
      · subst a
        exact List.any_eq_true.mp h
      · exact ih h'
    · simp only [h]
      rcases List.mem_cons.mp ha with h' | h'
      · subst a
        exact ⟨s, List.mem_cons_self, refl s⟩
      · obtain ⟨b, hb, hr⟩ := ih h'
        by_cases hsb : r s b = true
        · exact ⟨s, List.mem_cons_self, trans s b a hsb hr⟩
        · exact ⟨b, List.mem_cons.mpr (.inr (List.mem_filter.mpr
            ⟨hb, by simp [hsb]⟩)), hr⟩

abbrev Bits (k : Nat) := Fin k → Bool
abbrev Table (k : Nat) := List (Bits k)

def sub (a b : Bits k) : Bool :=
  (List.finRange k).all (fun i => decide (a i = true → b i = true))

theorem sub_iff (a b : Bits k) :
    sub a b = true ↔ ∀ i, a i = true → b i = true := by
  simp only [sub, List.all_eq_true, decide_eq_true_eq, List.mem_finRange, true_implies]

def promote (t : Table k) : State k :=
  fun U => ∃ a ∈ t, ∀ i, a i = true → U i

theorem promote_thin (t : Table k) : promote (thin sub t) = promote t := by
  funext U
  apply propext
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨a, thin_subset _ _ _ ha, h⟩
  · rintro ⟨a, ha, h⟩
    have refl : ∀ a : Bits k, sub a a = true :=
      fun a => (sub_iff _ _).mpr (fun _ hi => hi)
    have trans : ∀ a b c : Bits k, sub a b = true → sub b c = true → sub a c = true := by
      intro a b c hab hbc
      exact (sub_iff _ _).mpr (fun i hi =>
        (sub_iff _ _).mp hbc i ((sub_iff _ _).mp hab i hi))
    obtain ⟨b, hb, hr⟩ := thin_rep sub refl trans t a ha
    exact ⟨b, hb, fun i hi => h i ((sub_iff _ _).mp hr i hi)⟩

def better (t u : Table k) : Bool :=
  t.all (fun a => u.any (fun b => sub b a))

theorem better_iff (t u : Table k) :
    better t u = true ↔ Dominates (promote t) (promote u) := by
  rw [better, List.all_eq_true]
  constructor
  · rintro h U ⟨a, ha, hU⟩
    obtain ⟨b, hb, hsub⟩ := List.any_eq_true.mp (h a ha)
    exact ⟨b, hb, fun i hi => hU i ((sub_iff _ _).mp hsub i hi)⟩
  · intro h a ha
    obtain ⟨b, hb, hsub⟩ := h (fun i => a i = true) ⟨a, ha, fun _ hi => hi⟩
    exact List.any_eq_true.mpr ⟨b, hb, (sub_iff _ _).mpr hsub⟩

theorem better_rep (ts : List (Table k)) (a : Table k) (ha : a ∈ ts) :
    ∃ b ∈ thin better ts, Dominates (promote b) (promote a) := by
  have refl : ∀ t : Table k, better t t = true :=
    fun t => (better_iff _ _).mpr (fun _ h => h)
  have trans : ∀ a b c : Table k,
      better a b = true → better b c = true → better a c = true := by
    intro a b c hab hbc
    exact (better_iff _ _).mpr (fun U h =>
      (better_iff _ _).mp hbc U ((better_iff _ _).mp hab U h))
  obtain ⟨b, hb, hr⟩ := thin_rep better refl trans ts a ha
  exact ⟨b, hb, (better_iff _ _).mp hr⟩

def colorings (n : Nat) : (k : Nat) → List (Fin k → Fin n)
  | 0 => [Fin.elim0]
  | k+1 => (colorings n k).flatMap fun f =>
      List.ofFn (fun j : Fin n => fun i : Fin (k+1) => Fin.cases j f i)

theorem colorings_complete {n : Nat} (f : Fin k → Fin n) : f ∈ colorings n k := by
  induction k with
  | zero =>
    have he : f = Fin.elim0 := funext (fun i => Fin.elim0 i)
    exact List.mem_singleton.mpr he
  | succ k ih =>
    rw [colorings, List.mem_flatMap]
    refine ⟨fun i => f i.succ, ih _, List.mem_ofFn.mpr ⟨f 0, ?_⟩⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rfl

def restrictRow (d : Digit k) (c : Fin k → Fin d.radix)
    (a : Bits k) (b : Fin d.radix) : Bits k :=
  fun i => a i && decide (d.active i = true → c i = b)

def advance (d : Digit k) (c : Fin k → Fin d.radix) (t : Table k) : Table k :=
  thin sub (t.flatMap (fun a => List.ofFn (restrictRow d c a)))

theorem advance_spec (d : Digit k) (c : Fin k → Fin d.radix) (t : Table k) :
    promote (advance d c t) = step d c (promote t) := by
  rw [advance, promote_thin]
  funext U
  apply propext
  constructor
  · rintro ⟨m, hm, h⟩
    obtain ⟨a, ha, hg⟩ := List.mem_flatMap.mp hm
    obtain ⟨b, rfl⟩ := List.mem_ofFn.mp hg
    refine ⟨b, a, ha, ?_⟩
    intro i hi hc
    exact h i (by
      simp only [restrictRow, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hi, hc⟩)
  · rintro ⟨b, a, ha, h⟩
    refine ⟨restrictRow d c a b, List.mem_flatMap.mpr
      ⟨a, ha, List.mem_ofFn.mpr ⟨b, rfl⟩⟩, ?_⟩
    intro i hi
    simp only [restrictRow, Bool.and_eq_true, decide_eq_true_eq] at hi
    exact h i hi.1 hi.2

def run : List (Digit k) → List (Table k)
  | [] => [[fun _ => true]]
  | d :: ds => thin better ((run ds).flatMap fun t =>
      (colorings d.radix k).map (fun c => advance d c t))

theorem run_spec (ds : List (Digit k)) (G : State k) :
    frontier ds G ↔ ∃ t ∈ run ds, Dominates (promote t) G := by
  induction ds generalizing G with
  | nil =>
    have heq : promote ([fun _ => true] : Table k) = (fun U => ∀ i, U i) := by
      funext U
      simp [promote]
    simp [frontier, run, heq]
  | cons d ds ih =>
    rw [frontier, run]
    constructor
    · rintro ⟨F, c, hf, hg⟩
      obtain ⟨t, ht, hd⟩ := (ih F).mp hf
      have hmem : advance d c t ∈ ((run ds).flatMap fun u =>
          (colorings d.radix k).map (fun c' => advance d c' u)) :=
        List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨c, colorings_complete c, rfl⟩⟩
      obtain ⟨u, hu, hdom⟩ := better_rep _ _ hmem
      rw [advance_spec] at hdom
      exact ⟨u, hu, fun U h => hg U (step_mono d c hd U (hdom U h))⟩
    · rintro ⟨t, ht, hd⟩
      obtain ⟨u, hu, hr⟩ := List.mem_flatMap.mp (thin_subset _ _ _ ht)
      obtain ⟨c, _, he⟩ := List.mem_map.mp hr
      subst t
      rw [advance_spec] at hd
      exact ⟨promote u, c, (ih _).mpr ⟨u, hu, fun _ h => h⟩, hd⟩

end HitFrontier

namespace HitFrontier
variable {k : Nat}

def target (k : Nat) : Table k :=
  List.ofFn (fun i : Fin k => fun j : Fin k => decide (j = i))

theorem target_spec : promote (target k) = Singletons k := by
  funext U
  apply propext
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨i, he⟩ := List.mem_ofFn.mp ha
    subst a
    exact ⟨i, h i (by simp)⟩
  · rintro ⟨i, hi⟩
    refine ⟨fun j => decide (j = i), List.mem_ofFn.mpr ⟨i, rfl⟩, ?_⟩
    intro j he
    have hji : j = i := of_decide_eq_true he
    exact hji.symm ▸ hi

def canCover (ds : List (Digit k)) : Bool :=
  (run ds).any fun t => better t (target k)

theorem canCover_iff (ds : List (Digit k)) :
    canCover ds = true ↔ Coverable ds := by
  rw [← frontier_cover, run_spec]
  simp only [canCover, List.any_eq_true, better_iff, target_spec]

/-- The two tests use the same pruned frontier. Neither requires rerunning
the algorithm on any deleted subfamily. -/
def check (ds : List (Digit k)) : Bool :=
  let ts := run ds
  let goal := target k
  ts.any (fun t => better t goal) && ts.all (fun t => better goal t)

theorem check_iff (ds : List (Digit k)) :
    check ds = true ↔ Irreducible ds := by
  rw [← accepts_iff_irreducible]
  simp only [check, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    better_iff, target_spec]
  constructor
  · rintro ⟨⟨t, ht, h₁⟩, h₂⟩ G
    constructor
    · intro h
      obtain ⟨u, hu, hd⟩ := (run_spec ds G).mp h
      exact fun U hU => hd U (h₂ u hu U hU)
    · intro h
      exact (run_spec ds G).mpr ⟨t, ht, fun U hU => h U (h₁ U hU)⟩
  · intro h
    refine ⟨(run_spec ds _).mp ((h _).mpr (fun _ hU => hU)), ?_⟩
    intro t ht
    exact (h _).mp ((run_spec ds _).mpr ⟨t, ht, fun _ hU => hU⟩)

theorem check_iff_all_private (ds : List (Digit k)) :
    check ds = true ↔ Coverable ds ∧
      ∀ a : Assignment ds, Covers ds a (AllLabels k) → ∀ i, Private ds a i :=
  (check_iff ds).trans (irreducible_iff_private ds)

end HitFrontier

#print axioms HitFrontier.check_iff
#print axioms HitFrontier.check_iff_all_private
#print axioms HitFrontier.canCover_iff
