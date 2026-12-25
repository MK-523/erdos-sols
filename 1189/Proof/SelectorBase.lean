import Selector

/-!
# Greedy base rows and top powers

An active class allocated to a base digit tests only earlier digits before
forbidding a single value. The digits of each prime are read in increasing
order of significance. A top-power multiplier tests the entire residue for
one prime. The final theorem combines these facts with the finite selector
theorem of Selector.lean.
-/
namespace Selector.Base

/-- A base digit. Only present classes are listed. Each receives the
previous digits in reverse order. Returning none means no restriction
at this prefix. -/
structure Row where
  radix : Nat
  classes : List (List Nat → Option Nat)
  few : classes.length < radix

def forbidden (r : Row) (seen : List Nat) : List Nat :=
  r.classes.filterMap (fun tag => tag seen)

def missing : List Row → Nat
  | [] => 0
  | r :: rs => (r.radix - 1 - r.classes.length) + missing rs

/-- The surviving digit sequences at a prefix. -/
def survives : List Row → List Nat → List Nat → Prop
  | [], _, ys => ys = []
  | _ :: _, _, [] => False
  | r :: rs, seen, y :: ys =>
      y < r.radix ∧ y ∉ forbidden r seen ∧ survives rs (y :: seen) ys

/-- Fewer forbidden values than digit values leave a free choice. -/
theorem fresh {n : Nat} {bad : List Nat} (small : bad.length < n) :
    ∃ i, i < n ∧ i ∉ bad := by
  apply Classical.byContradiction
  intro none
  have every : ∀ i ∈ List.range n, ∃ j ∈ bad, j = i := by
    intro i hi
    have mem : i ∈ bad := Classical.byContradiction
      (fun no => none ⟨i, List.mem_range.mp hi, no⟩)
    exact ⟨i, mem, rfl⟩
  have sat := saturation (ps := bad) (ws := List.range n)
    (fun j i => j = i) List.nodup_range every
    (fun _ _ _ _ _ _ e f => e.symm.trans f) (by simp; omega)
  have eq := sat.1
  rw [List.length_range] at eq
  omega

theorem forbidden_bound (r : Row) (seen : List Nat) :
    (forbidden r seen).length ≤ r.classes.length := by
  unfold forbidden
  exact List.length_filterMap_le _ _

/-- Greedy extension works at any fixed earlier prefix. -/
theorem extend (rs : List Row) (seen : List Nat) :
    ∃ ys, survives rs seen ys := by
  induction rs generalizing seen with
  | nil => exact ⟨[], rfl⟩
  | cons r rs ih =>
    obtain ⟨i, hi, free⟩ := fresh (Nat.lt_of_le_of_lt (forbidden_bound r seen) r.few)
    obtain ⟨ys, good⟩ := ih (i :: seen)
    exact ⟨i :: ys, hi, free, good⟩

/-- At the first missing class we can choose two different digits and
extend them independently. -/
theorem branch (rs : List Row) (seen : List Nat) (gap : 0 < missing rs) :
    ∃ ys zs, survives rs seen ys ∧ survives rs seen zs ∧ ys ≠ zs := by
  induction rs generalizing seen with
  | nil => simp [missing] at gap
  | cons r rs ih =>
    have hlen := forbidden_bound r seen
    obtain ⟨i, hi, free⟩ := fresh (Nat.lt_of_le_of_lt hlen r.few)
    by_cases later : 0 < missing rs
    · obtain ⟨ys, zs, ey, ez, ne⟩ := ih (i :: seen) later
      exact ⟨i :: ys, i :: zs, ⟨hi, free, ey⟩, ⟨hi, free, ez⟩,
        fun eq => ne (List.cons.inj eq).2⟩
    · simp only [missing] at gap
      have room : (i :: forbidden r seen).length < r.radix := by
        rw [List.length_cons]
        omega
      obtain ⟨j, hj, more⟩ := fresh room
      obtain ⟨ys, ey⟩ := extend rs (i :: seen)
      obtain ⟨zs, ez⟩ := extend rs (j :: seen)
      have freej : j ∉ forbidden r seen :=
        fun hit => more (List.mem_cons.mpr (.inr hit))
      have ne : j ≠ i := fun eq => more (List.mem_cons.mpr (.inl eq))
      exact ⟨i :: ys, j :: zs, ⟨hi, free, ey⟩, ⟨hj, freej, ez⟩,
        fun eq => ne (List.cons.inj eq).1.symm⟩

/-- Read all the digits of a single prime as one base-p numeral,
least significant digit first, skipping the other primes. -/
def residue (p : Nat) : List Row → List Nat → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | r :: rs, y :: ys =>
    if r.radix = p then y + p * residue p rs ys else residue p rs ys

/-- Equality at every top prime power determines the digit vector. -/
theorem separate {rs : List Row} {ys zs pre post : List Nat}
    (hy : survives rs pre ys) (hz : survives rs post zs)
    (eq : ∀ r ∈ rs, residue r.radix rs ys = residue r.radix rs zs) :
    ys = zs := by
  induction rs generalizing ys zs pre post with
  | nil => exact Eq.trans hy (Eq.symm hz)
  | cons r rs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      cases zs with
      | nil => contradiction
      | cons z zs =>
        obtain ⟨yl, _, yh⟩ := hy
        obtain ⟨zl, _, zh⟩ := hz
        have h := eq r (by simp)
        simp only [residue, if_true] at h
        have same := congrArg (fun n => n % r.radix) h
        simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt yl, Nat.mod_eq_of_lt zl] at same
        subst z
        have rest := Nat.eq_of_mul_eq_mul_left (show 0 < r.radix by omega)
          (Nat.add_left_cancel h)
        refine congrArg (fun l => y :: l) (ih yh zh ?_)
        intro s hs
        by_cases e : r.radix = s.radix
        · rw [← e]
          exact rest
        · have step := eq s (by simp [hs])
          simpa only [residue, if_neg e] using step


/-- One Hd class. A missing prescribed class has no target residue.
An ordinary multiplier can use an arbitrary base test. -/
inductive Gate where
  | top (prime : Nat) (target : Option Nat)
  | other (test : List Nat → Bool)

def accepts (rs : List Row) (ys : List Nat) : Gate → Bool
  | .top p t => decide (t = some (residue p rs ys))
  | .other test => test ys

def active (rs : List Row) (ys : List Nat) (gates : List Gate) :=
  (gates.filter (accepts rs ys)).length

def Prescribed (rs : List Row) (gates : List Gate) : Prop :=
  ∀ r ∈ rs, ∃ t, Gate.top r.radix t ∈ gates

theorem unique_survivor {rs : List Row} {gates : List Gate}
    (tags : Prescribed rs gates) {ys zs : List Nat}
    (hy : survives rs [] ys) (hz : survives rs [] zs)
    (ay : active rs ys gates = gates.length)
    (az : active rs zs gates = gates.length) : ys = zs := by
  apply separate hy hz
  intro r hr
  obtain ⟨t, ht⟩ := tags r hr
  have left := List.length_filter_eq_length_iff.mp ay _ ht
  have right := List.length_filter_eq_length_iff.mp az _ ht
  simp only [accepts, decide_eq_true_eq] at left right
  exact Option.some.inj (left.symm.trans right)

/-- The finite conclusion with greedy branching and the top-power
separation obtained from explicit rows and tests. The input projection
still has to be produced from the original congruences. -/
theorem rigidity {P Q W G : Type}
    (rs : List Row) (gates : List Gate) (tags : Prescribed rs gates)
    (proj : List Nat → Projection P Q W G)
    (incidence : ∀ ys, survives rs [] ys →
      (proj ys).active = active rs ys gates ∧
      (proj ys).slots = gates.length ∧
      (proj ys).Local ∧
      ∃ xs B k, (proj ys).Grid xs B k) :
    missing rs = 0 ∧ (∃ ys, survives rs [] ys ∧ (proj ys).Full) ∧
      (∀ ys, survives rs [] ys → (proj ys).Full) := by
  apply all_rows (survives rs []) proj (missing rs) (extend rs [])
  · intro ys hy
    obtain ⟨_, _, ok, xs, B, k, grid⟩ := incidence ys hy
    exact Projection.validate ok grid
  · exact branch rs []
  · intro ys zs hy hz ay az
    obtain ⟨ey, sy, _⟩ := incidence ys hy
    obtain ⟨ez, sz, _⟩ := incidence zs hz
    exact unique_survivor tags hy hz (ey.symm.trans (ay.trans sy))
      (ez.symm.trans (az.trans sz))

end Selector.Base

#print axioms Selector.Base.rigidity

namespace Selector.Digits

/-- A single psd slot. It looks at one selector coordinate and,
if active, forbids one p-value. An inactive slot has value none. -/
structure Trigger (S : Type) where
  axis : S
  target : Nat
  value : Option Nat

variable {S : Type} [DecidableEq S]

def triggered (w : S → Nat) (t : Trigger S) : Option Nat :=
  if w t.axis = t.target then t.value else none

def removed (ts : List (Trigger S)) (w : S → Nat) :=
  ts.filterMap (triggered w)

def lost (ts : List (Trigger S)) :=
  (ts.filter (fun t => t.value.isNone)).length

def load (ts : List (Trigger S)) (s : S) :=
  (ts.filter (fun t => decide (t.axis = s))).length

omit [DecidableEq S] in
theorem capacity (ts : List (Trigger S)) (w : S → Nat) :
    (removed ts w).length + lost ts ≤ ts.length := by
  induction ts with
  | nil => simp [removed, lost]
  | cons t ts ih =>
    unfold removed lost at *
    cases val : t.value <;> by_cases eq : w t.axis = t.target <;>
      simp [List.filterMap, triggered, List.filter, val, eq] <;> omega

/-- Different patterns cannot simultaneously use a slot looking at
a selector coordinate on which they disagree. -/
theorem disagreement (ts : List (Trigger S)) {w v : S → Nat} {s : S}
    (diff : w s ≠ v s) :
    (removed ts w).length + (removed ts v).length + load ts s ≤ 2 * ts.length := by
  induction ts with
  | nil => simp [removed, load]
  | cons t ts ih =>
    have ex : t.axis = s → w t.axis = t.target → v t.axis = t.target → False := by
      intro eq first second
      rw [eq] at first second
      exact diff (first.trans second.symm)
    unfold removed load at *
    cases val : t.value <;> by_cases e : t.axis = s <;>
      by_cases ew : w t.axis = t.target <;> by_cases ev : v t.axis = t.target <;>
      first
      | exact False.elim (ex e ew ev)
      | simp only [List.filterMap, triggered, ew, ev, if_true, if_false, val] <;>
          simp [List.filter, e] <;> omega

theorem separate (ts : List (Trigger S)) (balanced : ∀ s, ts.length / 20 ≤ load ts s)
    {w v : S → Nat} (ne : w ≠ v) :
    (removed ts w).length + (removed ts v).length + ts.length / 20 ≤ 2 * ts.length := by
  have dif : ∃ s, w s ≠ v s := by
    apply Classical.byContradiction
    intro no
    apply ne
    exact funext (fun s => Classical.byContradiction (fun h => no ⟨s, h⟩))
  obtain ⟨s, diff⟩ := dif
  have := disagreement ts diff
  have lag := balanced s
  omega

/-- If every simultaneous choice meets a forbidden value, at least
one coordinate receives at least as many hits as its width. -/
theorem blocked {P : Type} (ps : List P) (width : P → Nat)
    (bad : P → List Nat)
    (cover : ∀ pick : P → Nat, (∀ p ∈ ps, pick p < width p) →
      ∃ p ∈ ps, pick p ∈ bad p) :
    ∃ p ∈ ps, width p ≤ (bad p).length := by
  classical
  apply Classical.byContradiction
  intro none
  have pickable : ∀ p, ∃ i, p ∈ ps → i < width p ∧ i ∉ bad p := by
    intro p
    by_cases hp : p ∈ ps
    · have h : (bad p).length < width p :=
        Nat.lt_of_not_ge (fun no => none ⟨p, hp, no⟩)
      obtain ⟨i, hi⟩ := Base.fresh h
      exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun mem => False.elim (hp mem)⟩
  let pick := fun p => Classical.choose (pickable p)
  have allowed : ∀ p ∈ ps, pick p < width p ∧ pick p ∉ bad p :=
    fun p hp => Classical.choose_spec (pickable p) hp
  obtain ⟨p, hp, hit⟩ := cover pick (fun p hp => (allowed p hp).1)
  exact (allowed p hp).2 hit
end Selector.Digits

namespace Selector.Digits
variable {P Q S G : Type} [DecidableEq S]

/-- Remove at most one distinct value per listed class. The forbidden
list can have repetitions. -/
theorem avoided {U : Type} [DecidableEq U] (values bad : List U)
    (nd : values.Nodup) :
    values.length ≤ (values.filter (fun x => !(bad.contains x))).length + bad.length := by
  let banned := fun x => bad.contains x
  have split := (List.filter_append_perm banned values).length_eq
  rw [List.length_append] at split
  have small : (values.filter banned).length ≤ bad.length := by
    by_cases h : bad.length ≤ (values.filter banned).length
    · have every : ∀ w ∈ values.filter banned, ∃ p ∈ bad, p = w := by
        intro w hw
        have mem := (List.mem_filter.mp hw).2
        exact ⟨w, by simpa [banned] using mem, rfl⟩
      exact Nat.le_of_eq (saturation (fun p w => p = w) (nd.filter banned) every
        (fun _ _ _ _ _ _ e f => e.symm.trans f) h).1.symm
    · omega
  unfold banned at *
  omega

/-- More explicit input for the projected counts. The active selector
classes per p and the unary and pair hits are represented by lists.
The cover field now tests actual simultaneous choices of p-values. -/
structure Inventory (d : Projection P Q (S → Nat) G) where
  someP : ∃ p, p ∈ d.ps
  distinct : d.ws.Nodup
  activeBound : d.active ≤ d.slots
  patterns : List (S → Nat)
  complete : patterns.length = d.ps.length + d.slots
  nd : patterns.Nodup
  excluded : List (S → Nat)
  gateCount : excluded.length = d.active
  misses : ∀ w ∈ patterns, w ∈ d.ws ∨ w ∈ excluded
  width : P → Nat
  unary : P → List Nat
  tags : P → List (Trigger S)
  extra : P → G → List Nat
  tall : ∀ p ∈ d.ps, 40 ≤ d.h p
  count : ∀ p ∈ d.ps, (tags p).length = d.h p
  dead : ∀ p ∈ d.ps, lost (tags p) = d.missS p
  balanced : ∀ p ∈ d.ps, ∀ s, (tags p).length / 20 ≤ load (tags p) s
  matched : ∀ p ∈ d.ps, ∀ w ∈ d.ws, (removed (tags p) w).length = d.C p w
  raw : ∀ p ∈ d.ps, (unary p).length + d.h p + d.A p + d.missP p = width p
  added : ∀ p ∈ d.ps, ∀ g ∈ d.good, (extra p g).length ≤ d.X p g
  covers : ∀ g ∈ d.good, ∀ w ∈ d.ws,
    ∀ pick : P → Nat, (∀ p ∈ d.ps, pick p < width p) →
      ∃ p ∈ d.ps, pick p ∈ unary p ++ removed (tags p) w ++ extra p g
  rpos : ∀ q ∈ d.qs, 0 < d.r q
  tpos : ∀ p ∈ d.ps, ∀ q ∈ d.qs, 0 < d.t p q
  qsize : Q → Nat
  qtags : Q → List Nat
  qcount : ∀ q ∈ d.qs, (qtags q).length + d.r q + d.missQ q = qsize q
  qfree : ∀ q ∈ d.qs, d.seats q =
    ((List.range (qsize q)).filter (fun i => !((qtags q).contains i))).length
  maxWidth : ∀ q ∈ d.qs, qsize q ≤ d.m
  avail : ∀ p ∈ d.ps, ∀ q ∈ d.qs, d.paired p q ≤ d.r q * d.t p q
  mp : 0 < d.m

theorem Inventory.project {d : Projection P Q (S → Nat) G} (i : Inventory d) :
    d.Local := by
  refine ⟨i.someP, i.distinct, i.activeBound, ?_, ?_, i.tall, ?_, ?_,
    i.rpos, i.tpos, ?_, ?_, i.avail, i.mp⟩
  · have mem : ∀ w ∈ i.patterns, ∃ x ∈ d.ws ++ i.excluded, x = w :=
      fun w hw => ⟨w, List.mem_append.mpr (i.misses w hw), rfl⟩
    rw [← i.complete, ← i.gateCount, ← List.length_append]
    by_cases h : (d.ws ++ i.excluded).length ≤ i.patterns.length
    · exact Nat.le_of_eq (saturation (fun x w => x = w) i.nd mem
        (fun _ _ _ _ _ _ e f => e.symm.trans f) h).1.symm
    · omega
  · intro g hg w hw
    obtain ⟨p, hp, used⟩ := blocked d.ps i.width
      (fun p => i.unary p ++ removed (i.tags p) w ++ i.extra p g) (i.covers g hg w hw)
    refine ⟨p, hp, ?_⟩
    rw [List.length_append, List.length_append, i.matched p hp w hw] at used
    have raw := i.raw p hp
    have other := i.added p hp g hg
    unfold Projection.Needed
    omega
  · intro p hp w hw
    rw [← i.matched p hp w hw, ← i.dead p hp, ← i.count p hp]
    exact capacity _ _
  · intro p hp w hw v hv ne
    rw [← i.matched p hp w hw, ← i.matched p hp v hv, ← i.count p hp]
    exact separate _ (i.balanced p hp) ne
  · intro q hq
    have avoid := avoided (List.range (i.qsize q)) (i.qtags q) List.nodup_range
    rw [List.length_range, ← i.qfree q hq] at avoid
    have := i.qcount q hq
    omega
  · intro q hq
    rw [i.qfree q hq]
    apply Nat.le_trans (List.length_filter_le _ _)
    rw [List.length_range]
    exact i.maxWidth q hq

/-- Combine the greedy digit argument, the explicit selector tests,
and the finite concentration bound. -/
theorem rigidity (rs : List Base.Row) (gates : List Base.Gate)
    (tags : Base.Prescribed rs gates) (proj : List Nat → Projection P Q (S → Nat) G)
    (incidence : ∀ ys, Base.survives rs [] ys →
      (proj ys).active = Base.active rs ys gates ∧
      (proj ys).slots = gates.length ∧
      Nonempty (Inventory (proj ys)) ∧
      ∃ xs B k, (proj ys).Grid xs B k) :
    Base.missing rs = 0 ∧ (∃ ys, Base.survives rs [] ys ∧ (proj ys).Full) ∧
      (∀ ys, Base.survives rs [] ys → (proj ys).Full) := by
  apply Base.rigidity rs gates tags proj
  intro ys hy
  obtain ⟨active, slots, ⟨i⟩, rest⟩ := incidence ys hy
  exact ⟨active, slots, i.project, rest⟩

end Selector.Digits

#print axioms Selector.Digits.rigidity
