import Tower
import Sizes

namespace Square.Aff
open E552.Gap CharTwoField Quadratic

/-- Directions are slopes, with none denoting the vertical direction. -/
inductive Point (K : Type) where
  | aff (x y : K)
  | ideal (d : Option K)

inductive Line (K : Type) where
  | line (d : Option K) (b : K)
  | horizon

open Point Line

variable {K : Type} {k : Nat}

section Counting
variable {A B C : Type} {n m : Nat} {p : B → Prop}

theorem parametrized (s : Size (fun _ : A => True) n) (f : A → B)
    (i : Inj f) (spec : ∀ y, p y ↔ ∃ x, f x = y) : Size p n := by
  obtain ⟨l, nd, len, mem⟩ := s.range i
  exact ⟨l, nd, len, fun y => (mem y).trans (spec y).symm⟩

private theorem extra (s : Size (fun _ : A => True) n) (f : A → B)
    (i : Inj f) (z : B) (fresh : ∀ x, f x ≠ z)
    (spec : ∀ y, p y ↔ y = z ∨ ∃ x, f x = y) : Size p (n+1) := by
  obtain ⟨l, nd, len, mem⟩ := s.range i
  refine ⟨z::l, List.nodup_cons.mpr ⟨?_, nd⟩, by rw [List.length_cons, len], ?_⟩
  · intro h
    obtain ⟨x, e⟩ := (mem z).mp h
    exact fresh x e
  · intro y
    rw [List.mem_cons, mem, spec]

private theorem twoParts (a : Size (fun _ : A => True) n)
    (b : Size (fun _ : B => True) m) (f : A → C) (g : B → C)
    (i : Inj f) (j : Inj g) (disj : ∀ x y, f x ≠ g y)
    (onto : ∀ z, (∃ x, f x = z) ∨ ∃ y, g y = z) :
    Size (fun _ : C => True) (n+m) := by
  obtain ⟨l, nl, len, ml⟩ := a.range i
  obtain ⟨r, nr, cnt, mr⟩ := b.range j
  refine ⟨l ++ r, List.nodup_append.mpr ⟨nl,nr,?_⟩, by rw [List.length_append,len,cnt], ?_⟩
  · intro x hx y hy
    obtain ⟨u,rfl⟩ := (ml _).mp hx
    obtain ⟨v,rfl⟩ := (mr _).mp hy
    exact disj u v
  · intro z
    rw [List.mem_append, ml, mr]
    exact iff_true_intro (onto z)

theorem fieldCount (e : Elements K k) : Size (fun _ : K => True) k :=
  ⟨e.elems, e.nd, e.count, fun t => iff_true_intro (e.all t)⟩

theorem pairCount (e : Elements K k) : Size (fun _ : K × K => True) (k*k) :=
  fieldCount (square_elems e)

theorem directionCount (e : Elements K k) :
    Size (fun _ : Option K => True) (k+1) := by
  apply extra (fieldCount e) some (fun _ _ h => Option.some.inj h) none (by simp)
  intro z
  cases z <;> simp

theorem pointCount (e : Elements K k) : Size (fun _ : Point K => True) (k*k+k+1) := by
  rw [Nat.add_assoc]
  apply twoParts (pairCount e) (directionCount e) (fun xy => aff xy.1 xy.2) ideal
  · intro a b h
    exact Prod.ext (aff.inj h).1 (aff.inj h).2
  · exact fun _ _ h => ideal.inj h
  · intro _ _ h
    cases h
  · rintro (⟨x,y⟩ | d)
    · exact .inl ⟨(x,y), rfl⟩
    · exact .inr ⟨d, rfl⟩

private def vertical : Option K → Line K
  | none => horizon
  | some b => line none b

theorem lineCount (e : Elements K k) : Size (fun _ : Line K => True) (k*k+k+1) := by
  rw [Nat.add_assoc]
  apply twoParts (pairCount e) (directionCount e)
    (fun mb => line (some mb.1) mb.2) vertical
  · intro a b h
    exact Prod.ext (Option.some.inj (line.inj h).1) (line.inj h).2
  · intro a b
    cases a <;> cases b <;> simp [vertical]
  · intro _ d
    cases d <;> simp [vertical]
  · intro z
    cases z with
    | horizon => exact .inr ⟨none, rfl⟩
    | line d b =>
      cases d with
      | none => exact .inr ⟨some b, rfl⟩
      | some m => exact .inl ⟨(m,b), rfl⟩

end Counting

variable [CharTwoField K]

/-- The affine part of a line of direction d consists of points with
fixed intercept. In characteristic two, subtraction equals addition. -/
def intercept : Option K → K → K → K
  | none, x, _ => x
  | some m, x, y => m*x + y

def incidence : Point K → Line K → Prop
  | aff x y, line d b => intercept d x y = b
  | aff _ _, horizon => False
  | ideal d, line c _ => d = c
  | ideal _, horizon => True

theorem undo (a b : K) : a + (a+b) = b := by
  rw [← add_assoc, add_self, zero_add]

private theorem transpose (a b c : K) : a+b = c ↔ b = a+c := by
  constructor
  · intro h
    rw [← h, undo]
  · intro h
    rw [h, undo]

private def onLine (b : K) : Option K → K → Point K
  | none, t => aff b t
  | some m, t => aff t (m*t+b)

theorem rows (e : Elements K k) (z : Point K) :
    Size (incidence z) (k+1) := by
  cases z with
  | aff x y =>
    apply parametrized (directionCount e) (fun d => line d (intercept d x y))
      (fun _ _ h => (line.inj h).1)
    intro l
    cases l <;> simp [incidence]
  | ideal d =>
    apply extra (fieldCount e) (line d) (fun _ _ h => (line.inj h).2) horizon (by simp)
    intro l
    cases l <;> simp [incidence]

theorem cols (e : Elements K k) (l : Line K) :
    Size (fun z => incidence z l) (k+1) := by
  cases l with
  | horizon =>
    apply parametrized (directionCount e) ideal (fun _ _ h => ideal.inj h)
    intro z
    cases z <;> simp [incidence]
  | line d b =>
    refine extra (fieldCount e) (onLine b d) ?_ (ideal d) ?_ ?_
    · intro a t h
      cases d with
      | none => exact (aff.inj h).2
      | some _ => exact (aff.inj h).1
    · intro t
      cases d <;> simp [onLine]
    · intro z
      cases z with
      | ideal c => simp [incidence, onLine]; cases d <;> simp
      | aff x y =>
        cases d with
        | none => simp [incidence, intercept, onLine, eq_comm]
        | some m => simp [incidence, intercept, onLine, transpose (m*x) y b, eq_comm]


private theorem eqSum (a b : K) : a = b ↔ a+b = 0 := by
  constructor
  · intro h
    rw [h, add_self]
  · intro h
    have t := undo a b
    rw [h, add_zero] at t
    exact t

private theorem equalIntercept (m x y u v : K) :
    m*x + y = m*u + v ↔ (x+u)*m = y+v := by
  rw [eqSum, eqSum ((x+u)*m) (y+v), add_mul, mul_comm x m, mul_comm u m,
    add_assoc, ← add_assoc y, add_comm y (m*u), add_assoc (m*u), ← add_assoc]

theorem cancel {a b c : K} (ha : a ≠ 0) (h : a*b = a*c) : b = c := by
  have t := congrArg (fun z : K => a⁻¹*z) h
  change a⁻¹*(a*b) = a⁻¹*(a*c) at t
  rw [← mul_assoc, ← mul_assoc, mul_comm a⁻¹ a, mul_inv a ha, one_mul, one_mul] at t
  exact t

private theorem direction {x y u v : K} (ne : aff x y ≠ aff u v) :
    ∃ d, intercept d x y = intercept d u v ∧
      ∀ c, intercept c x y = intercept c u v → c = d := by
  by_cases ex : x = u
  · refine ⟨none, ex, ?_⟩
    rintro (_ | m) h
    · rfl
    · have e := (equalIntercept m x y u v).mp h
      rw [ex, add_self, zero_mul] at e
      exact False.elim (ne (by rw [ex, (eqSum y v).mpr e.symm]))
  · have nz : x+u ≠ 0 := fun e => ex ((eqSum x u).mpr e)
    let m := (x+u)⁻¹ * (y+v)
    have solve : (x+u)*m = y+v := by
      dsimp [m]
      rw [← mul_assoc, mul_inv _ nz, one_mul]
    refine ⟨some m, (equalIntercept _ _ _ _ _).mpr solve, ?_⟩
    rintro (_ | t) h
    · exact False.elim (ex h)
    · exact congrArg some (cancel nz (((equalIntercept _ _ _ _ _).mp h).trans solve.symm))

private theorem affineIdeal (x y : K) (d : Option K) :
    ∃ l, incidence (aff x y) l ∧ incidence (ideal d) l ∧
      ∀ m, incidence (aff x y) m → incidence (ideal d) m → m = l := by
  refine ⟨line d (intercept d x y), rfl, rfl, ?_⟩
  intro m h g
  cases m with
  | horizon => exact False.elim h
  | line c b =>
    change d = c at g
    subst c
    exact congrArg (line d) (Eq.symm h)

private theorem uniqueJoin (z w : Point K) (ne : z ≠ w) :
    ∃ l, incidence z l ∧ incidence w l ∧
      ∀ m, incidence z m → incidence w m → m = l := by
  cases z with
  | aff x y =>
    cases w with
    | ideal d => exact affineIdeal x y d
    | aff u v =>
      obtain ⟨d, same, uniq⟩ := direction ne
      refine ⟨line d (intercept d x y), rfl, same.symm, ?_⟩
      intro m h g
      cases m with
      | horizon => exact False.elim h
      | line c b =>
        have eq := uniq c (Eq.trans h (Eq.symm g))
        subst c
        exact congrArg (line d) (Eq.symm h)
  | ideal d =>
    cases w with
    | aff x y =>
      obtain ⟨l,a,b,uniq⟩ := affineIdeal x y d
      exact ⟨l,b,a,fun m h g => uniq m g h⟩
    | ideal c =>
      refine ⟨horizon, trivial, trivial, ?_⟩
      intro m h g
      cases m with
      | horizon => rfl
      | line _ _ => exact False.elim (ne (congrArg ideal (Eq.trans h (Eq.symm g))))

private theorem meet (l m : Line K) : ∃ z, incidence z l ∧ incidence z m := by
  cases l with
  | horizon =>
    cases m with
    | horizon => exact ⟨ideal none, trivial, trivial⟩
    | line d _ => exact ⟨ideal d, trivial, rfl⟩
  | line d b =>
    cases m with
    | horizon => exact ⟨ideal d, rfl, trivial⟩
    | line c a =>
      cases d with
      | none =>
        cases c with
        | none => exact ⟨ideal none, rfl, rfl⟩
        | some t => exact ⟨aff b (t*b+a), rfl, undo _ _⟩
      | some s =>
        cases c with
        | none => exact ⟨aff a (s*a+b), undo _ _, rfl⟩
        | some t =>
          by_cases eq : s = t
          · exact ⟨ideal (some s), rfl, congrArg some eq⟩
          have nz : s+t ≠ 0 := fun h => eq ((eqSum s t).mpr h)
          let x := (s+t)⁻¹ * (b+a)
          have h : (s+t)*x = b+a := by
            dsimp [x]
            rw [← mul_assoc, mul_inv _ nz, one_mul]
          have y := (equalIntercept x s b t a).mpr h
          rw [mul_comm x s, mul_comm x t] at y
          refine ⟨aff x (s*x+b), undo _ _, ?_⟩
          change t*x + (s*x+b) = a
          rw [y, undo]

/-- The projective completion of the affine plane over K. -/
theorem plane (e : Elements K k) : Plane k (incidence (K := K)) where
  rows := rows e
  cols := cols e
  join z w ne := by
    obtain ⟨l,a,b,_⟩ := uniqueJoin z w ne
    exact ⟨l,a,b⟩
  meet l m _ := meet l m
  rect := by
    intro z w l m ne a b c d
    obtain ⟨_,_,_,uniq⟩ := uniqueJoin z w ne
    exact (uniq l a c).trans (uniq m b d).symm

end Square.Aff
