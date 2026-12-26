import Upper

/-!
Defect components in arbitrary regular C4-free graphs of square order.
We prove a cut identity by double counting and use equality in a discrete
second-moment bound. A local parity argument rules out the smallest multiple.
-/

namespace E552.Defect

abbrev V := List.range
abbrev Valid (N : Nat) (C : List Nat) := ∀ x ∈ C, x < N
def S (C : List Nat) (f : Nat → Nat) := (C.map f).sum

theorem S_cons (x : Nat) (C : List Nat) (f : Nat → Nat) :
    S (x::C) f = f x + S C f := by simp [S]

theorem S_const (C : List Nat) (n : Nat) :
    S C (fun _ => n) = C.length * n := by
  induction C with
  | nil => simp [S]
  | cons x C ih => rw [S_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem S_add (C : List Nat) (f g : Nat → Nat) :
    S C (fun x => f x + g x) = S C f + S C g := by
  induction C with
  | nil => rfl
  | cons x C ih => rw [S_cons, ih, S_cons, S_cons]; omega

theorem S_mul (C : List Nat) (a : Nat) (f : Nat → Nat) :
    S C (fun x => a * f x) = a * S C f := by
  induction C with
  | nil => simp [S]
  | cons x C ih => rw [S_cons, ih, S_cons, Nat.mul_add]

theorem S_le {C : List Nat} {f g : Nat → Nat} (p : ∀ x ∈ C, f x ≤ g x) :
    S C f ≤ S C g := by
  induction C with
  | nil => exact Nat.le_refl _
  | cons x C ih =>
    simp only [List.forall_mem_cons] at p
    rw [S_cons, S_cons]
    exact Nat.add_le_add p.1 (ih p.2)

theorem S_eq {C : List Nat} {f g : Nat → Nat} (p : ∀ x ∈ C, f x = g x) :
    S C f = S C g :=
  Nat.le_antisymm (S_le fun x hx => Nat.le_of_eq (p x hx))
    (S_le fun x hx => Nat.le_of_eq (p x hx).symm)

theorem each_eq {C : List Nat} {f g : Nat → Nat} (p : ∀ x ∈ C, f x ≤ g x)
    (e : S C f = S C g) : ∀ x ∈ C, f x = g x := by
  induction C with
  | nil => simp
  | cons x C ih =>
    rw [S_cons, S_cons] at e
    rw [List.forall_mem_cons] at p ⊢
    have := S_le p.2
    have := p.1
    exact ⟨by omega, ih p.2 (by omega)⟩

theorem S_filter (C : List Nat) (p : Nat → Bool) (f : Nat → Nat) :
    S (C.filter p) f = S C (fun x => if p x then f x else 0) := by
  induction C with
  | nil => rfl
  | cons x C ih => cases h : p x <;> simp [h,S_cons,ih]

theorem S_mem (C A : List Nat) :
    S C (fun x => if x ∈ A then 1 else 0) =
      (C.filter (fun x => decide (x ∈ A))).length := by
  have e := S_filter C (fun x => decide (x ∈ A)) (fun _ => 1)
  simpa [S_const] using e.symm

theorem S_sub {A C : List Nat} (nd : A.Nodup) (nc : C.Nodup)
    (sub : A ⊆ C) (f : Nat → Nat) :
    S A f = S C (fun x => if x ∈ A then f x else 0) := by
  let p : Nat → Bool := fun x => decide (x ∈ A)
  have perm : A.Perm (C.filter p) := by
    apply (List.perm_ext_iff_of_nodup nd (List.filter_sublist.nodup nc)).mpr
    intro x
    simp only [p,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => ⟨sub h,h⟩, And.right⟩
  calc S A f = S (C.filter p) f := (perm.map f).sum_nat
       _ = _ := by simp [S_filter,p]

theorem S_swap (A C : List Nat) (f : Nat → Nat → Nat) :
    S A (fun x => S C (f x)) = S C (fun y => S A (fun x => f x y)) := by
  induction A with
  | nil => simp only [show ∀ g, S [] g = 0 from fun _ => rfl, S_const, Nat.mul_zero]
  | cons x A ih => simp only [S_cons,ih,S_add]

/-- Number of neighbors of x in C. -/
def hits (G : Rows) (C : List Nat) (x : Nat) :=
  (C.filter (fun y => decide (y ∈ G x))).length

theorem hits_eq (G : Rows) (C : List Nat) (x : Nat) :
    hits G C x = S C (fun y => if y ∈ G x then 1 else 0) := (S_mem _ _).symm

variable {N k : Nat} {G : Rows} {C : List Nat} {x y : Nat}

theorem validV (N : Nat) : Valid N (V N) := fun _ h => List.mem_range.mp h

theorem row_sum (s : Simple N G) (hx : x < N) (f : Nat → Nat) :
    S (G x) f = S (V N) (fun y => if y ∈ G x then f y else 0) :=
  S_sub (s.nodup x hx) List.nodup_range (fun y hy =>
    List.mem_range.mpr (s.bound x hx y hy)) f

theorem hits_row (s : Simple N G) (hx : x < N) (nd : C.Nodup)
    (bd : Valid N C) :
    hits G C x = S (G x) (fun y => if y ∈ C then 1 else 0) := by
  rw [hits_eq, row_sum s hx, S_sub nd List.nodup_range
    (show C ⊆ V N from fun y hy => List.mem_range.mpr (bd y hy))]
  exact S_eq fun y _ => by split <;> split <;> rfl

theorem hits_all (s : Simple N G) (hx : x < N) :
    hits G (V N) x = (G x).length := by
  rw [hits_eq, ← row_sum s hx (fun _ => 1), S_const, Nat.mul_one]

theorem hits_swap {A : List Nat} (s : Simple N G)
    (ba : Valid N A) (bc : Valid N C) :
    S A (hits G C) = S C (hits G A) := by
  calc
    _ = S A (fun x => S C (fun y => if y ∈ G x then 1 else 0)) :=
      S_eq fun x _ => hits_eq _ _ x
    _ = S C (fun y => S A (fun x => if y ∈ G x then 1 else 0)) :=
      S_swap A C (fun x y => if y ∈ G x then 1 else 0)
    _ = _ := by
      refine S_eq fun y hy => ?_
      rw [hits_eq]
      refine S_eq fun x hx => ?_
      simp only [show y ∈ G x ↔ x ∈ G y from ⟨s.symm x (ba x hx) y, s.symm y (bc y hy) x⟩]

theorem weighted (s : Simple N G) (bc : Valid N C) (f : Nat → Nat) :
    S C (fun x => S (G x) f) = S (V N) (fun y => f y * hits G C y) := by
  calc
    _ = S C (fun x => S (V N) (fun y => if y ∈ G x then f y else 0)) :=
      S_eq fun x hx => row_sum s (bc x hx) f
    _ = S (V N) (fun y => S C (fun x => if y ∈ G x then f y else 0)) :=
      S_swap C (V N) (fun x y => if y ∈ G x then f y else 0)
    _ = _ := by
      refine S_eq fun y hy => ?_
      rw [hits_eq, ← S_mul]
      refine S_eq fun x hx => ?_
      simp only [show y ∈ G x ↔ x ∈ G y from
        ⟨s.symm x (bc x hx) y, s.symm y (List.mem_range.mp hy) x⟩]
      split <;> simp

theorem common_le_one (s : Simple N G) (u : UniqueCommon N G)
    (hx : x < N) (hy : y < N) (ne : x ≠ y) :
    hits G (G x) y ≤ 1 := by
  unfold hits
  let F := (G x).filter (fun z => decide (z ∈ G y))
  have nd : F.Nodup := List.filter_sublist.nodup (s.nodup x hx)
  by_cases h : ∃ a, a ∈ F
  · obtain ⟨a,ha⟩ := h
    have sub : F ⊆ [a] := by
      intro b hb
      simp only [F,List.mem_filter,decide_eq_true_eq] at ha hb
      exact List.mem_singleton.mpr (u x hx y hy ne b hb.1 hb.2 a ha.1 ha.2)
    exact nd.length_le_of_subset sub
  · cases e : F with
    | nil => change F.length ≤ 1; rw [e]; decide
    | cons a t => exact False.elim (h ⟨a,by rw [e]; simp⟩)

/-- Distinct vertices with disjoint open neighborhoods. -/
def Gap (G : Rows) (x y : Nat) : Prop :=
  x ≠ y ∧ ¬ ∃ z, z ∈ G x ∧ z ∈ G y

theorem zero_common : hits G (G x) y = 0 ↔ ¬ ∃ z, z ∈ G x ∧ z ∈ G y := by
  simp only [hits,List.length_eq_zero_iff,List.filter_eq_nil_iff,decide_eq_true_eq]
  exact ⟨fun h ⟨z,a,b⟩ => h z a b, fun h z a b => h ⟨z,a,b⟩⟩

/-- Neighbors of x in the defect graph that lie outside C (for x in C). -/
def missing (k : Nat) (G : Rows) (C : List Nat) (x : Nat) : List Nat :=
  (List.range (k^2)).filter fun y => decide (y ∉ C ∧ hits G (G x) y = 0)

theorem mem_missing (hx : x ∈ C) :
    y ∈ missing k G C x ↔ y < k^2 ∧ y ∉ C ∧ Gap G x y := by
  simp only [missing,List.mem_filter,List.mem_range,decide_eq_true_eq,zero_common,Gap]
  exact ⟨fun h => ⟨h.1,h.2.1,fun e => h.2.1 (e ▸ hx),h.2.2⟩,
    fun h => ⟨h.1,h.2.1,h.2.2.2⟩⟩

/-- Number of edges of the defect graph between C and its complement. -/
def cut (k : Nat) (G : Rows) (C : List Nat) :=
  (C.map (fun x => (missing k G C x).length)).sum

/-- A union of components of the graph of disjoint neighborhoods. -/
def Closed (k : Nat) (G : Rows) (C : List Nat) :=
  ∀ x ∈ C, ∀ y, y < k^2 → Gap G x y → y ∈ C

theorem cut_zero (cl : Closed k G C) : cut k G C = 0 := by
  change S C (fun x => (missing k G C x).length) = 0
  calc
    _ = S C (fun _ => 0) := by
      refine S_eq fun x hx => ?_
      apply List.length_eq_zero_iff.mpr
      cases e : missing k G C x with
      | nil => rfl
      | cons y l =>
        have h := (mem_missing (k:=k) (G:=G) (y:=y) hx).mp (by rw [e]; simp)
        exact False.elim (h.2.1 (cl x hx y h.1 h.2.2))
    _ = _ := by rw [S_const,Nat.mul_zero]

/-- The graph model has no geometric or labeling assumptions. -/
structure SquareGraph (k : Nat) (G : Rows) : Prop extends Simple (k^2) G where
  unique : UniqueCommon (k^2) G
  regular : ∀ x, x < k^2 → (G x).length = k

theorem first (g : SquareGraph k G) (bc : Valid (k^2) C) :
    S (V (k^2)) (hits G C) = C.length * k := by
  rw [hits_swap g.toSimple (validV _) bc, ← S_const]
  exact S_eq fun x hx => (hits_all g.toSimple (bc x hx)).trans (g.regular x (bc x hx))

theorem through (g : SquareGraph k G) (nd : C.Nodup)
    (bd : Valid (k^2) C) (hx : x ∈ C) :
    S (G x) (hits G C) = C.length + (missing k G C x).length := by
  have xb := bd x hx
  let L := V (k^2)
  let h := hits G (G x)
  let d := fun y => if y ∉ C ∧ h y = 0 then 1 else 0
  let i := fun y => if y ∈ C then 1 else 0
  let j := fun y => if y ∈ C then h y else 0
  have eq : S L (fun y => h y + d y + i y) = S L (fun y => 1 + j y) := by
    refine S_eq fun y hy => ?_
    by_cases yc : y ∈ C
    · simp [i,j,d,yc,Nat.add_comm]
    · have ne : x ≠ y := fun e => yc (e ▸ hx)
      have le : h y ≤ 1 :=
        common_le_one g.toSimple g.unique xb (List.mem_range.mp hy) ne
      simp only [i,j,d,yc,not_false_eq_true,true_and,if_false,Nat.add_zero]
      split <;> omega
  have e1 : S L h = k^2 := by
    unfold h L
    rw [first g (g.bound x xb),g.regular x xb,Nat.pow_two]
  have e2 : S L d = (missing k G C x).length := by
    have e := S_filter L (fun y => decide (y ∉ C ∧ h y = 0)) (fun _ => 1)
    simpa [d,h,L,missing,S_const] using e.symm
  have sub : C ⊆ L := fun y hy => List.mem_range.mpr (bd y hy)
  have e3 : S L i = C.length := by
    simpa [S_const,i] using (S_sub nd List.nodup_range sub (fun _ => 1)).symm
  have e4 : S L j = S C h := (S_sub nd List.nodup_range sub h).symm
  have l : L.length = k^2 := List.length_range
  rw [S_add,S_add,S_add,S_const,Nat.mul_one,e1,e2,e3,e4,l] at eq
  rw [hits_swap g.toSimple (g.bound x xb) bd]
  change S C h = _
  omega

/-- The variance identity, stated without subtraction. -/
theorem second_moment (g : SquareGraph k G) (nd : C.Nodup)
    (bd : ∀ x ∈ C, x < k^2) :
    ((List.range (k^2)).map (fun y => hits G C y * hits G C y)).sum =
      C.length * C.length + cut k G C := by
  change S (V (k^2)) (fun y => hits G C y * hits G C y) = _
  rw [← weighted g.toSimple bd]
  calc
    _ = S C (fun x => C.length + (missing k G C x).length) :=
      S_eq fun x hx => through g nd bd hx
    _ = _ := by rw [S_add,S_const]; rfl

theorem gap_degree (g : SquareGraph k G) (hx : x < k^2) :
    1 + (missing k G [x] x).length = k := by
  have bd : Valid (k^2) [x] := by simpa [Valid] using hx
  have e := through g (by simp : [x].Nodup) bd (by simp : x ∈ [x])
  have one : S (G x) (hits G [x]) = S (G x) (fun _ => 1) := by
    refine S_eq fun y hy => ?_
    simp [hits,g.symm x hx y hy]
  rw [one,S_const,Nat.mul_one,g.regular x hx] at e
  exact e.symm

theorem rectangle {a b c d : Nat} (ab : a ≤ b) (cd : c ≤ d) :
    a*d + b*c ≤ a*c + b*d ∧ (a*d + b*c = a*c + b*d → a = b ∨ c = d) := by
  obtain ⟨u,hu⟩ := Nat.le.dest ab
  obtain ⟨v,hv⟩ := Nat.le.dest cd
  rw [← hu, ← hv]
  simp only [Nat.mul_add,Nat.add_mul]
  constructor
  · omega
  · intro e
    have z : u*v = 0 := by omega
    by_cases h : u = 0
    · omega
    · have : v = 0 := by
        apply Classical.byContradiction
        intro hn
        have := Nat.mul_pos (Nat.pos_of_ne_zero h) (Nat.pos_of_ne_zero hn)
        omega
      omega

theorem square (a b : Nat) :
    a*b + a*b ≤ a*a + b*b ∧ (a*b + a*b = a*a + b*b → a = b) := by
  rcases Nat.le_total a b with le | le
  · have h := rectangle le le
    rw [Nat.mul_comm b a] at h
    omega
  · have h := rectangle le le
    rw [Nat.mul_comm b a] at h
    omega

theorem discrete (a q : Nat) : (q+(q+1))*a ≤ a*a + q*(q+1) := by
  rw [Nat.add_mul,Nat.mul_comm (q+1) a]
  rcases Nat.lt_or_ge q a with h | h
  · have := (rectangle (Nat.le_of_lt h) (show q+1 ≤ a from h)).1
    omega
  · have := (rectangle h (show a ≤ q+1 by omega)).1
    omega

/-- For any cut whose side has size qk+r the number of crossing
edges is at least r(k-r). In particular no side of a smaller cut
can have a nonzero residue if the cut has fewer than k-1 edges. -/
theorem cut_bound (g : SquareGraph k G) (nd : C.Nodup)
    (bd : ∀ x ∈ C, x < k^2) {q r : Nat} (sz : C.length = k*q+r) :
    r * (k-r) ≤ cut k G C := by
  let L := V (k^2)
  let f := hits G C
  have e : S L (fun x => (q+(q+1))*f x) ≤
      S L (fun x => f x*f x + q*(q+1)) := S_le fun x _ => discrete (f x) q
  have e' : S L (fun x => f x*f x) = C.length*C.length + cut k G C :=
    second_moment g nd bd
  have l : L.length = k^2 := List.length_range
  have m : S L f = C.length * k := first g bd
  rw [S_mul,S_add,S_const,m,e',l,Nat.pow_two,sz] at e
  rw [Nat.mul_sub]
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at e
  simp only [Nat.mul_comm,Nat.mul_left_comm] at e ⊢
  omega

/-- Every vertex has exactly |C|/k neighbors in any union of defect
components, including vertices outside C. -/
theorem uniform (g : SquareGraph k G) (nd : C.Nodup)
    (bd : ∀ x ∈ C, x < k^2) (cl : Closed k G C) (hx : x < k^2) :
    k * hits G C x = C.length := by
  let L := V (k^2)
  let f := hits G C
  let c := C.length
  let a := fun y => k * f y
  have e' : S L (fun y => f y*f y) = c*c := by
    have e := second_moment g nd bd
    rw [cut_zero cl,Nat.add_zero] at e
    exact e
  have l : L.length = k^2 := List.length_range
  have m : S L (fun y => a y*c) = k*k*(c*c) := by
    calc
      _ = S L (fun y => (c*k)*f y) := S_eq fun y _ => by unfold a; ac_rfl
      _ = _ := by rw [S_mul,show S L f = c*k from first g bd]; ac_rfl
  have m' : S L (fun y => a y*a y) = k*k*(c*c) := by
    calc
      _ = S L (fun y => (k*k)*(f y*f y)) := S_eq fun y _ => by unfold a; ac_rfl
      _ = _ := by rw [S_mul,e']
  have e : S L (fun y => a y*c + a y*c) = S L (fun y => a y*a y + c*c) := by
    rw [S_add,S_add,S_const,m,m',l,Nat.pow_two]
  exact (square (a x) c).2
    (each_eq (fun y _ => (square (a y) c).1) e x (List.mem_range.mpr hx))

theorem divides (g : SquareGraph k G) (nd : C.Nodup)
    (bd : ∀ x ∈ C, x < k^2) (cl : Closed k G C) : k ∣ C.length := by
  cases C with
  | nil => exact Nat.dvd_zero _
  | cons x t =>
    have hx := bd x (by simp)
    exact ⟨_,(uniform g nd bd cl hx).symm⟩

theorem even_k (g : SquareGraph k G) : k % 2 = 0 := by
  have e := regular_even g.toSimple g.regular
  rw [Nat.pow_two,Nat.mul_mod,Nat.mul_mod k k] at e
  by_cases h : k % 2 = 0
  · exact h
  · have h' : k % 2 = 1 := by omega
    rw [h'] at e
    contradiction

theorem at_most_one {A : List Nat} (h : hits G A x = 1)
    {u v : Nat} (hu : u ∈ A) (hv : v ∈ A) (hu' : u ∈ G x) (hv' : v ∈ G x) :
    u = v := by
  let L := A.filter fun y => decide (y ∈ G x)
  have h1 : u ∈ L := List.mem_filter.mpr ⟨hu,decide_eq_true hu'⟩
  have h2 : v ∈ L := List.mem_filter.mpr ⟨hv,decide_eq_true hv'⟩
  obtain ⟨a,e⟩ := List.length_eq_one_iff.mp (show L.length = 1 from h)
  rw [e,List.mem_singleton] at h1 h2
  exact h1.trans h2.symm

/-- A closed side of size k would meet each neighborhood in one point.
At a vertex x of that side, the induced matching on its neighbors
would then have exactly one uncovered vertex, contradicting parity. -/
theorem no_small (g : SquareGraph k G) (hk : 0 < k) (nd : C.Nodup)
    (bd : ∀ x ∈ C, x < k^2) (cl : Closed k G C) : C.length ≠ k := by
  intro sz
  have one (y) (hy : y < k^2) : hits G C y = 1 := by
    apply Nat.mul_left_cancel hk
    rw [Nat.mul_one,uniform g nd bd cl hy,sz]
  have ex : ∃ x, x ∈ C := by
    cases C with
    | nil => simp at sz; omega
    | cons x _ => exact ⟨x,by simp⟩
  obtain ⟨x,hx⟩ := ex
  have xb := bd x hx
  have row : S (G x) (fun y => hits G (G x) y + (if y ∈ C then 1 else 0)) =
      S (G x) (fun _ => 1) := by
    refine S_eq fun y hy => ?_
    have ne : x ≠ y := fun e => g.loopless x xb (e.symm ▸ hy)
    have yb := g.bound x xb y hy
    by_cases yc : y ∈ C
    · have z : hits G (G x) y = 0 := by
        apply zero_common.mpr
        rintro ⟨w,h1,h2⟩
        exact ne (at_most_one (one w (g.bound x xb w h1)) hx yc
          (g.symm x xb w h1) (g.symm y yb w h2))
      rw [z,if_pos yc]
    · have nz : hits G (G x) y ≠ 0 :=
        fun e => yc (cl x hx y yb ⟨ne,zero_common.mp e⟩)
      have := common_le_one g.toSimple g.unique xb yb ne
      rw [if_neg yc]
      omega
  rw [S_add,← hits_row g.toSimple xb nd bd,one x xb,S_const,Nat.mul_one,
    g.regular x xb] at row
  have pe : S (G x) (hits G (G x)) % 2 = 0 :=
    evenOverlap g.toSimple _ (g.bound x xb)
  have := even_k g
  omega

theorem closed_size (g : SquareGraph k G) (nd : C.Nodup)
    (bd : ∀ x ∈ C, x < k^2) (cl : Closed k G C) (pos : 0 < C.length) :
    ∃ m, 2 ≤ m ∧ C.length = k*m ∧ ∀ x, x < k^2 → hits G C x = m := by
  obtain ⟨m,e⟩ := divides g nd bd cl
  have hk : 0 < k := by
    by_cases h : k = 0
    · rw [h,Nat.zero_mul] at e; omega
    · omega
  have hm : 2 ≤ m := by
    by_cases h : m = 0
    · rw [h,Nat.mul_zero] at e; omega
    by_cases h' : m = 1
    · rw [h',Nat.mul_one] at e; exact False.elim (no_small g hk nd bd cl e)
    omega
  exact ⟨m,hm,e,fun _ hx => Nat.mul_left_cancel hk ((uniform g nd bd cl hx).trans e)⟩

/-- Reachability by a finite path in the defect graph. The start
vertex is assumed valid in the component theorem below. -/
inductive Reach (k : Nat) (G : Rows) (x : Nat) : Nat → Prop
  | refl : Reach k G x x
  | step {y z} : Reach k G x y → z < k^2 → Gap G y z → Reach k G x z

/-- Every component has order mk for an integer m at least two.
Every vertex of the ambient graph sees exactly m vertices of it. -/
theorem component (g : SquareGraph k G) (hx : x < k^2) :
    ∃ C : List Nat, C.Nodup ∧ (∀ y, y ∈ C ↔ Reach k G x y) ∧
      ∃ m, 2 ≤ m ∧ C.length = k*m ∧ ∀ y, y < k^2 → hits G C y = m := by
  classical
  let A := (List.range (k^2)).filter fun y => decide (Reach k G x y)
  have mem (y) : y ∈ A ↔ Reach k G x y := by
    simp only [A,List.mem_filter,List.mem_range,decide_eq_true_eq]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    cases h with
    | refl => exact hx
    | step _ hy _ => exact hy
  have nd : A.Nodup := List.filter_sublist.nodup List.nodup_range
  have bd : Valid (k^2) A := fun _ h => List.mem_range.mp (List.mem_filter.mp h).1
  have cl : Closed k G A := fun y hy z hz gap =>
    (mem z).mpr (.step ((mem y).mp hy) hz gap)
  exact ⟨A, nd, mem, closed_size g nd bd cl (List.length_pos_of_mem ((mem x).mpr .refl))⟩

/-- At even k, a minimum-degree assumption suffices. Equality in the
two-step count at a vertex of degree k+1 would give a perfect matching
on its k+1 neighbors. -/
theorem of_minimum (hk : 2 ≤ k) (par : k % 2 = 0) (s : Simple (k^2) G)
    (u : UniqueCommon (k^2) G) (hi : ∀ x, x < k^2 → k ≤ (G x).length) :
    SquareGraph k G := by
  refine ⟨s,u,fun x hx => ?_⟩
  have low := hi x hx
  by_cases high : k+1 ≤ (G x).length
  · let a := (G x).length
    let L := V (k^2)
    let F := hits G (G x)
    let H := fun y => 1 + (if y = x then a-1 else 0)
    have bound : ∀ y ∈ L, F y ≤ H y := by
      intro y hy
      by_cases ne : x = y
      · subst y
        have e : F x = a := by
          unfold F hits a
          rw [List.filter_eq_self.mpr (fun z hz => decide_eq_true hz)]
        rw [e]
        simp only [H,if_true]
        omega
      · have h : F y ≤ 1 := common_le_one s u hx (List.mem_range.mp hy) ne
        unfold H
        omega
    have h1 : a*k ≤ S L F := by
      unfold L F
      rw [hits_swap s (validV _) (s.bound x hx)]
      calc
        _ = S (G x) (fun _ => k) := (S_const _ _).symm
        _ ≤ _ := by
          refine S_le fun y hy => ?_
          have yb := s.bound x hx y hy
          rw [hits_all s yb]
          exact hi y yb
    have h2 : S L H = k*k+(a-1) := by
      have sub : [x] ⊆ L := by
        intro y hy
        rw [List.mem_singleton] at hy
        exact List.mem_range.mpr (hy.symm ▸ hx)
      have e := S_sub (by simp : [x].Nodup) List.nodup_range sub (fun _ => a-1)
      simp only [List.mem_singleton,S_const,List.length_cons,List.length_nil,Nat.zero_add,Nat.one_mul] at e
      have l : L.length = k^2 := List.length_range
      unfold H
      rw [S_add,S_const,l,Nat.pow_two,Nat.mul_one,← e]
    have h3 := S_le bound
    have h4 := rectangle (show k+1 ≤ a from high) (show 1 ≤ k by omega)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_one,Nat.mul_one] at h4
    have e : S L F = S L H := by omega
    have deg : a = k+1 := by omega
    have pe : S (G x) F % 2 = 0 := evenOverlap s _ (s.bound x hx)
    have eq : S (G x) F = S (G x) (fun _ => 1) := by
      refine S_eq fun y hy => ?_
      have neq : y ≠ x := fun h => s.loopless x hx (h ▸ hy)
      rw [each_eq bound e y (List.mem_range.mpr (s.bound x hx y hy))]
      simp [H,neq]
    rw [eq,S_const,Nat.mul_one] at pe
    change a % 2 = 0 at pe
    omega
  · omega

/-- A clique of the defect graph is a family of pairwise disjoint neighborhoods. -/
def Clique (G : Rows) (C : List Nat) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Gap G x y

theorem clique_hits (g : SquareGraph k G) (nd : C.Nodup)
    (cl : Clique G C) (hx : x < k^2) :
    hits G C x ≤ 1 := by
  let F := C.filter fun z => decide (z ∈ G x)
  have dn : F.Nodup := List.filter_sublist.nodup nd
  change F.length ≤ 1
  cases e : F with
  | nil => decide
  | cons a t =>
    have ha : a ∈ F := by rw [e]; simp
    have sub : F ⊆ [a] := by
      intro b hb
      simp only [F,List.mem_filter,decide_eq_true_eq] at ha hb
      exact List.mem_singleton.mpr (Classical.byContradiction fun ne =>
        (cl b hb.1 a ha.1 ne).2 ⟨x,g.symm x hx b hb.2,g.symm x hx a ha.2⟩)
    rw [← e]
    exact dn.length_le_of_subset sub

theorem hit_pos {A : List Nat} :
    0 < hits G A x ↔ ∃ y ∈ A, y ∈ G x := by
  let F := A.filter fun y => decide (y ∈ G x)
  constructor
  · intro h
    have h' : 0 < F.length := h
    have ex : ∃ y, y ∈ F := by
      cases e : F with
      | nil => rw [e] at h'; contradiction
      | cons a _ => exact ⟨a,by simp⟩
    simpa only [F,List.mem_filter,decide_eq_true_eq] using ex
  · rintro ⟨y,hy,hg⟩
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hy,decide_eq_true hg⟩)

/-- The k points missed by a hypothetical clique of size k−1. -/
theorem uncovered (g : SquareGraph k G) (nd : C.Nodup)
    (bd : Valid (k^2) C) (cl : Clique G C) (sz : C.length + 1 = k) :
    ∃ U : List Nat, U.Nodup ∧ U.length = k ∧
      (∀ z, z ∈ U ↔ z < k^2 ∧ hits G C z = 0) ∧
      (∀ y, y < k^2 → y ∉ C → 1 ≤ hits G U y ∧
        (hits G U y = 1 → ∀ x ∈ C, hits G (G x) y = 1)) := by
  let L := V (k^2)
  let U := L.filter fun z => decide (hits G C z = 0)
  have du : U.Nodup := List.filter_sublist.nodup List.nodup_range
  have mem (z) : z ∈ U ↔ z < k^2 ∧ hits G C z = 0 := by simp [U,L,V]
  have bu : Valid (k^2) U := fun z hz => ((mem z).mp hz).1
  let I := fun z => if z ∈ U then 1 else 0
  have cover (z) (hz : z < k^2) : hits G C z + I z = 1 := by
    have := clique_hits g nd cl hz
    simp only [I,mem,hz,true_and]
    split <;> omega
  have len : U.length = k := by
    have eq : S L (fun z => hits G C z + I z) = S L (fun _ => 1) :=
      S_eq fun z hz => cover z (List.mem_range.mp hz)
    have um : S L I = U.length := by
      have sub : U ⊆ L := List.filter_sublist.subset
      simpa [I,S_const] using (S_sub du List.nodup_range sub (fun _ => 1)).symm
    have l : L.length = k^2 := List.length_range
    rw [S_add,S_const,um,l,Nat.mul_one,first g bd,Nat.pow_two] at eq
    have sq := congrArg (fun n => n * k) sz
    simp only [Nat.add_mul,Nat.one_mul] at sq
    omega
  refine ⟨U,du,len,mem,fun y hy yc => ?_⟩
  have eq : S (G y) (fun z => hits G C z + I z) = S (G y) (fun _ => 1) :=
    S_eq fun z hz => cover z (g.bound y hy z hz)
  rw [S_add,S_const,Nat.mul_one,g.regular y hy,
      ← hits_row g.toSimple hy du bu,hits_swap g.toSimple (g.bound y hy) bd] at eq
  have ub : ∀ x ∈ C, hits G (G y) x ≤ 1 := fun x hx =>
    common_le_one g.toSimple g.unique hy (bd x hx) (fun e => yc (e.symm ▸ hx))
  have le : S C (hits G (G y)) ≤ S C (fun _ => 1) := S_le ub
  rw [S_const,Nat.mul_one] at le
  refine ⟨by omega,fun hu x hx => ?_⟩
  have all : S C (hits G (G y)) = S C (fun _ => 1) := by
    rw [S_const,Nat.mul_one]; omega
  have h := each_eq ub all x hx
  have ne : x ≠ y := fun e => yc (e ▸ hx)
  have ub' := common_le_one g.toSimple g.unique (bd x hx) hy ne
  have nz : hits G (G x) y ≠ 0 := by
    intro hz
    have e : hits G (G y) x = 0 := zero_common.mpr (fun ⟨z,a,b⟩ =>
      zero_common.mp hz ⟨z,b,a⟩)
    omega
  omega

theorem no_almost (g : SquareGraph k G) (nd : C.Nodup)
    (bd : Valid (k^2) C) (cl : Clique G C) (sz : C.length + 1 = k) : False := by
  obtain ⟨U,du,len,mem,meet⟩ := uncovered g nd bd cl sz
  have bu : Valid (k^2) U := fun z hz => ((mem z).mp hz).1
  have even := even_k g
  -- A covered vertex in C exists. Otherwise the only point of U outside
  -- C would have to meet U despite having no neighbors in C or itself.
  have cov : ∃ x ∈ C, x ∉ U := by
    apply Classical.byContradiction
    intro no
    have sub : C ⊆ U := fun x hx =>
      Classical.byContradiction (fun ng => no ⟨x,hx,ng⟩)
    have ex : ∃ y ∈ U, y ∉ C := by
      apply Classical.byContradiction
      intro bad
      have rev : U ⊆ C := fun y hy =>
        Classical.byContradiction (fun ng => bad ⟨y,hy,ng⟩)
      have := du.length_le_of_subset rev
      omega
    obtain ⟨y,hy,yc⟩ := ex
    obtain ⟨yb,y0⟩ := (mem y).mp hy
    obtain ⟨w,hw,hwy⟩ := hit_pos.mp (meet y yb yc).1
    have ne : w ≠ y := fun e => g.loopless y yb (e ▸ hwy)
    have wc : w ∉ C := by
      intro h
      have h' : 0 < hits G C y := hit_pos.mpr ⟨w,h,hwy⟩
      omega
    have nd' : (w::y::C).Nodup := by simp [ne,wc,yc,nd]
    have sub' : w::y::C ⊆ U := by
      intro a ha
      simp only [List.mem_cons] at ha
      rcases ha with rfl | rfl | h
      · exact hw
      · exact hy
      · exact sub h
    have := nd'.length_le_of_subset sub'
    rw [List.length_cons,List.length_cons] at this
    omega
  -- An uncovered vertex in C exists by the handshaking lemma on C.
  have unc : ∃ z ∈ C, z ∈ U := by
    apply Classical.byContradiction
    intro no
    have e : S C (hits G C) = S C (fun _ => 1) := by
      refine S_eq fun z hz => ?_
      have ne : hits G C z ≠ 0 := fun h => no ⟨z,hz,(mem z).mpr ⟨bd z hz,h⟩⟩
      have := clique_hits g nd cl (bd z hz)
      omega
    have pe : S C (hits G C) % 2 = 0 := evenOverlap g.toSimple _ bd
    rw [e,S_const,Nat.mul_one] at pe
    omega
  obtain ⟨x,xc,xu⟩ := cov
  obtain ⟨z,zc,zu⟩ := unc
  have xb := bd x xc
  have one : hits G C x = 1 := by
    have ne : hits G C x ≠ 0 := fun h => xu ((mem x).mpr ⟨xb,h⟩)
    have := clique_hits g nd cl xb
    omega
  -- x misses z. The number of two-step paths from x into U is below k.
  have few : S (G x) (hits G U) < k := by
    rw [hits_swap g.toSimple (g.bound x xb) bu]
    have ub : ∀ y ∈ U, hits G (G x) y ≤ 1 := fun y hy =>
      common_le_one g.toSimple g.unique xb (bu y hy) (fun e => xu (e.symm ▸ hy))
    have le : S U (hits G (G x)) ≤ S U (fun _ => 1) := S_le ub
    have ne : S U (hits G (G x)) ≠ S U (fun _ => 1) := by
      intro e
      have h := each_eq ub e z zu
      have hz := zero_common.mpr (cl x xc z zc (fun e => xu (e.symm ▸ zu))).2
      omega
    rw [S_const,Nat.mul_one,len] at le ne
    omega
  -- The k−1 neighbors of x outside C must each contribute exactly once.
  let I := fun y => if y ∈ C then 1 else 0
  have lb : ∀ y ∈ G x, 1 ≤ hits G U y + I y := by
    intro y hy
    by_cases yc : y ∈ C
    · simp [I,yc]
    · have := (meet y (g.bound x xb y hy) yc).1
      omega
  have eq : S (G x) (fun _ => 1) = S (G x) (fun y => hits G U y + I y) := by
    have le := S_le lb
    rw [S_add,← hits_row g.toSimple xb nd bd,one,S_const,Nat.mul_one,g.regular x xb] at le ⊢
    omega
  have row : S (G x) (fun y => hits G (G x) y + I y) = S (G x) (fun _ => 1) := by
    refine S_eq fun y hy => ?_
    have ne : x ≠ y := fun e => g.loopless x xb (e.symm ▸ hy)
    by_cases yc : y ∈ C
    · have e := zero_common.mpr (cl x xc y yc ne).2
      simp [e,I,yc]
    · have e := each_eq lb eq y hy
      have e' : hits G U y = 1 := by simpa [I,yc] using e.symm
      have h := (meet y (g.bound x xb y hy) yc).2 e' x xc
      simp [h,I,yc]
  have pe : S (G x) (hits G (G x)) % 2 = 0 := evenOverlap g.toSimple _ (g.bound x xb)
  rw [S_add,← hits_row g.toSimple xb nd bd,one,S_const,Nat.mul_one,g.regular x xb] at row
  omega

/-- No k−1 vertices have pairwise disjoint neighborhoods. -/
theorem clique_bound (g : SquareGraph k G) (hk : 2 ≤ k) (nd : C.Nodup)
    (bd : ∀ x ∈ C, x < k^2) (cl : Clique G C) : C.length ≤ k-2 := by
  by_cases le : C.length ≤ k-2
  · exact le
  · let A := C.take (k-1)
    have sub : A ⊆ C := fun _ h => List.mem_of_mem_take h
    have len : A.length + 1 = k := by
      unfold A
      rw [List.length_take]
      omega
    have cd : Clique G A := fun x hx y hy => cl x (sub hx) y (sub hy)
    exact False.elim (no_almost g ((List.take_sublist _ _).nodup nd)
      (fun x hx => bd x (sub hx)) cd len)

#print axioms E552.Defect.of_minimum
#print axioms E552.Defect.gap_degree
#print axioms E552.Defect.second_moment
#print axioms E552.Defect.cut_bound
#print axioms E552.Defect.closed_size
#print axioms E552.Defect.component
#print axioms E552.Defect.clique_bound

end E552.Defect
