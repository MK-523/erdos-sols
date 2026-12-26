import Defect

/-!
Vertex separators in the graph of pairs with disjoint neighborhoods.
We allow any regular C₄-free graph on N = d² + D vertices.
-/
namespace E552.PosComb
open E552.Defect

variable {N d D h : Nat} {G : Rows} {A B Z : List Nat}

private theorem cauchy (L : List Nat) (f : Nat → Nat) :
    S L f * S L f ≤ L.length * S L (fun x => f x * f x) := by
  have h : S L (fun x => S L (fun y => f x * f y + f x * f y)) ≤
      S L (fun x => S L (fun y => f x * f x + f y * f y)) :=
    S_le fun x _ => S_le fun y _ => (square (f x) (f y)).1
  have t : S L (fun x => f x * S L f) = S L f * S L f := by
    rw [← S_mul]
    exact S_eq fun _ _ => Nat.mul_comm _ _
  simp only [S_add, S_const, S_mul, t] at h
  omega

private theorem first (s : Simple N G) (deg : ∀ x, x < N → (G x).length = d)
    (ba : Valid N A) : S (V N) (hits G A) = A.length*d := by
  rw [hits_swap s (validV _) ba, ← S_const]
  exact S_eq fun x hx => (hits_all s (ba x hx)).trans (deg x (ba x hx))

private theorem second (s : Simple N G) (u : UniqueCommon N G)
    (deg : ∀ x, x < N → (G x).length = d) (nd : Z.Nodup) (bd : Valid N Z) :
    S (V N) (fun y => hits G Z y * hits G Z y) ≤ Z.length*(Z.length+(d-1)) := by
  rw [← weighted s bd, ← S_const]
  refine S_le fun x hx => ?_
  have xb := bd x hx
  rw [hits_swap s (s.bound x xb) bd]
  have sub : [x] ⊆ Z := by simp [hx]
  have h : S Z (hits G (G x)) ≤ S Z (fun y =>
      1 + if y ∈ [x] then d-1 else 0) := by
    refine S_le fun y hy => ?_
    by_cases e : x = y
    · subst y
      rw [if_pos (by simp)]
      have le : hits G (G x) x ≤ (G x).length := List.filter_sublist.length_le
      rw [deg x xb] at le
      omega
    · exact Nat.le_trans (common_le_one s u xb (bd y hy) e) (Nat.le_add_right _ _)
  rw [S_add, S_const, Nat.mul_one, ← S_sub (by simp) nd sub (fun _ => d-1),
    S_const, List.length_cons, List.length_nil, Nat.one_mul] at h
  exact h

/-- A and B are disjoint and no defect edge joins them. -/
def Separated (G : Rows) (A B : List Nat) :=
  ∀ x ∈ A, ∀ y ∈ B, x ≠ y ∧ ¬ Gap G x y

theorem Separated.symm (sep : Separated G A B) : Separated G B A := by
  intro y hy x hx
  obtain ⟨ne,no⟩ := sep x hx y hy
  refine ⟨Ne.symm ne,fun gap => no ⟨ne,?_⟩⟩
  rintro ⟨z,hz,hz'⟩
  exact gap.2 ⟨z,hz',hz⟩

private theorem row (s : Simple N G) (u : UniqueCommon N G)
    (ba : Valid N A) (bb : Valid N B)
    (sep : Separated G A B) {x : Nat} (hx : x ∈ A) :
    S B (hits G (G x)) = B.length := by
  calc
    _ = S B (fun _ => 1) := by
      refine S_eq fun y hy => ?_
      obtain ⟨ne,no⟩ := sep x hx y hy
      have ub := common_le_one s u (ba x hx) (bb y hy) ne
      have nz : hits G (G x) y ≠ 0 := fun z => no ⟨ne,zero_common.mp z⟩
      omega
    _ = _ := by rw [S_const, Nat.mul_one]

private theorem mixed (s : Simple N G) (u : UniqueCommon N G)
    (ba : Valid N A) (bb : Valid N B)
    (sep : Separated G A B) :
    S (V N) (fun y => hits G B y * hits G A y) = A.length*B.length := by
  rw [← weighted s ba, ← S_const]
  refine S_eq fun x hx => ?_
  rw [hits_swap s (s.bound x (ba x hx)) bb]
  exact row s u ba bb sep hx

theorem side_bound (s : Simple N G) (u : UniqueCommon N G)
    (deg : ∀ x, x < N → (G x).length = d)
    (ba : Valid N A) (nb : B.Nodup) (bb : Valid N B)
    (sep : Separated G A B) (pa : 0 < A.length) :
    B.length + d ≤ d*d := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil A (List.ne_nil_of_length_pos pa)
  have xb := ba x hx
  have nd : (x::B).Nodup :=
    List.nodup_cons.mpr ⟨fun hx' => (sep x hx x hx').1 rfl,nb⟩
  have sub : x::B ⊆ V N := by
    intro y hy
    apply List.mem_range.mpr
    rcases List.mem_cons.mp hy with rfl|h
    · exact xb
    · exact bb y h
  have e : S (x::B) (hits G (G x)) ≤ S (V N) (hits G (G x)) := by
    rw [S_sub nd List.nodup_range sub]
    refine S_le fun y _ => ?_
    split <;> omega
  have self : hits G (G x) x = (G x).length := by
    unfold hits
    rw [List.filter_eq_self.mpr (by simp)]
  rw [S_cons, self, row s u ba bb sep hx, first s deg (s.bound x xb),
    deg x xb, Nat.add_comm] at e
  exact e

private theorem complement (na : A.Nodup) (ba : Valid N A) (nb : B.Nodup)
    (bb : Valid N B) (sep : Separated G A B) (sum : A.length+B.length+h = N) :
    ∃ Z : List Nat, Z.Nodup ∧ Valid N Z ∧ Z.length = h ∧
      ∀ x, hits G A x + hits G B x + hits G Z x = hits G (V N) x := by
  let Z := (V N).filter (fun y => decide (y ∉ A++B))
  have nz : Z.Nodup := List.filter_sublist.nodup List.nodup_range
  have mem (y) : y ∈ Z ↔ y < N ∧ y ∉ A++B := by simp [Z,V]
  have bz : Valid N Z := fun y hy => ((mem y).mp hy).1
  have nab : (A++B).Nodup := by
    refine List.nodup_append.mpr ⟨na,nb,?_⟩
    exact fun x hx y hy => (sep x hx y hy).1
  have nall : (A++B++Z).Nodup := by
    refine List.nodup_append.mpr ⟨nab,nz,?_⟩
    rintro x hx y hy rfl
    exact ((mem x).mp hy).2 hx
  have perm : (A++B++Z).Perm (V N) := by
    apply (List.perm_ext_iff_of_nodup nall List.nodup_range).mpr
    intro x
    rw [List.mem_append, mem, List.mem_range]
    constructor
    · exact fun e => e.elim (fun t => (List.mem_append.mp t).elim (ba x) (bb x)) And.left
    · exact fun e => (Classical.em (x ∈ A++B)).imp_right (fun v => ⟨e,v⟩)
  have eq := perm.length_eq
  rw [List.length_append,List.length_append,List.length_range] at eq
  refine ⟨Z,nz,bz,by omega,fun x => ?_⟩
  have h1 := (perm.filter (fun y => decide (y ∈ G x))).length_eq
  simp only [List.filter_append, List.length_append] at h1
  exact h1

private theorem arithmetic {a b t : Nat} (size : a+b+h=N) (eq : N = d*d+D)
    (bound : ((a+a+h)*d)*((a+a+h)*d) + N*(4*(a*b)) ≤ N*(4*(d*d*a)+h*(h+t))) :
    4*D*a*b ≤ N*h*t+D*h*h := by
  have p : N*(4*(a*b)) = (d*d+D)*(4*(a*b)) := by rw [eq]
  have q : N*(4*(d*d*a)) = (a+b+h)*(4*(d*d*a)) := by rw [size]
  have r : N*(h*h) = (d*d+D)*(h*h) := by rw [eq]
  rw [Nat.mul_add h, Nat.mul_add N, Nat.mul_add N (h*h), p,q,r] at bound
  simp only [show 4 = 1+1+1+1 by decide, Nat.mul_add, Nat.mul_one, Nat.mul_comm, Nat.mul_left_comm] at bound ⊢
  omega



private theorem identity (x y z d : Nat) (eq : x+y+z=d) :
    (x+x+z)*(x+x+z)+4*(y*x) = 4*(d*x)+z*z := by
  rw [← eq]
  simp only [show 4 = 1+1+1+1 by decide, Nat.mul_add, Nat.mul_one,
    Nat.mul_comm]
  omega

/-- In the graph of disjoint neighborhoods, separate the two sides A and B
by h vertices. The inequality comes from the variance of twice the number
of neighbors in A plus the number of neighbors in the separator. -/
theorem separator (s : Simple N G) (u : UniqueCommon N G)
    (deg : ∀ x, x < N → (G x).length = d) (eq : N = d*d+D)
    (na : A.Nodup) (ba : Valid N A) (nb : B.Nodup) (bb : Valid N B)
    (sep : Separated G A B) (size : A.length+B.length+h = N) :
    4*D*A.length*B.length ≤ N*h*(d-1)+D*h*h := by
  obtain ⟨Z,nz,bz,hz,part⟩ := complement na ba nb bb sep size
  let f := fun x => hits G A x + hits G A x + hits G Z x
  have firstf : S (V N) f = (A.length+A.length+h)*d := by
    unfold f
    rw [S_add, S_add, first s deg ba, first s deg bz, hz, Nat.add_mul, Nat.add_mul]
  have sec : S (V N) (fun y => f y*f y + 4*(hits G B y * hits G A y)) =
      S (V N) (fun y => 4*(d*hits G A y) + hits G Z y*hits G Z y) := by
    refine S_eq fun x hx => identity _ _ _ _ ?_
    rw [part, hits_all s (validV N x hx), deg x (validV N x hx)]
  rw [S_add, S_mul, mixed s u ba bb sep, S_add, S_mul, S_mul, first s deg ba] at sec
  have c := cauchy (V N) f
  rw [firstf, List.length_range] at c
  apply arithmetic size eq
  calc
    _ ≤ N * S (V N) (fun y => f y*f y) + N*(4*(A.length*B.length)) :=
      Nat.add_le_add_right c _
    _ = N * (4*(d*(A.length*d))+S (V N) (fun y => hits G Z y*hits G Z y)) := by
      rw [← Nat.mul_add, sec]
    _ ≤ N * (4*(d*(A.length*d))+Z.length*(Z.length+(d-1))) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left (second s u deg nz bz) _)
    _ = _ := by rw [hz, Nat.mul_comm A.length d, Nat.mul_assoc d]

end E552.PosComb
