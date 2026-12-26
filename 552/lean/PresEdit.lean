import PresBase

namespace E552.Pres
open E552.Defect E552.Reg

variable {N u a b : Nat} {G R : Rows} {f : Nat → Nat}

private def del (R : Rows) (u a x : Nat) : List Nat :=
  if x = u then (R x).erase a else if x = a then (R x).erase u else R x

private def ins (R : Rows) (a b x : Nat) : List Nat :=
  if x = a then b :: R x else if x = b then a :: R x else R x

private def edge (u a x y : Nat) : Prop :=
  (x = u ∧ y = a) ∨ (x = a ∧ y = u)

private theorem flip {x y : Nat} : edge u a x y → edge u a y x := by
  rintro (h|h)
  · exact .inr ⟨h.2,h.1⟩
  · exact .inl ⟨h.2,h.1⟩

private theorem del_mem (s : Simple N R) (u a x : Nat) (hx : x < N) (y : Nat) :
    y ∈ del R u a x ↔ y ∈ R x ∧ ¬ edge u a x y := by
  have nd := s.nodup x hx
  unfold del edge
  split
  · rw [nd.mem_erase_iff]; grind
  · split
    · rw [nd.mem_erase_iff]; grind
    · grind

private theorem ins_mem (a b x y : Nat) :
    y ∈ ins R a b x ↔ y ∈ R x ∨ edge a b x y := by
  unfold ins edge
  split
  · rw [List.mem_cons]; grind
  · split
    · rw [List.mem_cons]; grind
    · grind

private theorem del_simple (s : Simple N R) (u a : Nat) : Simple N (del R u a) where
  nodup := by
    intro x hx
    unfold del
    split
    · exact (s.nodup x hx).erase _
    · split
      · exact (s.nodup x hx).erase _
      · exact s.nodup x hx
  bound := fun x hx y hy => s.bound x hx y ((del_mem s u a x hx y).mp hy).1
  loopless := fun x hx h => s.loopless x hx ((del_mem s u a x hx x).mp h).1
  symm := by
    intro x hx y hy
    obtain ⟨xy,ne⟩ := (del_mem s u a x hx y).mp hy
    exact (del_mem s u a y (s.bound x hx y xy) x).mpr ⟨s.symm x hx y xy,fun h => ne (flip h)⟩

private theorem ins_simple (s : Simple N R) (ha : a < N) (hb : b < N)
    (ne : a ≠ b) (fr : b ∉ R a) : Simple N (ins R a b) where
  nodup := by
    intro x hx
    unfold ins
    split
    · subst x
      exact List.nodup_cons.mpr ⟨fr,s.nodup _ ha⟩
    · split
      · subst x
        exact List.nodup_cons.mpr ⟨fun e => fr (s.symm b hb a e),s.nodup _ hb⟩
      · exact s.nodup x hx
  bound := by
    intro x hx y hy
    rcases (ins_mem a b x y).mp hy with e|e|e
    · exact s.bound x hx y e
    · exact e.2.symm ▸ hb
    · exact e.2.symm ▸ ha
  loopless := by
    intro x hx h
    rcases (ins_mem a b x x).mp h with e|e|e
    · exact s.loopless x hx e
    · exact ne (e.1.symm.trans e.2)
    · exact ne (e.2.symm.trans e.1)
  symm := by
    intro x hx y hy
    exact (ins_mem a b y x).mpr
      (Or.imp (s.symm x hx y) flip ((ins_mem a b x y).mp hy))

private def tick (a x : Nat) := if x = a then 1 else 0

private theorem sum_tick (ha : a < N) : S (V N) (tick a) = 1 := by
  have sub : [a] ⊆ V N := by
    intro z hz
    exact List.mem_range.mpr ((List.mem_singleton.mp hz).symm ▸ ha)
  unfold tick V
  simpa [S_const] using
    (S_sub (by simp : [a].Nodup) List.nodup_range sub (fun _ => 1)).symm

private theorem del_degree (s : Simple N R) (hu : u < N) (e : a ∈ R u) (x) :
    (del R u a x).length + tick u x + tick a x = (R x).length := by
  have ne : u ≠ a := fun eq => s.loopless u hu (eq.symm ▸ e)
  by_cases eq : x = u
  · subst x
    have := List.length_pos_of_mem e
    simp only [del,tick,if_true,if_neg ne,List.length_erase_of_mem e]
    omega
  by_cases eq' : x = a
  · subst x
    have ea := s.symm u hu a e
    have := List.length_pos_of_mem ea
    simp only [del,tick,if_true,if_neg eq,List.length_erase_of_mem ea]
    omega
  simp [del,tick,eq,eq']

private theorem ins_degree (R : Rows) (ne : a ≠ b) (x) :
    (ins R a b x).length = (R x).length + tick a x + tick b x := by
  unfold ins tick
  split <;> split <;> simp <;> omega

private theorem del_vol (s : Simple N R) (hu : u < N) (e : a ∈ R u) :
    Vol N (del R u a) + 2 = Vol N R := by
  have h : S (V N) (fun x => (del R u a x).length + tick u x + tick a x) = Vol N R :=
    S_eq fun x _ => del_degree s hu e x
  rw [S_add,S_add,sum_tick hu,sum_tick (s.bound _ hu _ e)] at h
  exact h

private theorem ins_vol (R : Rows) (ha : a < N) (hb : b < N) (ne : a ≠ b) :
    Vol N (ins R a b) = Vol N R + 2 := by
  have h : Vol N (ins R a b) = S (V N) (fun x => (R x).length + tick a x + tick b x) :=
    S_eq fun x _ => ins_degree R ne x
  rw [S_add,S_add,sum_tick ha,sum_tick hb] at h
  exact h

/-- A reduction by one undirected edge would require removing more than t edges. -/
def Stable (n : Nat) (G R : Rows) (f : Nat → Nat) (t : Nat) : Prop :=
  Sub n G R f ∧ ∀ T, Sub n G T f → diff n R T ≤ 2*t → Vol n T + 2 ≠ Vol n R

/-- Deleting an edge between two vertices with spare degree would reduce volume. -/
theorem tight {n x a t : Nat} {G R : Rows} (h : Stable n G R f (t+1))
    (hx : x < n) (sp : Spare f R x) (e : a ∈ R x) : (R a).length = f a := by
  obtain ⟨⟨s,sub,lo⟩,minim⟩ := h
  have ha := s.bound x hx a e
  have ax : a ≠ x := fun eq => s.loopless x hx (eq ▸ e)
  have low := lo _ ha
  apply Classical.byContradiction
  intro ne
  unfold Spare at sp
  have valid : Sub n G (del R x a) f := by
    refine ⟨del_simple s _ _,fun i hi j hj =>
      sub i hi ((del_mem s x a i hi j).mp hj).1,?_⟩
    intro i hi
    have v := del_degree s hx e i
    have := lo _ hi
    unfold tick at v
    split at v <;> split at v <;> subst_vars <;> omega
  have close : diff n R (del R x a) ≤ 2 := by
    apply diff_one s hx ha
    intro i hi j hj dis
    apply (del_mem s x a i hi j).mpr
    refine ⟨hj,?_⟩
    unfold edge
    unfold Dist at dis
    grind
  exact minim _ valid (by omega) (del_vol s hx e)

theorem nonreg {n t : Nat} {G R : Rows} (h : Stable n G R f t)
    (ev : (S (V n) f)%2 = 0) (bad : ¬ ∀ x, x < n → (R x).length = f x) :
    ∃ x y, x < n ∧ y < n ∧ Two f R x y := by
  obtain ⟨⟨s,_,lo⟩,_⟩ := h
  have ex : ∃ x, x < n ∧ Spare f R x := by
    apply Classical.byContradiction
    intro no
    apply bad
    intro x hx
    exact Nat.le_antisymm (Nat.le_of_not_lt fun gt => no ⟨x,hx,gt⟩) (lo _ hx)
  obtain ⟨x,hx,sp⟩ := ex
  by_cases hi : f x+2 ≤ (R x).length
  · exact ⟨x,x,hx,hx,sp,sp,fun _ => hi⟩
  by_cases e : ∃ y, y < n ∧ Spare f R y ∧ x ≠ y
  · obtain ⟨y,hy,sy,ne⟩ := e
    exact ⟨x,y,hx,hy,sp,sy,fun he => False.elim (ne he)⟩
  have degree : S (V n) (hits R (V n)) = S (V n) (fun z => f z + tick x z) := by
    refine S_eq fun z hz => ?_
    have zb := List.mem_range.mp hz
    rw [hits_all s zb]
    unfold tick
    by_cases zx : z = x
    · subst z
      unfold Spare at sp
      rw [if_pos rfl]
      omega
    · have le : (R z).length ≤ f z :=
        Nat.le_of_not_lt fun gt => e ⟨z,zb,gt,Ne.symm zx⟩
      rw [if_neg zx]
      have := lo _ zb
      omega
  have pe : S (V n) (hits R (V n)) % 2 = 0 := evenOverlap s _ (validV n)
  rw [degree,S_add,sum_tick hx] at pe
  omega

private theorem distinct {i j : Nat} (h : Dist i j u a) : ¬ edge u a i j := by
  unfold edge
  unfold Dist at h
  grind

/-- Replace xa by ab. The spare unit at x moves to b, even when the
    other unit is at x or b. Only the two specified edge states change. -/
theorem shift {n x a b v t : Nat} {G R : Rows} (s : Simple n G) (h : Stable n G R f (t+1))
    (hx : x < n) (hv : v < n) (sp : Two f R x v) (e : a ∈ R x) (fresh : Free G R a b) :
    ∃ T, Stable n G T f t ∧ Two f T b v ∧
      (∀ i j, j ∈ R i → Dist i j x a → j ∈ T i) ∧
      (∀ i j, Free G R i j → Dist i j a b → Free G T i j) := by
  obtain ⟨⟨r,sub,lo⟩,minim⟩ := h
  have ha := r.bound x hx a e
  have hb := s.bound a ha b fresh.1
  have ab : a ≠ b := fun eq => s.loopless a ha (eq.symm ▸ fresh.1)
  have xb : x ≠ b := fun eq => fresh.2 (eq ▸ r.symm _ hx _ e)
  let D := del R x a
  let T := ins D a b
  have free : b ∉ D a := fun mem => fresh.2 ((del_mem r x a a ha b).mp mem).1
  have simpT : Simple n T := ins_simple (del_simple r x a) ha hb ab free
  have deg (i : Nat) : (T i).length + tick x i = (R i).length + tick b i := by
    have d1 : (D i).length + tick x i + tick a i = (R i).length := del_degree r hx e i
    have d2 : (T i).length = (D i).length + tick a i + tick b i := ins_degree D ab i
    omega
  obtain ⟨sx,sv,both⟩ := sp
  unfold Spare at sx sv
  have val : Sub n G T f := by
    refine ⟨simpT,?_,?_⟩
    · intro i hi j hj
      rcases (ins_mem a b i j).mp hj with hj|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact sub i hi ((del_mem r x a i hi j).mp hj).1
      · exact fresh.1
      · exact s.symm _ ha _ fresh.1
    · intro i hi
      have h := deg i
      have := lo i hi
      unfold tick at h
      split at h <;> split at h <;> subst_vars <;> omega
  have same : Vol n T = Vol n R := (ins_vol D ha hb ab).trans (del_vol r hx e)
  have near : diff n R T ≤ 2 := by
    apply diff_one r hx ha
    intro i hi j hj dis
    exact (ins_mem a b i j).mpr (.inl ((del_mem r x a i hi j).mpr ⟨hj,distinct dis⟩))
  have st : Stable n G T f t := by
    refine ⟨val,?_⟩
    intro U hu dif
    rw [same]
    have tri := diff_triangle r simpT hu.1
    exact minim U hu (by omega)
  refine ⟨T,st,?_,?_,?_⟩
  · have db := deg b
    have dv := deg v
    have lb := lo b hb
    unfold tick at db dv
    rw [if_neg (Ne.symm xb),if_pos rfl] at db
    refine ⟨show f b < (T b).length by omega,?_,?_⟩
    · unfold Spare
      by_cases vx : v = x
      · have := both vx.symm
        subst v
        rw [if_pos rfl,if_neg xb] at dv
        omega
      · rw [if_neg vx] at dv
        omega
    · intro bv
      subst v
      omega
  · intro i j hj neq
    apply (ins_mem a b i j).mpr
    left
    by_cases hi : i < n
    · exact (del_mem r x a i hi j).mpr ⟨hj,distinct neq⟩
    · simpa [D,del,show i ≠ x by omega,show i ≠ a by omega] using hj
  · intro i j freeij neq
    refine ⟨freeij.1,fun mem => ?_⟩
    rcases (ins_mem a b i j).mp mem with hj|edge'
    · apply freeij.2
      by_cases hi : i < n
      · exact ((del_mem r x a i hi j).mp hj).1
      · simpa [D,del,show i ≠ x by omega,show i ≠ a by omega] using hj
    · exact distinct neq edge'

#print axioms E552.Pres.tight
#print axioms E552.Pres.nonreg
#print axioms E552.Pres.shift
end E552.Pres

