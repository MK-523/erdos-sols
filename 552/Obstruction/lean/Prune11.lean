import Pins

namespace E552.Counting
open E552.Defect E552.Reg

variable {N u a : Nat} {R : Rows}

private def del (R : Rows) (u a x : Nat) : List Nat :=
  if x = u then (R x).erase a else if x = a then (R x).erase u else R x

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

private theorem del_vol (s : Simple N R) (hu : u < N) (e : a ∈ R u) :
    Vol N (del R u a) + 2 = Vol N R := by
  have h : S (V N) (fun x => (del R u a x).length + tick u x + tick a x) = Vol N R :=
    S_eq fun x _ => del_degree s hu e x
  rw [S_add,S_add,sum_tick hu,sum_tick (s.bound _ hu _ e)] at h
  exact h


private def remaining (L : List Rows) (x y : Nat) : List Rows :=
  L.filter fun J => decide (y ∉ J x)

private theorem count_row {c d x : Nat} (s : Simple N R) (hx : x<N)
    (cap : (R x).length ≤ d+c) {L : List Rows}
    (good : ∀ J ∈ L, Reg.Sub N R J d) :
    S (R x) (fun y => (remaining L x y).length) ≤ c*L.length := by
  induction L with
  | nil =>
    have z := S_const (R x) 0
    simpa [remaining] using Nat.le_of_eq z
  | cons J L ih =>
    rw [List.forall_mem_cons] at good
    have sup := good.1.2.1 x hx
    have jdeg := good.1.2.2 x hx
    have nd := good.1.1.nodup x hx
    have ndr := s.nodup x hx
    have row : S (R x) (fun y => if y ∉ J x then 1 else 0) + (J x).length = (R x).length := by
      have old := S_sub nd ndr sup (fun _ => 1)
      rw [S_const,Nat.mul_one] at old
      rw [old,← S_add]
      conv => rhs; rw [← Nat.mul_one (R x).length,← S_const]
      refine S_eq fun y _ => ?_
      by_cases b : y ∈ J x <;> simp [b]
    have split : S (R x) (fun y => (remaining (J::L) x y).length) =
        S (R x) (fun y => (if y ∉ J x then 1 else 0) + (remaining L x y).length) := by
      refine S_eq fun y _ => ?_
      by_cases b : y ∈ J x <;> simp [remaining,b,Nat.add_comm]
    rw [split,S_add,List.length_cons,Nat.mul_add,Nat.mul_one]
    have h := ih good.2
    omega

private theorem choose {k c d : Nat} {K : Rows} {L : List Rows} {A : List Nat}
    (pos : 0<N) (hk : 0<k) (s : Simple N R)
    (deg : ∀ x, x<N → (R x).length ≤ d+c)
    (pins : Reg.Sub N R K 0)
    (good : ∀ J ∈ L, Reg.Sub N R J d)
    (na : A.Nodup) (ba : Valid N A)
    (hi : N*k ≤ (32*c*c)*S A (hits (Pres.Minus R K) A)) :
    ∃ x ∈ A, ∃ y ∈ A, y ∈ R x ∧ y ∉ K x ∧ k*(remaining L x y).length ≤ 32*c*c*c*L.length := by
  apply Classical.byContradiction
  intro no
  have lower (x) (hx : x ∈ A) :
      (32*c*c*c*L.length+1)*hits (Pres.Minus R K) A x ≤ k*(c*L.length) := by
    rw [hits_row (Pres.minus s pins.1 pins.2.1).1 (ba x hx) na ba,Pres.Minus,S_filter,← S_mul]
    refine Nat.le_trans ?_ (Nat.mul_le_mul_left k
      (count_row s (ba x hx) (deg x (ba x hx)) good))
    rw [← S_mul]
    refine S_le fun y hy => ?_
    by_cases n : y ∈ K x
    · simp [n]
    by_cases z : y ∈ A
    · simp only [n,not_false_eq_true,decide_true,if_true, z,Nat.mul_one]
      exact Nat.lt_of_not_ge (fun h => no ⟨x,hx,y,z,hy,n,h⟩)
    · simp [z]
  have all := S_le lower
  rw [S_mul,S_const] at all
  have cap : A.length ≤ N := by
    have aa : A ⊆ V N := fun y hy => List.mem_range.mpr (ba y hy)
    have b := na.length_le_of_subset aa
    rw [List.length_range] at b
    exact b
  have high := Nat.le_trans all (Nat.mul_le_mul_right (k*(c*L.length)) cap)
  rw [← Nat.mul_assoc] at high
  have both := Nat.le_trans high (Nat.mul_le_mul_right (c*L.length) hi)
  rw [show 32*c*c*S A (hits (Pres.Minus R K) A)*(c*L.length) =
      32*c*c*c*L.length*S A (hits (Pres.Minus R K) A) by ac_rfl,Nat.add_mul,Nat.one_mul] at both
  have z : S A (hits (Pres.Minus R K) A)=0 := by omega
  rw [z,Nat.mul_zero] at hi
  exact (Nat.not_lt_of_ge hi) (Nat.mul_pos pos hk)

/-- Delete an unpinned internal edge between high-degree vertices so that the
    list of surviving minimum-degree candidates contracts uniformly. -/
theorem prune {N k c d : Nat} {R : Rows} {K : Rows} {L : List Rows} {A : List Nat}
    (pos : 0<N) (hk : 0<k) (s : Simple N R)
    (deg : ∀ x, x<N → (R x).length ≤ d+c)
    (low : ∀ x, x<N → d+1 ≤ (R x).length)
    (pins : Reg.Sub N R K 0)
    (good : ∀ J ∈ L, Reg.Sub N R J d)
    (na : A.Nodup) (ba : Defect.Valid N A)
    (lo : ∀ x ∈ A, d+1 < (R x).length)
    (hi : N*k ≤ (32*c*c)*Defect.S A (Defect.hits (Pres.Minus R K) A)) :
    ∃ T : Rows, ∃ M : List Rows, Reg.Sub N R T (d+1) ∧ Reg.Sub N T K 0 ∧ Reg.Vol N T + 2 = Reg.Vol N R ∧
      k*M.length ≤ 32*c*c*c*L.length ∧ (∀ J ∈ M, Reg.Sub N T J d) ∧
      (∀ J ∈ L, Reg.Sub N T J d → J ∈ M) := by
  obtain ⟨x,hx,y,hy,e,pinfree,cut⟩ := choose pos hk s deg pins good na ba hi
  have xb := ba x hx
  have yb := ba y hy
  have ne : x ≠ y := fun h => s.loopless x xb (h.symm ▸ e)
  refine ⟨del R x y,remaining L x y,⟨del_simple s _ _,fun v hv w hw =>
    ((del_mem s x y v hv w).mp hw).1,?_⟩,?_,del_vol s xb e,cut,?_,?_⟩
  · intro v hv
    have dm := del_degree s xb e v
    have l := low v hv
    have i := lo x hx
    have j := lo y hy
    unfold tick at dm
    by_cases vx : v=x
    · subst v; rw [if_pos rfl,if_neg ne] at dm; omega
    by_cases vy : v=y
    · subst v; rw [if_neg vx,if_pos rfl] at dm; omega
    rw [if_neg vx,if_neg vy] at dm
    omega
  · refine ⟨pins.1,?_,pins.2.2⟩
    intro a ha b hb
    refine (del_mem s x y a ha b).mpr ⟨pins.2.1 a ha hb,?_⟩
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact pinfree hb
    · exact pinfree (pins.1.symm a ha b hb)
  · intro J hJ
    obtain ⟨j,fr⟩ := List.mem_filter.mp hJ
    have free : y ∉ J x := of_decide_eq_true fr
    obtain ⟨sj,sub,l⟩ := good J j
    refine ⟨sj,?_,l⟩
    intro a ha b hb
    refine (del_mem s x y a ha b).mpr ⟨sub a ha hb,?_⟩
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact free hb
    · exact free (sj.symm a ha b hb)
  · intro J hJ ok
    refine List.mem_filter.mpr ⟨hJ,decide_eq_true ?_⟩
    intro j
    exact ((del_mem s x y x xb y).mp (ok.2.1 x xb j)).2 (.inl ⟨rfl,rfl⟩)

#print axioms prune
end E552.Counting
