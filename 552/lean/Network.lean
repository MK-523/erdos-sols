import PresSplit
import PosSpecCore

namespace E552.Network
open E552.Defect E552.PosSpec
variable {N x z g d p : Nat} {G H : Rows}

/-- Directed two-step relations whose first edge has been deleted.
    Exclude returns to the source. -/
def L (N : Nat) (G H : Rows) (x : Nat) : List Nat :=
  (List.range N).filter fun z =>
    decide (x ≠ z ∧ 0 < hits G (Pres.Minus G H x) z)

theorem mem_L :
    z ∈ L N G H x ↔ z<N ∧ x≠z ∧ ∃ i, i ∈ Pres.Minus G H x ∧ i ∈ G z := by
  simp only [L,List.mem_filter,List.mem_range,decide_eq_true_eq,hit_pos]

theorem sub_D (u : UniqueCommon N G) (sub : ∀ x, x<N → H x ⊆ G x) (xb : x<N) :
    L N G H x ⊆ D N H x := by
  intro z hz
  obtain ⟨zb,ne,i,ix,iz⟩ := mem_L.mp hz
  obtain ⟨gi,no⟩ := Pres.minus_mem.mp ix
  refine mem_D.mpr ⟨zb,ne,?_⟩
  rintro ⟨j,jx,jz⟩
  have eq := u x xb z zb ne j (sub x xb jx) (sub z zb jz) i gi iz
  exact no (eq ▸ jx)

theorem nodup_L (N : Nat) (G H : Rows) (x : Nat) : (L N G H x).Nodup :=
  List.filter_sublist.nodup List.nodup_range

theorem bound_L : Valid N (L N G H x) := fun _ h => (mem_L.mp h).1

/-- Each new defect arises by deleting the first or second edge of the
    two-step path in G. Deleting both edges produces both orientations. -/
theorem union_iff (u : UniqueCommon N G) (sub : ∀ x, x<N → H x ⊆ G x)
    (xb : x<N) (zb : z<N) :
    z ∈ L N G H x ∨ x ∈ L N G H z ↔ z ∈ D N H x ∧ z ∉ D N G x := by
  constructor
  · rintro (h|h)
    · refine ⟨sub_D u sub xb h,?_⟩
      obtain ⟨_,_,i,ix,iz⟩ := mem_L.mp h
      exact fun e => (mem_D.mp e).2.2 ⟨i,(Pres.minus_mem.mp ix).1,iz⟩
    · refine ⟨(simple_D N H).symm z zb x (sub_D u sub zb h),?_⟩
      obtain ⟨_,_,i,iz,ix⟩ := mem_L.mp h
      exact fun e => (mem_D.mp e).2.2 ⟨i,ix,(Pres.minus_mem.mp iz).1⟩
  · rintro ⟨h,no⟩
    obtain ⟨_,ne,out⟩ := mem_D.mp h
    have some : ∃ i, i ∈ G x ∧ i ∈ G z := by
      apply Classical.byContradiction
      exact fun e => no (mem_D.mpr ⟨zb,ne,e⟩)
    obtain ⟨i,ix,iz⟩ := some
    by_cases e : i ∈ H x
    · exact .inr (mem_L.mpr ⟨xb,Ne.symm ne,i,Pres.minus_mem.mpr
        ⟨iz,fun j => out ⟨i,e,j⟩⟩,ix⟩)
    · exact .inl (mem_L.mpr ⟨zb,ne,i,Pres.minus_mem.mpr ⟨ix,e⟩,iz⟩)

private theorem count_row {T : List Nat} {f : Nat → Nat}
    (xb : x<N) (_loss : g=d+p)
    (nd : T.Nodup) (bd : Valid N T)
    (mem : ∀ z, z<N → (z ∈ T ↔ x≠z ∧ 0<f z))
    (total : S (V N) f = p*g) (diag : f x = p)
    (one : ∀ z, z<N → x≠z → f z ≤ 1) :
    T.length = p*(g-1) := by
  have st : T ⊆ V N := fun _ h => List.mem_range.mpr (bd _ h)
  have sx : [x] ⊆ V N := by simp [V,xb]
  have eq : S (V N) f = S (V N) (fun z =>
      (if z ∈ [x] then p else 0) + (if z ∈ T then 1 else 0)) := by
    refine S_eq fun z hz => ?_
    have zb := List.mem_range.mp hz
    simp only [mem z zb]
    by_cases ne : x=z
    · subst z; simp [diag]
    · have := one z zb ne
      by_cases h : f z=0
      · simp [h,Ne.symm ne]
      · simp [ne,Ne.symm ne,show f z=1 by omega]
  rw [total,S_add,← S_sub (by simp) List.nodup_range sx (fun _ => p),
    ← S_sub nd List.nodup_range st (fun _ => 1),S_const,S_const,
    List.length_singleton,Nat.one_mul,Nat.mul_one] at eq
  by_cases h : g=0
  · rw [h,Nat.mul_zero] at eq
    rw [h, show (0:Nat)-1=0 by rfl,Nat.mul_zero]; omega
  · have e := congrArg (fun i => p*i) (show g=(g-1)+1 by omega)
    rw [Nat.mul_add,Nat.mul_one] at e
    omega

private theorem total_hits {A : List Nat} (s : Simple N G)
    (deg : ∀ x, x<N → (G x).length=g) (bd : Valid N A) :
    S (V N) (hits G A) = A.length*g := by
  rw [hits_swap s (validV _) bd,← S_const]
  exact S_eq fun i hi => (hits_all s (bd i hi)).trans (deg _ (bd i hi))

private theorem one_hit {A : List Nat} {T : Rows}
    (s : Simple N G) (u : UniqueCommon N G)
    (xb : x<N) (nd : A.Nodup) (ax : A ⊆ G x)
    (sub : ∀ z, z<N → T z ⊆ G z) (z) (zb : z<N) (ne : x≠z) : hits T A z ≤ 1 := by
  have e : (A.filter fun i => decide (i ∈ T z)) ⊆
      ((G x).filter fun i => decide (i ∈ G z)) := by
    intro i hi
    exact List.mem_filter.mpr ⟨ax (List.mem_filter.mp hi).1,
      decide_eq_true (sub z zb (of_decide_eq_true (List.mem_filter.mp hi).2))⟩
  exact Nat.le_trans ((List.filter_sublist.nodup nd).length_le_of_subset e)
    (common_le_one s u xb zb ne)

theorem outdegree (s : Simple N G) (u : UniqueCommon N G)
    (deg : ∀ x, x<N → (G x).length=g) (sh : Simple N H)
    (sub : ∀ x, x<N → H x ⊆ G x) (reg : ∀ x, x<N → (H x).length=d)
    (loss : g=d+p) (xb : x<N) : (L N G H x).length = p*(g-1) := by
  obtain ⟨sp,lp⟩ := Pres.minus s sh sub
  have h := lp x xb
  rw [reg _ xb,deg _ xb] at h
  have eq : (Pres.Minus G H x).length = p := by omega
  have sm : Pres.Minus G H x ⊆ G x := fun _ e => (Pres.minus_mem.mp e).1
  refine count_row (f:=hits G (Pres.Minus G H x)) xb loss (nodup_L _ _ _ _) bound_L
    ?_ ?_ ?_ (one_hit s u xb (sp.nodup x xb) sm (fun _ _ => List.Subset.refl _))
  · intro z zb
    simp [mem_L,zb,hit_pos]
  · rw [total_hits s deg (sp.bound x xb),eq]
  · unfold hits
    rw [List.filter_eq_self.mpr (fun _ m => decide_eq_true (sm m)),eq]

theorem indegree (s : Simple N G) (u : UniqueCommon N G)
    (deg : ∀ x, x<N → (G x).length=g) (sh : Simple N H)
    (sub : ∀ x, x<N → H x ⊆ G x) (reg : ∀ x, x<N → (H x).length=d)
    (loss : g=d+p) (xb : x<N) :
    ((List.range N).filter fun z => decide (x ∈ L N G H z)).length = p*(g-1) := by
  obtain ⟨sp,lp⟩ := Pres.minus s sh sub
  have eq (i) (ib : i<N) : (Pres.Minus G H i).length = p := by
    have h := lp i ib
    rw [reg _ ib,deg _ ib] at h
    omega
  have sm (i) (_ : i<N) : Pres.Minus G H i ⊆ G i := fun _ e => (Pres.minus_mem.mp e).1
  refine count_row (f:=hits (Pres.Minus G H) (G x)) xb loss
    (List.filter_sublist.nodup List.nodup_range)
    (fun _ h => List.mem_range.mp (List.mem_filter.mp h).1) ?_ ?_ ?_
    (one_hit s u xb (s.nodup x xb) (List.Subset.refl _) sm)
  · intro z zb
    simp [mem_L,zb,xb,hit_pos,ne_comm,and_comm]
  · rw [total_hits sp eq (s.bound x xb),deg _ xb,Nat.mul_comm]
  · rw [hits_row sp xb (s.nodup x xb) (s.bound x xb)]
    have he : S (Pres.Minus G H x) (fun y => if y ∈ G x then 1 else 0) =
        S (Pres.Minus G H x) (fun _ => 1) := S_eq fun _ hy => if_pos (sm x xb hy)
    rw [he,S_const,Nat.mul_one,eq x xb]

#print axioms outdegree
#print axioms indegree
#print axioms union_iff
end E552.Network
