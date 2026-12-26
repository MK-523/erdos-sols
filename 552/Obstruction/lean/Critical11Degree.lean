import Critical11Graph
namespace Square.Critical
open E552.Gap CharTwoField Quadratic Aff
variable {K : Type} [CharTwoField K] {q c : Nat}

open Vertex
variable {M : Plan K q c}


theorem degreeIdeal (z : Strip M) : Size (edge (addPt z)) (q-2*c) := by
  apply parametrized (axisCount M) (fun a => reg a z.val) (fun _ _ h => (reg.inj h).1)
  intro v
  cases v <;> simp [edge]

theorem twoC (M : Plan K q c) (cp : 0<c) (room : c^2+1≤q) : 2*c≤q := by
  have len := M.lz
  rw [List.length_append,M.lf] at len
  omega

theorem degreeZero (e : Elements K q) (cp : 0<c) (room : c^2+1≤q) (a : Axis M) :
    Size (edge (reg a 0)) (q-2*c) := by
  have ff : Size (fun _ : K => True) (2*c+(q-2*c)) := by
    rw [Nat.add_sub_cancel' (twoC M cp room)]
    exact fieldCount e
  have no : 0 ∉ M.F := fun h => M.zero (List.mem_append.mpr (.inl h))
  have small : Size (fun t => t ∈ 0::M.F) (2*c) :=
    ⟨_,List.nodup_cons.mpr ⟨no,(List.nodup_append.mp M.nZ).1⟩,
      by rw [List.length_cons,M.lf]; omega,fun _ => Iff.rfl⟩
  obtain ⟨l,nd,len,mem⟩ := (ff.outside small).image (reg a) (fun _ _ _ _ h => (reg.inj h).2)
  refine ⟨l,nd,len,fun v => (mem v).trans ?_⟩
  constructor
  · rintro ⟨t,ht,rfl⟩
    have good : t ≠ 0 ∧ t ∉ M.F := by simpa using ht
    exact ⟨by rw [add_self,zero_mul],fun _ => good,fun h => False.elim (good.1 h),
      fun h => False.elim (zero_ne_one ((zero_mul _).symm.trans h))⟩
  cases v with
  | addPt z =>
    intro h
    change z.val=0 at h
    exact False.elim (M.zero (h ▸ z.property))
  | reg b t =>
    rintro ⟨eq,hit,_⟩
    have ab : a=b := by
      apply Subtype.ext
      rw [← undo a.val b.val,eq,zero_mul,add_zero]
    exact ⟨t,by simpa using hit rfl,by rw [ab]⟩

open Classical in
noncomputable def target (M : Plan K q c) (t : K) : K :=
  if t ∈ M.U then 1 else 0

theorem hit (a : Axis M) (t : K) : ∃ b : Axis M, a.val+b.val=target M t := by
  unfold target
  split
  · exact ⟨⟨a.val+1,M.shift a.val a.property⟩,translate _⟩
  · exact ⟨a,add_self _⟩

def clash (t : K) (a b : Axis M) := t ∈ M.F++M.U ∧ a.val+b.val=target M t

theorem oneClash {t : K} {a b b' : Axis M} (x : clash t a b) (y : clash t a b') :
    b=b' := by
  apply Subtype.ext
  rw [←undo a.val b.val,x.2,←y.2,undo]

theorem regularEdge {a b : Axis M} {t u : K} (nz : t ≠ 0) :
    edge (reg a t) (reg b u) ↔ a.val+b.val=t*u ∧ ¬clash t a b := by
  constructor
  · rintro ⟨eq,_,g,h⟩
    refine ⟨eq,?_⟩
    rintro ⟨mem,e⟩
    rw [eq,target] at e
    split at e
    · exact h e ‹t ∈ M.U›
    · exact (g (cancel nz (e.trans (mul_zero _).symm))).2
        ((List.mem_append.mp mem).resolve_right ‹t ∉ M.U›)
  · rintro ⟨eq,free⟩
    refine ⟨eq,fun h => False.elim (nz h),fun e => ⟨nz,?_⟩,?_⟩
    · intro f
      have out : t ∉ M.U :=
        fun h => (List.nodup_append.mp M.nZ).2.2 t f t h rfl
      exact free ⟨List.mem_append.mpr (.inl f),by rw [eq,e,mul_zero,target,if_neg out]⟩
    · intro one h
      exact free ⟨List.mem_append.mpr (.inr h),by rw [eq,one,target,if_pos h]⟩

theorem degreeNonzero (a : Axis M) (t : K) (nz : t ≠ 0) :
    Size (edge (reg a t)) (q-2*c) := by
  classical
  let u := fun b : Axis M => t⁻¹*(a.val+b.val)
  have eq (b : Axis M) : a.val+b.val=t*u b := by
    unfold u
    rw [←mul_assoc,mul_inv t nz,one_mul]
  let next := fun b : Axis M => if h : clash t a b then addPt ⟨t,h.1⟩ else reg b (u b)
  apply parametrized (axisCount M) next
  · intro b b' h
    unfold next at h
    split at h <;> split at h
    · exact oneClash ‹clash t a b› ‹clash t a b'›
    · cases h
    · cases h
    · exact (reg.inj h).1
  intro y
  constructor
  · cases y with
    | reg b v =>
      intro h
      obtain ⟨p,free⟩ := (regularEdge nz).mp h
      exact ⟨b,by unfold next; rw [dif_neg free,cancel nz ((eq b).symm.trans p)]⟩
    | addPt z =>
      intro h
      change z.val=t at h
      obtain ⟨b,hb⟩ := hit a t
      have cl : clash t a b := ⟨h ▸ z.property,hb⟩
      exact ⟨b,by unfold next; rw [dif_pos cl]; exact congrArg addPt (Subtype.ext h.symm)⟩
  · rintro ⟨b,rfl⟩
    unfold next
    split
    · exact rfl
    · exact (regularEdge nz).mpr ⟨eq b,‹¬clash t a b›⟩

theorem degree (e : Elements K q) (cp : 0<c) (room : c^2+1≤q) (v : Vertex M) :
    Size (edge v) (q-2*c) := by
  cases v with
  | addPt z => exact degreeIdeal z
  | reg a t =>
    by_cases nz : t=0
    · subst t; exact degreeZero e cp room a
    · exact degreeNonzero a t nz

end Square.Critical
