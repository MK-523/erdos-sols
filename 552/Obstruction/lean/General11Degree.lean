import General11Graph
namespace Square.General
open E552.Gap CharTwoField Quadratic Aff
open Square.Critical (plusOne translate inv_nz inv_again sizeSubtype)
variable {K : Type} [CharTwoField K] {q c m : Nat}

variable {M : Plan K q c m}

open Vertex


def shift (a : Axis M) : Axis M := ⟨a.val+1,M.shift _ a.property⟩
def valNZ (s : Strip M) : NZ K := ⟨s.val,un s⟩
def recip (t : NZ K) : NZ K := ⟨t.val⁻¹,inv_nz t.property⟩

theorem degreeDir (x : NZ K) : Size (edge (M:=M) (dir x)) (q-2*c) := by
  let g := fun a : Axis M => (⟨a.val*x.val,nzMul (an a) x.property⟩ : NZ K)
  apply parametrized (axisCount M) (fun a => reg a (g a)) (fun _ _ h => (reg.inj h).1)
  intro y
  constructor
  · cases y with
    | dir _ | ext _ => exact False.elim
    | reg a t =>
      intro h
      refine ⟨a,congrArg (reg a) (Subtype.ext ?_)⟩
      change pos a t=x at h
      change a.val*x.val=t.val
      rw [←h,mul_pos]
  · rintro ⟨a,rfl⟩
    exact Subtype.ext (cancel (an a) (mul_pos a (g a)))

theorem degreeExt (s : Strip M) : Size (edge (ext s)) (q-2*c) := by
  apply parametrized (axisCount M) (fun a => reg a (valNZ s)) (fun _ _ h => (reg.inj h).1)
  intro v
  cases v with
  | dir _ | ext _ => simp [edge]
  | reg a t =>
    exact ⟨fun h => ⟨a,congrArg (reg a) (Subtype.ext (Eq.symm h))⟩,
      fun ⟨_,h⟩ => congrArg Subtype.val (reg.inj h).2.symm⟩

theorem eqAxis {a b : Axis M} (h : a.val+b.val=0) : b=a := by
  apply Subtype.ext
  rw [←undo a.val b.val,h,add_zero]

theorem eqShift {a b : Axis M} (h : a.val+b.val=1) : b=shift a := by
  apply Subtype.ext
  rw [←undo a.val b.val,h]
  rfl

theorem moved (a : Axis M) : shift a ≠ a := by
  intro e
  have eq : a.val+(shift a).val=1 := translate _
  rw [e,add_self] at eq
  exact zero_ne_one eq

def other (t : NZ K) (a b : Axis M) (ne : b≠a) : NZ K :=
  ⟨t.val⁻¹*(a.val+b.val),nzMul (inv_nz t.property) (fun h => ne (eqAxis h))⟩

theorem solves (t : NZ K) (a b : Axis M) (ne : b≠a) :
    a.val+b.val=t.val*(other t a b ne).val := by
  change _ = t.val*(t.val⁻¹*(a.val+b.val))
  rw [←mul_assoc,mul_inv _ t.property,one_mul]

open Classical in
noncomputable def pick (a : Axis M) (t : NZ K) (b : Axis M) : Vertex M :=
  if ne : b=a then dir (pos a t)
  else if h : b=shift a ∧ t.val ∈ M.U then ext ⟨t.val,h.2⟩
  else reg b (other t a b ne)

def key (a : Axis M) : Vertex M → Axis M
  | dir _ => a
  | ext _ => shift a
  | reg b _ => b

theorem right (a : Axis M) (t : NZ K) (b : Axis M) : key a (pick a t b) = b := by
  unfold pick
  split
  · exact Eq.symm ‹b=a›
  split
  · exact ‹b=shift a ∧ t.val ∈ M.U›.1.symm
  · exact rfl

theorem degreeReg (a : Axis M) (t : NZ K) : Size (edge (reg a t)) (q-2*c) := by
  classical
  apply parametrized (axisCount M) (pick a t)
  · intro b b' eq
    rw [←right a t b,eq,right]
  intro v
  constructor
  · cases v with
    | dir x =>
      intro h
      exact ⟨a,by unfold pick; rw [dif_pos rfl]; exact congrArg dir h⟩
    | ext s =>
      intro h
      change t.val=s.val at h
      have good : shift a=shift a ∧ t.val ∈ M.U := ⟨rfl,h.symm ▸ s.property⟩
      exact ⟨shift a,by unfold pick; rw [dif_neg (moved a),dif_pos good]
                        exact congrArg ext (Subtype.ext h)⟩
    | reg b u =>
      rintro ⟨eq,free⟩
      have ne : b≠a := by
        intro e
        rw [e,add_self] at eq
        exact nzMul t.property u.property eq.symm
      have skip : ¬(b=shift a ∧ t.val ∈ M.U) := by
        rintro ⟨rfl,h⟩
        exact free (eq.symm.trans (translate _)) h
      refine ⟨b,?_⟩
      unfold pick
      rw [dif_neg ne,dif_neg skip]
      exact congrArg (reg b) (Subtype.ext
        (cancel t.property ((solves t a b ne).symm.trans eq)))
  · rintro ⟨b,rfl⟩
    unfold pick
    split
    · exact rfl
    split
    · exact rfl
    · have eq := solves t a b ‹b≠a›
      exact ⟨eq,fun e h => ‹¬(b=shift a ∧ t.val ∈ M.U)› ⟨eqShift (eq.trans e),h⟩⟩

theorem degree (v : Vertex M) : Size (edge v) (q-2*c) := by
  cases v with
  | reg a t => exact degreeReg a t
  | dir x => exact degreeDir x
  | ext s => exact degreeExt s

end Square.General
