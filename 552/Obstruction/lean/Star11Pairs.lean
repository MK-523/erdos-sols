import Star11Match
namespace Square.Star
open E552.Gap CharTwoField Quadratic Aff
open Square.Critical (plusOne translate inv_nz inv_again sizeSubtype)
open Square.General
variable {K : Type} [CharTwoField K] {q c m : Nat} {M : Plan K q c m}

variable (P : Match M)

open Classical General.Vertex

noncomputable def rank (a : Axis M) : Nat := M.A.idxOf a.val

theorem rankInj : Inj (rank (M:=M)) := by
  intro a b h
  unfold rank at h
  have eq := congrArg (fun i => M.A[i]?) h
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem a.property),
    List.getElem_idxOf,List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem b.property),
    List.getElem_idxOf] at eq
  exact Subtype.ext (Option.some.inj eq)

def along (a : Axis M) (u : NZ K) : NZ K := other u a (P.mate a) (P.moved a)

theorem along_eq (a : Axis M) (u : NZ K) :
    a.val+(P.mate a).val=u.val*(along P a u).val := solves _ _ _ _

theorem along_edge (a : Axis M) (u : NZ K) :
    edge (reg a u) (reg (P.mate a) (along P a u)) := by
  have eq := along_eq P a u
  exact ⟨eq,fun h => False.elim (P.diff a (eqShift (eq.trans h)))⟩

theorem along_back (a : Axis M) (u : NZ K) :
    along P (P.mate a) (along P a u)=u := by
  apply Subtype.ext
  apply cancel (along P a u).property
  rw [←along_eq,P.invol,add_comm,along_eq,mul_comm]

def indexNZ (a : Axis M) : NZ K := ⟨a.val,an a⟩

/-- On each matched pair of axes, take d field positions on one side
and the d adjacent positions on the other side. -/
noncomputable def pickPos (a b : Axis M) : NZ K :=
  if rank a<rank (P.mate a) then indexNZ b else along P (P.mate a) (indexNZ b)

theorem paired (a b : Axis M) : along P a (pickPos P a b)=pickPos P (P.mate a) b := by
  have neq : rank (P.mate a)≠rank a := fun e => P.moved a (rankInj e)
  unfold pickPos
  rw [P.invol]
  by_cases h : rank a<rank (P.mate a)
  · rw [if_pos h,if_neg (by omega)]
  · rw [if_neg h,if_pos (by omega)]
    have e := along_back P (P.mate a) (indexNZ b)
    rw [P.invol] at e
    exact e

theorem pickInj (a : Axis M) : Inj (pickPos P a) := by
  intro b c eq
  unfold pickPos at eq
  split at eq
  · exact Subtype.ext (congrArg (fun z : NZ K => z.val) eq)
  · have e := congrArg (along P (P.mate (P.mate a))) eq
    rw [along_back,along_back] at e
    exact Subtype.ext (congrArg (fun z : NZ K => z.val) e)

def selected (a : Axis M) (u : NZ K) := ∃ b, pickPos P a b=u

theorem pairedSelected (a : Axis M) (u : NZ K) (h : selected P a u) :
    selected P (P.mate a) (along P a u) := by
  obtain ⟨b,rfl⟩ := h
  exact ⟨b,(paired _ _ _).symm⟩

end Square.Star
