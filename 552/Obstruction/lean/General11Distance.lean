import General11Count
namespace Square.General
open E552.Gap CharTwoField Quadratic Aff
open Square.Critical (plusOne translate inv_nz inv_again sizeSubtype)
variable {K : Type} [CharTwoField K] {q c m : Nat}

variable {M : Plan K q c m}

open Vertex

open Square.Geom Square.Fault Classical

/-- For each extra point we lose one ordered edge from each element of
the regular matching and both orientations of the link to its direction. -/
def lost : Strip M × Option (Option (Axis M)) → Vertex M × Vertex M
  | (s,some (some a)) => (reg a (valNZ s),reg (shift a) (recip (valNZ s)))
  | (s,some none) => (ext s,dir (recip (valNZ s)))
  | (s,none) => (dir (recip (valNZ s)),ext s)

theorem lostInj : Inj (lost (M:=M)) := by
  rintro ⟨s,_|⟨_|a⟩⟩ ⟨t,_|⟨_|b⟩⟩ h <;> simp [lost] at h ⊢
  · exact h.2
  · exact h.1
  · exact ⟨Subtype.ext (congrArg (fun x : NZ K => x.val) h.1.2),h.1.1⟩

def missing (p : Vertex M × Vertex M) := raw p.1 p.2 ∧ ¬edge p.1 p.2

theorem lostSpec (p : Vertex M × Vertex M) : missing p ↔ ∃ x, lost x=p := by
  constructor
  · rcases p with ⟨v,w⟩
    cases v <;> cases w <;> simp only [missing,raw,edge,and_not_self,not_false_eq_true,
      and_true] <;> try exact False.elim
    · rename_i a t b u
      rintro ⟨eq,skip⟩
      have one : t.val*u.val=1 :=
        Classical.byContradiction fun h => skip ⟨eq,fun e => False.elim (h e)⟩
      have hin : t.val ∈ M.U := Classical.byContradiction fun h => skip ⟨eq,fun _ => h⟩
      have du : recip t=u := Subtype.ext (cancel t.property
        ((mul_inv _ t.property).trans one.symm))
      refine ⟨(⟨t.val,hin⟩,some (some a)),?_⟩
      rw [eqShift (eq.trans one),←du]
      rfl
    · rename_i x s
      intro eq
      exact ⟨(s,none),congrArg (fun y => (dir y,ext s)) (Subtype.ext eq)⟩
    · rename_i s x
      intro eq
      exact ⟨(s,some none),congrArg (fun y => (ext s,dir y)) (Subtype.ext eq)⟩
  · rintro ⟨⟨s,_|⟨_|a⟩⟩,rfl⟩
    · exact ⟨rfl,id⟩
    · exact ⟨rfl,id⟩
    · have eq := mul_inv _ (un s)
      exact ⟨(translate a.val).trans eq.symm,fun h => h.2 eq s.property⟩

theorem lostSize (M : Plan K q c m) :
    Size (missing (M:=M)) (m*(q-2*c+2)) :=
  parametrized (prodSize (stripCount M) (optionSize (optionSize (axisCount M))))
    lost lostInj lostSpec

private theorem sumCart {A B : Type} (X : List A) (Y : List B) (f : A × B → Nat) :
    S (cart X Y) f = S X (fun x => S Y (fun y => f (x,y))) := by
  induction X with
  | nil => simp [cart,S]
  | cons x X ih =>
    change S ((Y.map (Prod.mk x)) ++ cart X Y) f = _
    rw [sAppend,ih,S_cons]
    simp [S,List.map_map,Function.comp_def]

theorem exactCost {L : List (Vertex M)} (nd : L.Nodup) (all : ∀ x, x ∈ L) :
    distance L L (fun v w => incidence (point v) (label w)) edge = m*(q-2*c+2) := by
  have eq := Critical.onList (cartND nd nd) (cartAll all all) (lostSize M) 1
  rw [sumCart,Nat.mul_one] at eq
  refine Eq.trans ?_ eq
  refine S_eq fun x _ => S_eq fun y _ => ?_
  have sub : edge x y → raw x y := fun h => (coordinates _ _).mp (flags _ _ h)
  by_cases h : edge x y
  · simp [diff,missing,coordinates,h,sub h]
  · by_cases e : raw x y <;> simp [diff,missing,coordinates,h,e]

end Square.General
#print axioms Square.General.exactCost
