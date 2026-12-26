import Star11Pairs
namespace Square.Star
open E552.Gap CharTwoField Quadratic Aff
open Square.Critical (plusOne translate inv_nz inv_again sizeSubtype)
open Square.General
variable {K : Type} [CharTwoField K] {q c m : Nat} {M : Plan K q c m}

variable (P : Match M)

open General.Vertex

inductive Node (M : Plan K q c m) where
  | old (v : Vertex M)
  | zero (a : Axis M)

open Node

def spot : Node M → Point K
  | old v => point v
  | zero a => .aff 0 a.val⁻¹

def tag : Node M → Line K
  | old v => label v
  | zero a => .line (some 0) a.val⁻¹

private theorem freshSpot (v : Vertex M) (a : Axis M) : point v≠Point.aff 0 a.val⁻¹ := by
  cases v with
  | dir _ => exact fun h => by cases h
  | reg b t => exact fun h => (pos b t).property (Point.aff.inj h).1
  | ext s => exact fun h => inv_nz (un s) (Point.aff.inj h).1

private theorem freshTag (v : Vertex M) (a : Axis M) :
    label v≠Line.line (some 0) a.val⁻¹ := by
  cases v with
  | dir _ => exact fun h => by cases h
  | reg b t => exact fun h => (pos b t).property (Option.some.inj (Line.line.inj h).1)
  | ext s => exact fun h => inv_nz (un s) (Option.some.inj (Line.line.inj h).1)

theorem spotInj : Inj (spot (M:=M)) := by
  intro v w h
  cases v <;> cases w <;> simp only [spot] at h
  · exact congrArg old (pointInj h)
  · exact False.elim (freshSpot _ _ h)
  · exact False.elim (freshSpot _ _ h.symm)
  · exact congrArg zero (Subtype.ext (inverseInj (an _) (an _) (Point.aff.inj h).2))

theorem tagInj : Inj (tag (M:=M)) := by
  intro v w h
  cases v <;> cases w <;> simp only [tag] at h
  · exact congrArg old (labelInj h)
  · exact False.elim (freshTag _ _ h)
  · exact False.elim (freshTag _ _ h.symm)
  · exact congrArg zero (Subtype.ext (inverseInj (an _) (an _) (Line.line.inj h).2))

def cut : Vertex M → Vertex M → Prop
  | reg a t, y => selected P a t ∧ reg (P.mate a) (along P a t)=y
  | _,_ => False

def touch : Vertex M → Axis M → Prop
  | reg a t, b => a=b ∧ selected P a t
  | _,_ => False

theorem cutSym (v w : Vertex M) (h : cut P v w) : cut P w v := by
  cases v with
  | reg a t =>
    obtain ⟨s,rfl⟩ := h
    exact ⟨pairedSelected _ _ _ s,by rw [along_back,P.invol]⟩
  | _ => exact False.elim h

/-- Each deleted matching edge supplies two new spokes, one for each end. -/
def link : Node M → Node M → Prop
  | old v,old w => edge v w ∧ ¬cut P v w
  | old v,zero a | zero a,old v => touch P v a
  | zero _,zero _ => False

theorem symmetric (v w : Node M) : link P v w → link P w v := by
  cases v <;> cases w <;> try exact id
  exact fun h => ⟨sym _ _ h.1,fun a => h.2 (cutSym _ _ _ a)⟩

theorem simple (v : Node M) : ¬link P v v := by
  cases v with
  | old w => exact fun h => irrel w h.1
  | zero _ => exact id

theorem represent (v w : Node M) : link P v w → incidence (spot v) (tag w) := by
  cases v with
  | old x =>
    cases w with
    | old y => exact fun h => flags _ _ h.1
    | zero a =>
      cases x with
      | reg b t =>
        rintro ⟨rfl,_⟩
        simp [spot,tag,point,incidence,intercept,zero_mul,zero_add]
      | _ => exact False.elim
  | zero a =>
    cases w with
    | zero _ => exact False.elim
    | old y =>
      cases y with
      | reg b t =>
        rintro ⟨rfl,_⟩
        simp [spot,tag,label,incidence,intercept,mul_zero,zero_add]
      | _ => exact False.elim

end Square.Star
