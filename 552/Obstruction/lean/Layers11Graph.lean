import Layers11Base
namespace Square.Layers
open E552.Gap CharTwoField Quadratic Aff
open Square.Critical (plusOne translate inv_nz inv_again sizeSubtype)
open Square.General Square.Star
variable {K : Type} [CharTwoField K] {q c m h n : Nat} {M : Plan K q c m}

variable {V : Type} {L : Labels M h} {F : Family M h}
open General.Vertex Star.Node

variable (B : BaseGraph L F V n)


abbrev More (K : Type) [CharTwoField K] (V : Type) (h : Nat) := V ⊕ (Fin h × NZ K)

def left (a : Axis M) (t : NZ K) (i : Fin h) : V :=
  B.old ((F.play i).mate a) (along (F.play i) a t)

def right (L : Labels M h) (a : Axis M) (t : NZ K) (i : Fin h) : Fin h × NZ K :=
  (i,cross L i a t)

def removed (v w : V) : Prop :=
  ∃ a t, B.old a t=v ∧ ∃ i, left B a t i=w

def added (v : V) (w : Fin h × NZ K) : Prop :=
  ∃ a t, B.old a t=v ∧ ∃ i, right L a t i=w

def connect : More K V h → More K V h → Prop
  | .inl v,.inl w => B.adj v w ∧ ¬removed B v w
  | .inl v,.inr w | .inr w,.inl v => added B v w
  | .inr _,.inr _ => False

theorem removedSym (v w : V) (p : removed B v w) : removed B w v := by
  obtain ⟨a,t,rfl,i,rfl⟩ := p
  refine ⟨(F.play i).mate a,along (F.play i) a t,rfl,i,?_⟩
  unfold left
  rw [along_back,(F.play i).invol]

theorem symmetricMore (v w : More K V h) : connect B v w → connect B w v := by
  cases v <;> cases w <;> try exact id
  exact fun p => ⟨B.sym _ _ p.1,fun z => p.2 (removedSym B _ _ z)⟩

theorem simpleMore (v : More K V h) : ¬connect B v v := by
  cases v with
  | inl x => exact fun p => B.irr x p.1
  | inr _ => exact id

def newPoint : More K V h → Point K
  | .inl v => B.p v
  | .inr (i,x) => .aff x.val (L.val i).val

def newLine : More K V h → Line K
  | .inl v => B.r v
  | .inr (i,x) => .line (some x.val) (L.val i).val

theorem newPointInj : Inj (newPoint B) := by
  rintro (v|⟨i,x⟩) (w|⟨j,y⟩) eq
  · exact congrArg Sum.inl (B.ip eq)
  · exact False.elim (B.np v j y eq)
  · exact False.elim (B.np w i x eq.symm)
  · obtain ⟨xy,z⟩ := Point.aff.inj eq
    exact congrArg Sum.inr (Prod.ext (L.inj (Subtype.ext z)) (Subtype.ext xy))

theorem newLineInj : Inj (newLine B) := by
  rintro (v|⟨i,x⟩) (w|⟨j,y⟩) eq
  · exact congrArg Sum.inl (B.ir eq)
  · exact False.elim (B.nr v j y eq)
  · exact False.elim (B.nr w i x eq.symm)
  · obtain ⟨xy,z⟩ := Line.line.inj eq
    exact congrArg Sum.inr (Prod.ext (L.inj (Subtype.ext z)) (Subtype.ext (Option.some.inj xy)))

theorem newFlags (v w : More K V h) :
    connect B v w → incidence (newPoint B v) (newLine B w) := by
  rintro p
  cases v <;> cases w
  · exact B.flags _ _ p.1
  · obtain ⟨a,t,rfl,i,rfl⟩ := p
    simp only [newPoint,newLine,right,B.po]
    exact cross_point L i a t
  · obtain ⟨a,t,rfl,i,rfl⟩ := p
    simp only [newPoint,newLine,right,B.ro]
    exact cross_line L i a t
  · exact False.elim p

include B in
theorem countMore (e : Elements K q) :
    Size (fun _ : More K V h => True) (n+h*(q-1)) := by
  apply sumSize B.size (prodSize (fins h) (nzCount e)) Sum.inl Sum.inr
  · exact fun _ _ h => Sum.inl.inj h
  · exact fun _ _ h => Sum.inr.inj h
  · simp
  · intro y; cases y <;> simp

end Square.Layers
