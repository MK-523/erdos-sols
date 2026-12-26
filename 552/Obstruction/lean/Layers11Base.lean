import Layers11Labels
namespace Square.Layers
open E552.Gap CharTwoField Quadratic Aff
open Square.Critical (plusOne translate inv_nz inv_again sizeSubtype)
open Square.General Square.Star
variable {K : Type} [CharTwoField K] {q c m h n : Nat} {M : Plan K q c m}

variable {V : Type} {L : Labels M h} {F : Family M h}
open General.Vertex Star.Node


/-- Data used to add complete affine layers to either starting graph. -/
structure BaseGraph (L : Labels M h) (F : Family M h) (V : Type) (n : Nat) where
  size : Size (fun _ : V => True) n
  adj : V → V → Prop
  irr : ∀ v, ¬adj v v
  sym : ∀ v w, adj v w → adj w v
  deg : ∀ v, Size (adj v) (q-2*c)
  p : V → Point K
  r : V → Line K
  ip : Inj p
  ir : Inj r
  flags : ∀ v w, adj v w → incidence (p v) (r w)
  np : ∀ v i (x : NZ K), p v≠.aff x.val (L.val i).val
  nr : ∀ v i (x : NZ K), r v≠.line (some x.val) (L.val i).val
  old : Axis M → NZ K → V
  po : ∀ a t, p (old a t)=point (reg a t)
  ro : ∀ a t, r (old a t)=label (reg a t)
  available : ∀ i a t, adj (old a t)
    (old ((F.play i).mate a) (along (F.play i) a t))

private theorem oldPoint (L : Labels M h) (v : Vertex M) (i : Fin h) (x : NZ K) :
    point v≠.aff x.val (L.val i).val := by
  cases v with
  | reg a t => exact fun eq => L.fresh i a (Point.aff.inj eq).2.symm
  | ext _ => exact fun eq => (L.val i).property (Point.aff.inj eq).2.symm
  | dir _ => exact fun eq => by cases eq

private theorem oldLine (L : Labels M h) (v : Vertex M) (i : Fin h) (x : NZ K) :
    label v≠.line (some x.val) (L.val i).val := by
  cases v with
  | reg a t => exact fun eq => L.fresh i a (Line.line.inj eq).2.symm
  | ext _ => exact fun eq => (L.val i).property (Line.line.inj eq).2.symm
  | dir _ => exact fun eq => by cases eq

def basic (e : Elements K q) (L : Labels M h) (F : Family M h) :
    BaseGraph L F (Vertex M) ((q-2*c)*(q-1)+(q-1+m)) :=
  ⟨vertexCount M e,edge,irrel,General.sym,degree,point,label,pointInj,labelInj,
    flags,oldPoint L,oldLine L,reg,fun _ _ => rfl,fun _ _ => rfl,
    fun i a t => along_edge (F.play i) a t⟩

def initial (F : Family M (h+1)) : Family M h where
  play i := F.play i.castSucc
  sep a := fun _ _ eq => Fin.ext (congrArg (fun i : Fin (h+1) => i.val) (F.sep a eq))

def enlarged (e : Elements K q) (L : Labels M h) (F : Family M (h+1))
    (cp : 0<c) (room : 2*c+4≤q) :
    BaseGraph L (initial F) (Node M) (q*(q-2*c)+(q-1+m)) := by
  let P := F.play (Fin.last h)
  refine ⟨nodeCount M e cp room,link P,simple P,symmetric P,exactDegree P,spot,tag,
    spotInj,tagInj,represent P,?_,?_,fun a t => old (reg a t),
    fun _ _ => rfl,fun _ _ => rfl,?_⟩
  · rintro (v|a) i x
    · exact oldPoint L v _ _
    · exact fun eq => L.fresh i a (Point.aff.inj eq).2.symm
  · rintro (v|a) i x
    · exact oldLine L v _ _
    · exact fun eq => L.fresh i a (Line.line.inj eq).2.symm
  · intro i a t
    refine ⟨along_edge _ _ _,?_⟩
    rintro ⟨_,eq⟩
    have same : Fin.last h=i.castSucc := F.sep a (reg.inj eq).1
    have size := congrArg Fin.val same
    simp only [Fin.val_last,Fin.val_castSucc] at size
    omega

theorem oldInj (B : BaseGraph L F V n) {a b : Axis M} {t u : NZ K}
    (eq : B.old a t=B.old b u) : a=b ∧ t=u := by
  have e := congrArg B.p eq
  rw [B.po,B.po] at e
  exact reg.inj (pointInj e)

end Square.Layers
