import Layers11Family
namespace Square.Layers
open E552.Gap CharTwoField Quadratic Aff
open Square.Critical (plusOne translate inv_nz inv_again sizeSubtype)
open Square.General Square.Star
variable {K : Type} [CharTwoField K] {q c m h n : Nat} {M : Plan K q c m}


structure Labels (M : Plan K q c m) (h : Nat) where
  val : Fin h → NZ K
  inj : Inj val
  fresh : ∀ i (a : Axis M), (val i).val ≠ a.val⁻¹

theorem labels (M : Plan K q c m) (e : Elements K q) (size : 2*c≤q)
    (max : h+1≤2*c) : Nonempty (Labels M h) := by
  classical
  let u := fun a : Axis M => (⟨a.val⁻¹,inv_nz (an a)⟩ : NZ K)
  have ui : Inj u := fun a b eq => Subtype.ext (inverseInj (an a) (an b)
    (congrArg (fun x : NZ K => x.val) eq))
  have full : Size (fun _ : NZ K => True) ((q-2*c)+(2*c-1)) := by
    rw [show q-2*c+(2*c-1)=q-1 by omega]
    exact nzCount e
  obtain ⟨L,nd,len,mem⟩ := full.outside ((axisCount M).range ui)
  have bd (i : Fin h) : i.val<L.length := by omega
  let f := fun i : Fin h => L[i.val]'(bd i)
  refine ⟨⟨f,?_,?_⟩⟩
  · intro i j eq
    have z := nd.idxOf_getElem i.val (bd i)
    change L.idxOf (f i)=_ at z
    rw [eq] at z
    exact Fin.ext (z.symm.trans (nd.idxOf_getElem j.val (bd j)))
  · intro i a eq
    exact (mem (f i)).mp (List.getElem_mem (bd i)) ⟨a,Subtype.ext eq.symm⟩

variable (L : Labels M h)

def code (i : Fin h) (a : Axis M) : K := a.val*(L.val i).val+1

theorem nonzero (i : Fin h) (a : Axis M) : code L i a ≠ 0 := by
  intro z
  have eq := plusOne (a.val*(L.val i).val)
  unfold code at z
  rw [z,zero_add] at eq
  exact L.fresh i a (cancel (an a) (eq.symm.trans (mul_inv _ (an a)).symm))

def cross (i : Fin h) (a : Axis M) (t : NZ K) : NZ K :=
  ⟨t.val⁻¹*code L i a,nzMul (inv_nz t.property) (nonzero L i a)⟩

theorem cross_eq (i : Fin h) (a : Axis M) (t : NZ K) :
    t.val*(cross L i a t).val=code L i a := by
  change t.val*(t.val⁻¹*code L i a)=_
  rw [←mul_assoc,mul_inv _ t.property,one_mul]

theorem cross_twice (i : Fin h) (a : Axis M) (t : NZ K) :
    cross L i a (cross L i a t)=t := by
  apply Subtype.ext
  apply cancel (cross L i a t).property
  rw [cross_eq,mul_comm,cross_eq]

theorem cross_inc (i : Fin h) (a : Axis M) (t : NZ K) :
    (cross L i a t).val*(pos a t).val=(L.val i).val+a.val⁻¹ := by
  apply cancel (an a)
  rw [mul_comm (cross L i a t).val,←mul_assoc,mul_pos,cross_eq,mul_add,mul_inv _ (an a)]
  rfl

theorem cross_point (i : Fin h) (a : Axis M) (t : NZ K) :
    incidence (point (Vertex.reg a t)) (Line.line (some (cross L i a t).val) (L.val i).val) := by
  simp only [point,incidence,intercept,cross_inc,add_assoc,add_self,add_zero]

theorem cross_line (i : Fin h) (a : Axis M) (t : NZ K) :
    incidence (Point.aff (cross L i a t).val (L.val i).val) (label (Vertex.reg a t)) := by
  simp only [label,incidence,intercept]
  rw [mul_comm,cross_inc,add_comm (L.val i).val,add_assoc,add_self,add_zero]

end Square.Layers
