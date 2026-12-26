import General11Setup
namespace Square.General
open E552.Gap CharTwoField Quadratic Aff
open Square.Critical (plusOne translate inv_nz inv_again sizeSubtype)
variable {K : Type} [CharTwoField K] {q c m : Nat}

variable {M : Plan K q c m}


/-- Affine points (t/a,1/a), all nonvertical ideal points except
slope zero, and selected extra affine points (1/s,0). -/
inductive Vertex (M : Plan K q c m) where
  | reg (a : Axis M) (t : NZ K)
  | dir (x : NZ K)
  | ext (s : Strip M)

open Vertex Point Line

def pos (a : Axis M) (t : NZ K) : NZ K :=
  ⟨a.val⁻¹*t.val,nzMul (inv_nz (an a)) t.property⟩

def point : Vertex M → Point K
  | reg a t => aff (pos a t).val a.val⁻¹
  | dir x => ideal (some x.val)
  | ext s => aff s.val⁻¹ 0

def label : Vertex M → Line K
  | reg a t => line (some (pos a t).val) a.val⁻¹
  | dir x => line none x.val
  | ext s => line (some s.val⁻¹) 0

theorem inverseInj {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (h : x⁻¹=y⁻¹) : x=y := by
  rw [← inv_again hx,h,inv_again hy]

theorem posInj (a : Axis M) {t u : NZ K} (h : (pos a t).val = (pos a u).val) : t=u :=
  Subtype.ext (cancel (inv_nz (an a)) h)

theorem pointInj : Inj (point (M:=M)) := by
  intro v w h
  cases v <;> cases w <;> simp only [point] at h
  · obtain ⟨e,f⟩ := aff.inj h
    obtain rfl := Subtype.ext (inverseInj (an _) (an _) f)
    rw [posInj _ e]
  · cases h
  · exact False.elim (inv_nz (an _) (aff.inj h).2)
  · cases h
  · rw [Subtype.ext (Option.some.inj (ideal.inj h))]
  · cases h
  · exact False.elim (inv_nz (an _) (aff.inj h).2.symm)
  · cases h
  · rw [Subtype.ext (inverseInj (un _) (un _) (aff.inj h).1)]

theorem labelInj : Inj (label (M:=M)) := by
  intro v w h
  cases v <;> cases w <;> simp only [label] at h
  · obtain ⟨e,f⟩ := line.inj h
    obtain rfl := Subtype.ext (inverseInj (an _) (an _) f)
    rw [posInj _ (Option.some.inj e)]
  · cases h
  · exact False.elim (inv_nz (an _) (line.inj h).2)
  · cases h
  · rw [Subtype.ext (line.inj h).2]
  · cases h
  · exact False.elim (inv_nz (an _) (line.inj h).2.symm)
  · cases h
  · rw [Subtype.ext (inverseInj (un _) (un _) (Option.some.inj (line.inj h).1))]

def raw : Vertex M → Vertex M → Prop
  | reg a t, reg b u => a.val+b.val=t.val*u.val
  | reg a t, dir x | dir x, reg a t => pos a t=x
  | ext s, reg _ t | reg _ t, ext s => t.val=s.val
  | ext s, dir x | dir x, ext s => s.val⁻¹=x.val
  | _, _ => False

/-- Replace the regular matching (a,t) to (a+1,1/t) on the selected
layers with edges from the layer to its own extra point. -/
def edge : Vertex M → Vertex M → Prop
  | reg a t, reg b u => a.val+b.val=t.val*u.val ∧ (t.val*u.val=1 → t.val ∉ M.U)
  | reg a t, dir x | dir x, reg a t => pos a t=x
  | ext s, reg _ t | reg _ t, ext s => t.val=s.val
  | _, _ => False

theorem sym (v w : Vertex M) : edge v w → edge w v := by
  cases v <;> cases w <;> try exact id
  rename_i a t b u
  rintro ⟨h,r⟩
  refine ⟨by rw [add_comm,h,mul_comm],fun he hu => r ((mul_comm _ _).trans he) ?_⟩
  have et := cancel u.property (he.trans (mul_inv u.val u.property).symm)
  exact et.symm ▸ M.invert _ hu

theorem irrel (v : Vertex M) : ¬edge v v := by
  cases v with
  | dir _ | ext _ => exact id
  | reg a t =>
    rintro ⟨h,_⟩
    rw [add_self] at h
    exact nzMul t.property t.property h.symm

theorem mul_pos (a : Axis M) (t : NZ K) : a.val*(pos a t).val=t.val := by
  change a.val*(a.val⁻¹*t.val)=_
  rw [←mul_assoc,mul_inv _ (an a),one_mul]

private theorem mulSwap (x y w z : K) : (x*y)*(w*z)=(x*w)*(y*z) := by
  rw [mul_assoc,mul_assoc,←mul_assoc y,mul_comm y w,mul_assoc]

private theorem law {x y z : K} : x+y=z ↔ y+z=x := by
  constructor
  · intro h; rw [←h,add_comm x,undo]
  · intro h; rw [←h,add_comm _ y,undo]

private theorem mulIff (a : Axis M) (x y : K) : x=y ↔ a.val*x=a.val*y :=
  ⟨congrArg _,cancel (an a)⟩

private theorem mix (a : Axis M) (t : NZ K) (s : Strip M) :
    s.val⁻¹*(pos a t).val=a.val⁻¹ ↔ t.val=s.val := by
  rw [mulIff a,mul_comm s.val⁻¹,mul_inv _ (an a),←mul_assoc,mul_pos,mul_comm]
  exact ⟨fun h => cancel (inv_nz (un s)) (h.trans
    ((mul_comm _ _).trans (mul_inv _ (un s))).symm),
    fun h => by rw [h,mul_comm,mul_inv _ (un s)]⟩

theorem coordinates (v w : Vertex M) : incidence (point v) (label w) ↔ raw v w := by
  cases v <;> cases w <;> simp only [point,label,incidence,intercept,raw]
  · rename_i a t b u
    rw [law,mulIff a,mul_add,mul_inv _ (an a),mul_comm (pos b u).val,
      ←mul_assoc,mul_pos,mulIff b,mul_add,mul_one,mul_comm a.val b.val⁻¹,
      ←mul_assoc,mul_inv _ (an b),one_mul,mul_comm t.val,←mul_assoc,mul_pos,
      mul_comm u.val,add_comm]
  · exact ⟨Subtype.ext,fun h => congrArg Subtype.val h⟩
  · rw [law,add_zero,eq_comm]
    exact mix _ _ _
  · exact ⟨fun h => Subtype.ext (Option.some.inj h).symm,
      fun h => congrArg some (congrArg Subtype.val h.symm)⟩
  · simp
  · simp [eq_comm]
  · rw [add_zero,mul_comm]
    exact mix _ _ _
  · rw [add_zero]
    exact iff_of_false (nzMul (inv_nz (un _)) (inv_nz (un _))) id

theorem flags (v w : Vertex M) : edge v w → incidence (point v) (label w) := by
  rw [coordinates]
  cases v <;> cases w <;> simp [edge,raw]
  exact fun h _ => h

end Square.General
