import Star11Graph
namespace Square.Star
open E552.Gap CharTwoField Quadratic Aff
open Square.Critical (plusOne translate inv_nz inv_again sizeSubtype)
open Square.General
variable {K : Type} [CharTwoField K] {q c m : Nat} {M : Plan K q c m}

variable (P : Match M)
open General.Vertex Node


theorem degreeZero (a : Axis M) : Size (link P (zero a)) (q-2*c) := by
  apply parametrized (axisCount M) (fun b => old (reg a (pickPos P a b)))
  · exact fun _ _ h => pickInj P a (reg.inj (old.inj h)).2
  intro v
  constructor
  · cases v with
    | zero _ => exact False.elim
    | old v =>
      cases v with
      | reg b t =>
        rintro ⟨rfl,i,rfl⟩
        exact ⟨i,rfl⟩
      | _ => exact False.elim
  · rintro ⟨b,rfl⟩; exact ⟨rfl,b,rfl⟩

private theorem lift (v : Vertex M) (f : Vertex M → Node M) (i : Inj f)
    (spec : ∀ z, link P (old v) z ↔ ∃ y, edge v y ∧ f y=z) :
    Size (link P (old v)) (q-2*c) := by
  obtain ⟨L,nd,len,mem⟩ := (degree v).image f (fun _ _ _ _ eq => i eq)
  exact ⟨L,nd,len,fun y => (mem y).trans (spec y).symm⟩

private theorem plain (v : Vertex M) (nc : ∀ w, ¬cut P v w) (nt : ∀ a, ¬touch P v a) :
    Size (link P (old v)) (q-2*c) := by
  apply lift P v old (fun _ _ h => old.inj h)
  intro z
  cases z <;> simp [link,nc,nt]

open Classical in
private theorem changeOne (a : Axis M) (u : NZ K) (h : selected P a u) :
    Size (link P (old (reg a u))) (q-2*c) := by
  let w := reg (P.mate a) (along P a u)
  let f := fun y => if y=w then zero a else old y
  apply lift P (reg a u) f
  · intro y z e
    unfold f at e
    split at e <;> split at e
    · exact Eq.trans ‹y=w› ‹z=w›.symm
    · cases e
    · cases e
    · exact old.inj e
  intro v
  constructor
  · cases v with
    | old z =>
      rintro ⟨g,no⟩
      have ne : z ≠ w := fun e => no ⟨h,e.symm⟩
      exact ⟨z,g,if_neg ne⟩
    | zero b =>
      rintro ⟨rfl,_⟩
      exact ⟨w,along_edge P a u,if_pos rfl⟩
  · rintro ⟨y,hy,rfl⟩
    unfold f
    split
    · exact ⟨rfl,h⟩
    · exact ⟨hy,fun e => ‹y≠w› e.2.symm⟩

theorem exactDegree (v : Node M) : Size (link P v) (q-2*c) := by
  cases v with
  | zero a => exact degreeZero P a
  | old x =>
    cases x with
    | dir x => exact plain P (dir x) (fun _ => id) (fun _ => id)
    | ext s => exact plain P (ext s) (fun _ => id) (fun _ => id)
    | reg a u =>
      by_cases h : selected P a u
      · exact changeOne P a u h
      · exact plain P (reg a u) (fun _ e => h e.1) (fun _ e => h e.2)

theorem nodeCount (M : Plan K q c m) (e : Elements K q) (cp : 0<c)
    (room : 2*c+4≤q) :
    Size (fun _ : Node M => True) (q*(q-2*c)+(q-1+m)) := by
  have eq : q*(q-2*c)+(q-1+m)=(q-2*c)*(q-1)+(q-1+m)+(q-2*c) := by
    have e : (q-2*c)*(q-1)+(q-2*c)=q*(q-2*c) := by
      rw [←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1≤q by omega),Nat.mul_comm]
    omega
  rw [eq]
  apply sumSize (vertexCount M e) (axisCount M) old zero
  · exact fun _ _ h => old.inj h
  · exact fun _ _ h => zero.inj h
  · simp
  · intro y; cases y <;> simp

end Square.Star
