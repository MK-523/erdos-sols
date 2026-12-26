import Critical11Degree
namespace Square.Critical
open E552.Gap CharTwoField Quadratic Aff
variable {K : Type} [CharTwoField K] {q c : Nat}

open Vertex
variable {M : Plan K q c}


theorem order (two : 2*c≤q) : (q-2*c)*q+c^2=(q-c)^2 := by
  let d := q-2*c
  have h : q=d+2*c := (Nat.sub_add_cancel two).symm
  change d*q+c^2=_
  rw [show q-c=d+c by omega,h,Nat.pow_two,Nat.pow_two,Nat.mul_add d,Nat.mul_add,
    Nat.add_mul,Nat.add_mul,Nat.mul_comm c d,Nat.mul_left_comm d]
  omega

theorem vertexCount (M : Plan K q c) (e : Elements K q) (cp : 0<c) (room : c^2+1≤q) :
    Size (fun _ : Vertex M => True) ((q-c)^2) := by
  obtain ⟨A,na,la,ma⟩ := axisCount M
  obtain ⟨Z,nz,lz,mz⟩ := (stripCount M).range
    (show Inj (addPt (M:=M)) from fun _ _ h => addPt.inj h)
  let row := fun a : Axis M => e.elems.map (reg a)
  have mem (a : Axis M) (v : Vertex M) : v ∈ row a ↔ ∃ t, reg a t=v := by
    simp [row,e.all]
  have nd : (A.flatMap row).Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · exact fun a _ => List.pairwise_map.mpr (e.nd.imp fun ne h => ne (reg.inj h).2)
    · apply na.imp
      intro a b ne v hv w hw eq
      obtain ⟨t,rfl⟩ := (mem _ _).mp hv
      obtain ⟨u,rfl⟩ := (mem _ _).mp hw
      exact ne (reg.inj eq).1
  have len : (A.flatMap row).length=(q-2*c)*q := by
    rw [List.length_flatMap]
    have eq : (fun a => (row a).length)=Function.const (Axis M) q := by
      funext a; simp [row,e.count]
    rw [eq,List.map_const,List.sum_replicate_nat,la]
  refine ⟨A.flatMap row ++ Z,List.nodup_append.mpr ⟨nd,nz,?_⟩,
    by rw [List.length_append,len,lz,order (twoC M cp room)],?_⟩
  · intro v hv w hw eq
    obtain ⟨a,_,h⟩ := List.mem_flatMap.mp hv
    obtain ⟨t,rfl⟩ := (mem _ _).mp h
    obtain ⟨z,rfl⟩ := (mz _).mp hw
    cases eq
  · intro v
    apply iff_true_intro
    apply List.mem_append.mpr
    cases v with
    | reg a t => exact .inl (List.mem_flatMap.mpr ⟨a,(ma _).mpr trivial,(mem _ _).mpr ⟨t,rfl⟩⟩)
    | addPt z => exact .inr ((mz _).mpr ⟨z,rfl⟩)

/-- Exact regularity, with every graph edge represented by incidence.
The ambient order q can differ from the graph degree d. -/
def Realizes (q N d : Nat) : Prop :=
  0 < N ∧ ∃ (α β V : Type) (I : α → β → Prop) (P : V → α) (L : V → β)
    (G : V → V → Prop),
    Plane q I ∧ Size (fun _ : α => True) (q*q+q+1) ∧
    Size (fun _ : β => True) (q*q+q+1) ∧ Size (fun _ : V => True) N ∧
    Inj P ∧ Inj L ∧
    (∀ x, ¬G x x) ∧ (∀ x y, G x y → G y x) ∧ (∀ x, Size (G x) d) ∧
    ∀ x y, G x y → I (P x) (L y)

theorem construct (e : Elements K q) (cp : 0<c) (room : c^2+1≤q) :
    Realizes q ((q-c)^2) (q-2*c) := by
  obtain ⟨M⟩ := plan e cp room
  have two := twoC M cp room
  exact ⟨Nat.pow_pos (by omega),Point K,Line K,Vertex M,incidence,point,label,edge,
    plane e,pointCount e,lineCount e,vertexCount M e cp room,pointInj,labelInj,
    irrel,sym,degree e cp room,flags⟩

theorem tower (r : Nat) (cp : 0<c) (room : c^2+1≤2^(2^r)) :
    Realizes (2^(2^r)) ((2^(2^r)-c)^2) (2^(2^r)-2*c) := by
  obtain ⟨K,F,⟨e⟩⟩ := E552.Gap.tower r
  letI : CharTwoField K := F
  exact construct e cp room

theorem unbounded (L : Nat) (cp : 0<c) :
    ∃ k : Nat, L<k ∧ c<k ∧ Realizes (k+c) (k^2) (k-c) := by
  let r := L+c^2+2*c+1
  let Q := 2^(2^r)
  have big : L+c^2+2*c+1<Q :=
    Nat.lt_trans (Nat.lt_two_pow_self (n:=r)) Nat.lt_two_pow_self
  refine ⟨Q-c,by omega,by omega,?_⟩
  rw [Nat.sub_add_cancel (show c≤Q by omega),Nat.sub_sub,←Nat.two_mul]
  exact tower r cp (show c^2+1≤Q by omega)

end Square.Critical
#print axioms Square.Critical.construct
#print axioms Square.Critical.unbounded
