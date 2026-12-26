import Critical11Distance
import RegConclusion
namespace Square.Critical
open E552.Gap CharTwoField Quadratic Aff
variable {K : Type} [CharTwoField K] {q c : Nat}

open Vertex
variable {M : Plan K q c}

open E552 Square.Geom Square.Fault Classical

/-- Indexed form using exactly the same ordered mismatch count as
Square.Geom.universal. Every mismatch is a discarded incidence. -/
def Ordered (q N d F : Nat) : Prop :=
  ∃ (α β : Type) (I : α → β → Prop) (P : Nat → α) (Q : Nat → β) (G : Rows),
    Plane q I ∧ Size (fun _ : α => True) (q*q+q+1) ∧
    Size (fun _ : β => True) (q*q+q+1) ∧
    (∀ i, i<N → ∀ j, j<N → P i=P j → i=j) ∧
    (∀ i, i<N → ∀ j, j<N → Q i=Q j → i=j) ∧
    Simple N G ∧ UniqueCommon N G ∧ (∀ x, x<N → (G x).length=d) ∧
    (∀ x, x<N → ∀ y ∈ G x, I (P x) (Q y)) ∧
    distance (List.range N) (List.range N)
      (fun x y => I (P x) (Q y)) (fun x y => y ∈ G x) = F

theorem Ordered.regular {d N F : Nat} (h : Ordered q N d F) : Reg.RegularHost N d := by
  obtain ⟨_,_,_,_,_,G,_,_,_,_,_,s,u,eq,_⟩ := h
  exact ⟨G,s,u,eq⟩

theorem indexed (e : Elements K q) (cp : 0<c) (room : c^2+1≤q) :
    Ordered q ((q-c)^2) (q-2*c) ((c^2+2*c)*(q-2*c)) := by
  obtain ⟨M⟩ := plan e cp room
  obtain ⟨l,nd,len,mem⟩ := vertexCount M e cp room
  have two := twoC M cp room
  have pos : 0 < l.length := by rw [len]; exact Nat.pow_pos (by omega)
  let f : Nat → Vertex M := fun i => l[i]?.getD l[0]
  have fe (i : Nat) (hi : i < l.length) : f i = l[i] := by
    simp [f,List.getElem?_eq_getElem hi]
  have fi {i j : Nat} (hi : i < l.length) (hj : j < l.length) (h : f i = f j) :
      i = j := by
    rw [fe i hi,fe j hj] at h
    have aux := nd.idxOf_getElem i hi
    rw [h, nd.idxOf_getElem j hj] at aux
    exact aux.symm
  let X := List.range l.length
  let G : Rows := fun x => X.filter fun y => decide (edge (f x) (f y))
  have gm (i j : Nat) : j ∈ G i ↔ j < l.length ∧ edge (f i) (f j) := by simp [G,X]
  have gn (i : Nat) : (G i).Nodup := List.filter_sublist.nodup List.nodup_range
  have sur (v : Vertex M) : ∃ i, i<l.length ∧ f i=v := by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ((mem v).mpr trivial)
    exact ⟨i,hi,fe i hi⟩
  rw [←len]
  refine ⟨Point K,Line K,incidence,point ∘ f,label ∘ f,G,plane e,pointCount e,lineCount e,
    fun _ hi _ hj h => fi hi hj (pointInj h),fun _ hi _ hj h => fi hi hj (labelInj h),
    ⟨fun i _ => gn i,fun i _ j h => ((gm i j).mp h).1,
      fun i _ h => irrel _ ((gm i i).mp h).2,
      fun i hi j h => (gm j i).mpr ⟨hi,sym _ _ ((gm i j).mp h).2⟩⟩,?_,?_,
    fun x _ y h => flags _ _ ((gm x y).mp h).2,?_⟩
  · intro i hi j hj ne a ha ga b hb gb
    apply fi ((gm i a).mp ha).1 ((gm i b).mp hb).1
    apply labelInj
    exact (plane e).rect (fun t => ne (fi hi hj (pointInj t)))
      (flags _ _ ((gm i a).mp ha).2) (flags _ _ ((gm i b).mp hb).2)
      (flags _ _ ((gm j a).mp ga).2) (flags _ _ ((gm j b).mp gb).2)
  · intro x _
    apply Size.unique _ (degree e cp room (f x))
    refine ⟨(G x).map f,List.pairwise_map.mpr ((gn x).imp_of_mem ?_),List.length_map f,?_⟩
    · intro i j hi hj ne h
      exact ne (fi ((gm _ _).mp hi).1 ((gm _ _).mp hj).1 h)
    · intro v
      rw [List.mem_map]
      constructor
      · rintro ⟨i,hi,rfl⟩
        exact ((gm _ _).mp hi).2
      · intro h
        obtain ⟨i,hi,rfl⟩ := sur v
        exact ⟨i,(gm _ _).mpr ⟨hi,h⟩,rfl⟩
  · have nx : (X.map f).Nodup := map_no (fun _ hi _ hj => fi hi hj)
    have all (v : Vertex M) : v ∈ X.map f := by
      obtain ⟨i,hi,rfl⟩ := sur v
      exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
    refine Eq.trans ?_ (exactCost e cp room nx all)
    unfold X
    rw [←pullback]
    refine S_eq fun x _ => S_eq fun y hy => ?_
    change diff (induced (f x) (f y)) (y ∈ G x) = diff _ (edge (f x) (f y))
    rw [gm,and_iff_right (List.mem_range.mp hy)]

theorem indexed_unbounded (L : Nat) (cp : 0<c) :
    ∃ k : Nat, L<k ∧ c<k ∧ Ordered (k+c) (k^2) (k-c) ((c^2+2*c)*(k-c)) := by
  let r := L+c^2+2*c+1
  let Q := 2^(2^r)
  have big : L+c^2+2*c+1<Q :=
    Nat.lt_trans (Nat.lt_two_pow_self (n:=r)) Nat.lt_two_pow_self
  obtain ⟨K,F,⟨e⟩⟩ := E552.Gap.tower r
  letI : CharTwoField K := F
  refine ⟨Q-c,by omega,by omega,?_⟩
  rw [Nat.sub_add_cancel (show c≤Q by omega),Nat.sub_sub,←Nat.two_mul]
  exact indexed e cp (show c^2+1≤Q by omega)

end Square.Critical
#print axioms Square.Critical.indexed
#print axioms Square.Critical.indexed_unbounded
#print axioms Square.Critical.Ordered.regular
