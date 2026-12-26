import Layers11Degree
namespace Square.Layers
open E552.Gap CharTwoField Quadratic Aff
open Square.Critical (plusOne translate inv_nz inv_again sizeSubtype)
open Square.General Square.Star
variable {K : Type} [CharTwoField K] {q c m h n : Nat} {M : Plan K q c m}

variable {V : Type} {L : Labels M h} {F : Family M h}
open General.Vertex Star.Node

variable (B : BaseGraph L F V n)

open E552 Square.Geom Square.Fault Classical
open Square.Critical (Ordered)

private theorem listInj {A : Type} {l : List A} (nd : l.Nodup) {i j : Nat}
    (hi : i<l.length) (hj : j<l.length) (eq : l[i]=l[j]) : i=j := by
  have aux := nd.idxOf_getElem i hi
  rw [eq,nd.idxOf_getElem j hj] at aux
  exact aux.symm

include B in
theorem more (e : Elements K q) (pos : 0<n) (bound : h≤q-2*c) :
    ∃ D, Ordered q (n+h*(q-1)) (q-2*c) D := by
  obtain ⟨l,nd,len,mem⟩ := countMore B e
  have positive : 0 < l.length := by rw [len]; exact Nat.add_pos_left pos _
  let f : Nat → More K V h := fun i => l[i]?.getD l[0]
  have fe (i : Nat) (hi : i < l.length) : f i = l[i] := by
    simp [f,List.getElem?_eq_getElem hi]
  have fi {i j : Nat} (hi : i < l.length) (hj : j < l.length) (h : f i = f j) :
      i = j := by
    rw [fe i hi,fe j hj] at h
    exact listInj nd hi hj h
  let X := List.range l.length
  let G : Rows := fun x => X.filter fun y => decide (connect B (f x) (f y))
  have gm (i j : Nat) : j ∈ G i ↔ j < l.length ∧ connect B (f i) (f j) := by simp [G,X]
  have gn (i : Nat) : (G i).Nodup := List.filter_sublist.nodup List.nodup_range
  have sur (v : More K V h) : ∃ i, i<l.length ∧ f i=v := by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ((mem v).mpr trivial)
    exact ⟨i,hi,fe i hi⟩
  rw [←len]
  refine ⟨distance X X (fun x y => incidence (newPoint B (f x)) (newLine B (f y))) (fun x y => y ∈ G x),
    Point K,Line K,incidence,newPoint B ∘ f,newLine B ∘ f,G,plane e,pointCount e,lineCount e,
    fun _ hi _ hj h => fi hi hj (newPointInj B h),fun _ hi _ hj h => fi hi hj (newLineInj B h),
    ⟨fun i _ => gn i,fun i _ j h => ((gm i j).mp h).1,
      fun i _ h => simpleMore B _ ((gm i i).mp h).2,
      fun i hi j h => (gm j i).mpr ⟨hi,symmetricMore B _ _ ((gm i j).mp h).2⟩⟩,?_,?_,
    fun x _ y h => newFlags B _ _ ((gm x y).mp h).2,rfl⟩
  · intro i hi j hj ne a ha ga b hb gb
    apply fi ((gm i a).mp ha).1 ((gm i b).mp hb).1
    apply newLineInj B
    exact (plane e).rect (fun t => ne (fi hi hj (newPointInj B t)))
      (newFlags B _ _ ((gm i a).mp ha).2) (newFlags B _ _ ((gm i b).mp hb).2)
      (newFlags B _ _ ((gm j a).mp ga).2) (newFlags B _ _ ((gm j b).mp gb).2)
  · intro x _
    apply Size.unique _ (degreeMore B bound (f x))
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


theorem lowLayers (e : Elements K q) (cp : 0<c) (room : 2*c+4≤q)
    (many : h+1≤2*c) (depth : h+2≤q-2*c) (top : m+1≤q) :
    ∃ D, Ordered q ((q-1)*(q-2*c+1)+h*(q-1)+m) (q-2*c) D := by
  obtain ⟨M⟩ := plan e cp (by omega) top
  obtain ⟨L⟩ := labels M e (by omega) many
  obtain ⟨F⟩ := family M e (by omega) depth
  have ex := more (basic e L F) e (by omega) (by omega)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (q-1) (q-2*c)]
  rwa [show (q-2*c)*(q-1)+(q-1)+h*(q-1)+m =
    (q-2*c)*(q-1)+(q-1+m)+h*(q-1) by omega]

theorem highLayers (e : Elements K q) (cp : 0<c) (room : 2*c+4≤q)
    (many : h+1≤2*c) (depth : h+3≤q-2*c) (top : m+1≤q) :
    ∃ D, Ordered q ((q-1)*(q-2*c+1)+h*(q-1)+m+(q-2*c)) (q-2*c) D := by
  obtain ⟨M⟩ := plan e cp (by omega) top
  obtain ⟨L⟩ := labels M e (by omega) many
  obtain ⟨F⟩ := family M e (h:=h+1) (by omega) (by omega)
  have ex := more (enlarged e L F cp room) e (by omega) (by omega)
  have eq : (q-1)*(q-2*c)+(q-2*c)=q*(q-2*c) := by
    rw [←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1≤q by omega)]
  rw [Nat.mul_add,Nat.mul_one]
  rwa [show (q-1)*(q-2*c)+(q-1)+h*(q-1)+m+(q-2*c)=q*(q-2*c)+(q-1+m)+h*(q-1) by omega]

end Square.Layers
#print axioms Square.Layers.lowLayers
#print axioms Square.Layers.highLayers
