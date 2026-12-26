import General11Distance
namespace Square.General
open E552.Gap CharTwoField Quadratic Aff
open Square.Critical (plusOne translate inv_nz inv_again sizeSubtype)
variable {K : Type} [CharTwoField K] {q c m : Nat}

variable {M : Plan K q c m}

open Vertex

open E552 Square.Geom Square.Fault Classical
open Square.Critical (Ordered pullback)

theorem indexed (e : Elements K q) (cp : 0<c) (room : 2*c≤q) (bound : m+1≤q) :
    Ordered q ((q-2*c)*(q-1)+(q-1+m)) (q-2*c) (m*(q-2*c+2)) := by
  obtain ⟨M⟩ := plan e cp room bound
  obtain ⟨l,nd,len,mem⟩ := vertexCount M e
  have pos : 0 < l.length := by rw [len]; omega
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
    apply Size.unique _ (degree (f x))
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
    refine Eq.trans ?_ (exactCost nx all)
    unfold X
    rw [←pullback]
    refine S_eq fun x _ => S_eq fun y hy => ?_
    change diff (incidence (point (f x)) (label (f y))) (y ∈ G x) = diff _ (edge (f x) (f y))
    rw [gm,and_iff_right (List.mem_range.mp hy)]


theorem order (j : Nat) (cp : 0<c) (room : 2*c≤q) (low : 2*c-1≤j) :
    (q-2*c)*(q-1)+(q-1+(j-(2*c-1)))=q*(q-2*c)+j := by
  have eq : (q-2*c)*(q-1)+(q-2*c)=q*(q-2*c) := by
    rw [←Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1≤q by omega),Nat.mul_comm]
  omega

/-- For every j in [2c−1,q+2c−2], a simple (q−2c)-regular incidence subgraph
on q(q−2c)+j vertices, with the exact number of discarded ordered incidences. -/
theorem interval (e : Elements K q) (cp : 0<c) (room : 2*c≤q)
    {j : Nat} (low : 2*c-1≤j) (high : j≤q+2*c-2) :
    Ordered q (q*(q-2*c)+j) (q-2*c) ((j-(2*c-1))*(q-2*c+2)) := by
  rw [←order j cp room low]
  exact indexed e cp room (by omega)

theorem regular (e : Elements K q) (cp : 0<c) (room : 2*c≤q)
    {N : Nat} (low : q*(q-2*c)+(2*c-1)≤N) (high : N≤q*(q-2*c)+(q+2*c-2)) :
    Reg.RegularHost N (q-2*c) := by
  let j := N-q*(q-2*c)
  have eq : N=q*(q-2*c)+j := by unfold j; omega
  rw [eq]
  exact (interval e cp room (j:=j) (by omega) (by omega)).regular

/-- Improved square example, with all discarded incidences off the diagonal. -/
theorem square (e : Elements K q) (cp : 0<c) (room : c^2+1≤q) :
    Ordered q ((q-c)^2) (q-2*c) ((c-1)^2*(q-2*c+2)) := by
  have eq : 2*c-1+(c-1)^2=c^2 := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt cp)
    simp only [Nat.succ_sub_one,Nat.pow_two,Nat.succ_mul,Nat.mul_succ]
    omega
  have two : 2*c≤q := by omega
  rw [←Critical.order two,Nat.mul_comm (q-2*c) q,show (c-1)^2=c^2-(2*c-1) by omega]
  exact interval e cp two (by omega) (by omega)

end Square.General
#print axioms Square.General.interval
#print axioms Square.General.regular
#print axioms Square.General.square
