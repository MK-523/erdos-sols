import Star11Degree
namespace Square.Star
open E552.Gap CharTwoField Quadratic Aff
open Square.Critical (plusOne translate inv_nz inv_again sizeSubtype)
open Square.General
variable {K : Type} [CharTwoField K] {q c m : Nat} {M : Plan K q c m}

open E552 Square.Geom Square.Fault Classical
open Square.Critical (Ordered)

/-- Extend the interval by adjoining all d zero-abscissa vertices. -/
theorem indexed (e : Elements K q) (cp : 0<c) (room : 2*c+4≤q) (bound : m+1≤q) :
    ∃ F, Ordered q (q*(q-2*c)+(q-1+m)) (q-2*c) F := by
  obtain ⟨M⟩ := plan e cp (c:=c) (by omega) bound
  obtain ⟨P⟩ := matching M (by omega)
  obtain ⟨l,nd,len,mem⟩ := nodeCount M e cp room
  have pos : 0 < l.length := by rw [len]; omega
  let f : Nat → Node M := fun i => l[i]?.getD l[0]
  have fe (i : Nat) (hi : i < l.length) : f i = l[i] := by
    simp [f,List.getElem?_eq_getElem hi]
  have fi {i j : Nat} (hi : i < l.length) (hj : j < l.length) (h : f i = f j) :
      i = j := by
    rw [fe i hi,fe j hj] at h
    have aux := nd.idxOf_getElem i hi
    rw [h, nd.idxOf_getElem j hj] at aux
    exact aux.symm
  let X := List.range l.length
  let G : Rows := fun x => X.filter fun y => decide (link P (f x) (f y))
  have gm (i j : Nat) : j ∈ G i ↔ j < l.length ∧ link P (f i) (f j) := by simp [G,X]
  have gn (i : Nat) : (G i).Nodup := List.filter_sublist.nodup List.nodup_range
  have sur (v : Node M) : ∃ i, i<l.length ∧ f i=v := by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ((mem v).mpr trivial)
    exact ⟨i,hi,fe i hi⟩
  rw [←len]
  refine ⟨distance X X (fun x y => incidence (spot (f x)) (tag (f y))) (fun x y => y ∈ G x),
    Point K,Line K,incidence,spot ∘ f,tag ∘ f,G,plane e,pointCount e,lineCount e,
    fun _ hi _ hj h => fi hi hj (spotInj h),fun _ hi _ hj h => fi hi hj (tagInj h),
    ⟨fun i _ => gn i,fun i _ j h => ((gm i j).mp h).1,
      fun i _ h => simple P _ ((gm i i).mp h).2,
      fun i hi j h => (gm j i).mpr ⟨hi,symmetric P _ _ ((gm i j).mp h).2⟩⟩,?_,?_,
    fun x _ y h => represent P _ _ ((gm x y).mp h).2,rfl⟩
  · intro i hi j hj ne a ha ga b hb gb
    apply fi ((gm i a).mp ha).1 ((gm i b).mp hb).1
    apply tagInj
    exact (plane e).rect (fun t => ne (fi hi hj (spotInj t)))
      (represent P _ _ ((gm i a).mp ha).2) (represent P _ _ ((gm i b).mp hb).2)
      (represent P _ _ ((gm j a).mp ga).2) (represent P _ _ ((gm j b).mp gb).2)
  · intro x _
    apply Size.unique _ (exactDegree P (f x))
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

theorem interval (e : Elements K q) (cp : 0<c) (room : 2*c+4≤q)
    {j : Nat} (low : 2*c-1≤j) (high : j≤2*q-2) :
    ∃ F, Ordered q (q*(q-2*c)+j) (q-2*c) F := by
  by_cases a : j≤q+2*c-2
  · exact ⟨_,General.interval e cp (by omega) low a⟩
  have eq : j=q-1+(j-(q-1)) := by omega
  rw [eq]
  exact indexed e cp room (by omega)

theorem regular (e : Elements K q) (cp : 0<c) (room : 2*c+4≤q)
    {N : Nat} (low : q*(q-2*c)+(2*c-1)≤N) (high : N≤q*(q-2*c)+(2*q-2)) :
    Reg.RegularHost N (q-2*c) := by
  let j := N-q*(q-2*c)
  have eq : N=q*(q-2*c)+j := by unfold j; omega
  rw [eq]
  obtain ⟨_,h⟩ := interval e cp room (j:=j) (by omega) (by omega)
  exact h.regular

/-- A regular witness for the original star size (q−c)². -/
theorem square (e : Elements K q) (cp : 0<c) (room : 2*c+4≤q)
    (bound : (c-1)^2+1≤q) :
    ∃ F, Ordered q ((q-c)^2+(q-2*c)) (q-2*c) F := by
  have eq : 2*c-1+(c-1)^2=c^2 := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt cp)
    simp only [Nat.succ_sub_one,Nat.pow_two,Nat.succ_mul,Nat.mul_succ]
    omega
  have two : 2*c≤q := by omega
  rw [←Critical.order two,Nat.mul_comm (q-2*c) q,Nat.add_assoc,
    show c^2+(q-2*c)=q-1+(c-1)^2 by omega]
  exact indexed e cp room bound

theorem regularSquare (e : Elements K q) (cp : 0<c) (room : 2*c+4≤q)
    (bound : (c-1)^2+1≤q) :
    Reg.RegularHost ((q-c)^2+(q-2*c)) (q-2*c) := by
  obtain ⟨_,h⟩ := square e cp room bound
  exact h.regular

theorem unbounded (L : Nat) (cp : 0<c) :
    ∃ k : Nat, L<k ∧ c<k ∧ ∃ F, Ordered (k+c) (k^2+(k-c)) (k-c) F := by
  let r := L+(c-1)^2+2*c+4
  let Q := 2^(2^r)
  have big : L+(c-1)^2+2*c+4<Q :=
    Nat.lt_trans (Nat.lt_two_pow_self (n:=r)) Nat.lt_two_pow_self
  obtain ⟨K,F,⟨e⟩⟩ := E552.Gap.tower r
  letI : CharTwoField K := F
  refine ⟨Q-c,by omega,by omega,?_⟩
  rw [Nat.sub_add_cancel (show c≤Q by omega),Nat.sub_sub,←Nat.two_mul]
  exact square e cp (show 2*c+4≤Q by omega) (show (c-1)^2+1≤Q by omega)

end Square.Star
#print axioms Square.Star.indexed
#print axioms Square.Star.interval
#print axioms Square.Star.regular
#print axioms Square.Star.square
#print axioms Square.Star.regularSquare
#print axioms Square.Star.unbounded
