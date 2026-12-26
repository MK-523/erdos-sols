import ThinPaths

namespace E552.Thin
open E552.Defect

variable {N g x y v a b : Nat} {G : Rows} {L : List Nat} {X Y U : Nat → Nat}

private def row (N : Nat) (G : Rows) (v : Nat) := if v<N then G v else []

private theorem row_size (reg : ∀ v, v<N → (G v).length = g) (v : Nat) :
    (row N G v).length ≤ g := by
  unfold row
  split
  · exact Nat.le_of_eq (reg _ ‹_›)
  · exact Nat.zero_le g

private theorem row_mem (s : Simple N G) (hx : x<N) (hv : v ∈ G x) :
    x ∈ row N G v := by
  rw [row, if_pos (s.bound x hx v hv)]
  exact s.symm x hx v hv

private theorem count_mem {D : List Nat} (nd : D.Nodup) (A : List Nat) :
    S D (fun v => if v ∈ A then 1 else 0) ≤ A.length := by
  rw [S_mem]
  exact (List.filter_sublist.nodup nd).length_le_of_subset
    (fun _ hv => of_decide_eq_true (List.mem_filter.mp hv).2)

/-- The i-coordinate is represented by either endpoint of its pair,
so that the count of candidates is bounded by the area of a rectangle. -/
private theorem capacity {C : Nat → Nat → Prop} [∀ i z, Decidable (C i z)]
    (nd : (L.map U).Nodup) (A B : List Nat)
    (box : ∀ i ∈ L, ∀ z ∈ paths N G (X i) (Y i), C i z → U i ∈ A ∧ z ∈ B) :
    path_sum N G L X Y (fun i z => if C i z then 1 else 0) ≤ A.length*B.length := by
  have upper : S L (fun i => if U i ∈ A then 1 else 0) ≤ A.length := by
    simpa only [S,List.map_map,Function.comp_def] using count_mem nd A
  rw [Nat.mul_comm]
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left B.length upper)
  rw [← S_mul]
  refine S_le fun i hi => ?_
  by_cases w : U i ∈ A
  · rw [if_pos w, Nat.mul_one]
    refine Nat.le_trans ?_ (count_mem (paths_nodup N G (X i) (Y i)) B)
    refine S_le fun z hz => ?_
    dsimp only
    by_cases e : C i z
    · rw [if_pos e, if_pos (box i hi z hz e).2]; omega
    · rw [if_neg e]; exact Nat.zero_le _
  · rw [if_neg w, Nat.mul_zero]
    conv => rhs; rw [← Nat.mul_zero (paths N G (X i) (Y i)).length, ← S_const]
    exact S_le fun z hz => Nat.le_of_eq (if_neg fun h => w (box i hi z hz h).1)

private theorem orientation {a b limit : Nat} {A B : Nat → Nat → Nat}
    (one : ∀ v w : Nat, path_sum N G L X Y
      (fun i z => if v=A i z ∧ w=B i z then 1 else 0) ≤ limit) :
    path_sum N G L X Y (fun i z => if sameLink a b (A i z) (B i z) then 1 else 0)
      ≤ 2*limit := by
  rw [Nat.two_mul]
  refine Nat.le_trans ?_ (Nat.add_le_add (one a b) (one b a))
  unfold path_sum
  rw [← S_add]
  refine S_le fun i _ => ?_
  rw [← S_add]
  refine S_le fun z _ => ?_
  dsimp only
  split
  next h =>
    rcases h with ⟨e,f⟩ | ⟨e,f⟩
    · rw [if_pos ⟨e,f⟩]; omega
    · rw [if_pos (show b = A i z ∧ a = B i z from ⟨f,e⟩)]; omega
  next => exact Nat.zero_le _

theorem paths_u (s : Simple N G) (reg : ∀ v, v<N → (G v).length = g)
    (pairs : PairList N L X Y) (v : Nat) :
    path_sum N G L X Y
      (fun i z => if mid G (X i) z = v then 1 else 0) ≤ g*g := by
  refine Nat.le_trans (capacity pairs.nx (row N G v) (row N G v) ?_) ?_
  · intro i hi z hz h
    obtain ⟨zb,_,_,_,_,_,ux,uz,_,_⟩ := paths_spec hz
    subst v
    exact ⟨row_mem s (pairs.bx i hi) ux,row_mem s zb uz⟩
  · exact Nat.mul_le_mul (row_size reg _) (row_size reg _)

theorem paths_p (s : Simple N G) (reg : ∀ v, v<N → (G v).length = g)
    (pairs : PairList N L X Y) (v : Nat) :
    path_sum N G L X Y
      (fun i z => if mid G (Y i) z = v then 1 else 0) ≤ g*g := by
  refine Nat.le_trans (capacity pairs.ny (row N G v) (row N G v) ?_) ?_
  · intro i hi z hz h
    obtain ⟨zb,_,_,_,_,_,_,_,ux,uz⟩ := paths_spec hz
    subst v
    exact ⟨row_mem s (pairs.by' i hi) ux,row_mem s zb uz⟩
  · exact Nat.mul_le_mul (row_size reg _) (row_size reg _)

theorem paths_xu (s : Simple N G) (reg : ∀ v, v<N → (G v).length = g)
    (pairs : PairList N L X Y) (a b : Nat) :
    path_sum N G L X Y
      (fun i z => if sameLink a b (X i) (mid G (X i) z) then 1 else 0) ≤ 2*g := by
  apply orientation (A:=fun i _ => X i) (B:=fun i z => mid G (X i) z)
  intro w v
  refine Nat.le_trans (capacity pairs.nx [w] (row N G v) ?_) ?_
  · intro i hi z hz h
    obtain ⟨zb,_,_,_,_,_,ux,uz,_,_⟩ := paths_spec hz
    change w=X i ∧ v=mid G (X i) z at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨List.mem_singleton.mpr rfl,row_mem s zb uz⟩
  · simpa using row_size reg v

theorem paths_yp (s : Simple N G) (reg : ∀ v, v<N → (G v).length = g)
    (pairs : PairList N L X Y) (a b : Nat) :
    path_sum N G L X Y
      (fun i z => if sameLink a b (Y i) (mid G (Y i) z) then 1 else 0) ≤ 2*g := by
  apply orientation (A:=fun i _ => Y i) (B:=fun i z => mid G (Y i) z)
  intro w v
  refine Nat.le_trans (capacity pairs.ny [w] (row N G v) ?_) ?_
  · intro i hi z hz h
    obtain ⟨zb,_,_,_,_,_,_,_,ux,uz⟩ := paths_spec hz
    change w=Y i ∧ v=mid G (Y i) z at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨List.mem_singleton.mpr rfl,row_mem s zb uz⟩
  · simpa using row_size reg v

theorem paths_z (_s : Simple N G) (_reg : ∀ v, v<N → (G v).length = g)
    (pairs : PairList N L X Y) (v : Nat) :
    path_sum N G L X Y (fun _ z => if z = v then 1 else 0) ≤ N := by
  refine Nat.le_trans (capacity pairs.nx (V N) [v] ?_) ?_
  · intro i hi z _ h
    exact ⟨List.mem_range.mpr (pairs.bx i hi),List.mem_singleton.mpr h⟩
  · simp [V]

theorem paths_zp (s : Simple N G) (reg : ∀ v, v<N → (G v).length = g)
    (pairs : PairList N L X Y) (a b : Nat) :
    path_sum N G L X Y
      (fun i z => if sameLink a b z (mid G (Y i) z) then 1 else 0) ≤ 2*g := by
  apply orientation (A:=fun _ z => z) (B:=fun i z => mid G (Y i) z)
  intro w v
  refine Nat.le_trans (capacity pairs.ny (row N G v) [w] ?_) ?_
  · intro i hi z hz h
    obtain ⟨_,_,_,_,_,_,_,_,py,_⟩ := paths_spec hz
    change w=z ∧ v=mid G (Y i) z at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨row_mem s (pairs.by' i hi) py,List.mem_singleton.mpr rfl⟩
  · simpa using row_size reg v

end E552.Thin
