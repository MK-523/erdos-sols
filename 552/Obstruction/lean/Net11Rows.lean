import Synthesis

namespace E552.Frame
open E552.Defect
variable {N n g : Nat} {G W : Rows} {K : List Nat}

private theorem survivors {N : Nat} (L : List Nat) (nd : L.Nodup)
    (bd : ∀ x ∈ L, x < N) :
    ∃ S : List Nat, S.length + L.length = N ∧ S.Nodup ∧
      ∀ x, x ∈ S ↔ x < N ∧ x ∉ L := by
  let S := (List.range N).filter fun x => decide (x ∉ L)
  have mem (x : Nat) : x ∈ S ↔ x < N ∧ x ∉ L := by simp [S]
  have ns : S.Nodup := List.filter_sublist.nodup List.nodup_range
  have all : (S ++ L).Nodup := by
    refine List.nodup_append.mpr ⟨ns,nd,?_⟩
    intro x hx y hy eq
    subst y
    exact ((mem x).mp hx).2 hy
  have pe : (S ++ L).Perm (List.range N) := by
    apply (List.perm_ext_iff_of_nodup all List.nodup_range).mpr
    intro x
    rw [List.mem_append,mem,List.mem_range]
    constructor
    · exact fun t => t.elim And.left (bd x)
    · intro h
      by_cases hx : x ∈ L
      · exact Or.inr hx
      · exact Or.inl ⟨h,hx⟩
  have len := pe.length_eq
  rw [List.length_append,List.length_range] at len
  exact ⟨S,len,ns,mem⟩


/-- Relabel the surviving vertices by 0,...,n−1, retaining rows for
all original vertices, including those deleted. -/
theorem project_rows (s : Simple N G) (u : UniqueCommon N G)
    (deg : ∀ x, x<N → (G x).length=g)
    (nd : K.Nodup) (bd : Valid N K) (size : n+K.length=N) :
    ∃ (f : Nat → Nat) (W : Rows),
      (∀ x, x<n → f x<N ∧ f x ∉ K) ∧
      (∀ i, i<N → (W i).Nodup ∧ Valid n (W i) ∧ (W i).length ≤ g ∧
        g ≤ (W i).length + hits G K i) ∧
      (∀ i, i<N → ∀ x, x ∈ W i → f x ∈ G i) ∧
      UniqueCommon N W ∧ Simple n (fun x => W (f x)) ∧ UniqueCommon n (fun x => W (f x)) := by
  obtain ⟨R,sz,ns,mem⟩ := survivors K nd bd
  rw [show n=R.length by omega]
  let f : Nat → Nat := fun i => R[i]?.getD 0
  have fe (i : Nat) (hi : i < R.length) : f i = R[i] := by
    simp [f,List.getElem?_eq_getElem hi]
  have fs (i : Nat) (hi : i < R.length) : f i ∈ R := by
    rw [fe i hi]
    exact List.getElem_mem hi
  have fb (i : Nat) (hi : i < R.length) : f i < N := ((mem _).mp (fs i hi)).1
  have fi {i j : Nat} (hi : i < R.length) (hj : j < R.length)
      (e : f i = f j) : i = j := by
    rw [fe i hi,fe j hj] at e
    have aux := ns.idxOf_getElem i hi
    rw [e,ns.idxOf_getElem j hj] at aux
    exact aux.symm
  let W : Rows := fun i => (List.range R.length).filter fun j => decide (f j ∈ G i)
  have hmemb (i j : Nat) : j ∈ W i ↔ j < R.length ∧ f j ∈ G i := by simp [W]
  have nw (i) : (W i).Nodup := List.filter_sublist.nodup List.nodup_range
  have bw (i) : Valid R.length (W i) := fun j hj => ((hmemb i j).mp hj).1
  have ew (i j) (hj : j ∈ W i) : f j ∈ G i := ((hmemb i j).mp hj).2
  have uw : UniqueCommon N W := by
    intro i hi j hj ne a ia ja b ib jb
    exact fi (bw i _ ia) (bw i _ ib) (u i hi j hj ne _ (ew i _ ia) (ew j _ ja)
      _ (ew i _ ib) (ew j _ jb))
  refine ⟨f,W,fun i hi => (mem _).mp (fs i hi),?_,fun i _ j => ew i j,uw,?_,?_⟩
  · intro i hi
    have subset : W i ⊆ (G i).map R.idxOf := by
      intro v hv
      refine List.mem_map.mpr ⟨f v,ew i v hv,?_⟩
      rw [fe v (bw i v hv),ns.idxOf_getElem v (bw i v hv)]
    have upper := (nw i).length_le_of_subset subset
    rw [List.length_map,deg i hi] at upper
    refine ⟨nw i,bw i,upper,?_⟩
    have cover : G i ⊆ (W i).map f ++ K.filter (fun j => decide (j ∈ G i)) := by
      intro v hv
      by_cases vk : v ∈ K
      · exact List.mem_append.mpr (Or.inr (List.mem_filter.mpr ⟨vk,decide_eq_true hv⟩))
      have ins := (mem v).mpr ⟨s.bound i hi v hv,vk⟩
      obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp ins
      have fj : f j = v := (fe j hj).trans eq
      exact List.mem_append.mpr (.inl (List.mem_map.mpr
        ⟨j,(hmemb i j).mpr ⟨hj,by rw [fj]; exact hv⟩,fj⟩))
    have lower := (s.nodup i hi).length_le_of_subset cover
    rw [deg i hi,List.length_append,List.length_map] at lower
    exact lower
  · constructor
    · exact fun _ _ => nw _
    · exact fun _ _ => bw _
    · exact fun i hi e => s.loopless (f i) (fb i hi) (ew (f i) _ e)
    · intro i hi j hj
      exact (hmemb (f j) i).mpr ⟨hi,s.symm _ (fb i hi) _ (ew _ j hj)⟩
  · intro i hi j hj ne
    exact uw (f i) (fb i hi) (f j) (fb j hj) (fun e => ne (fi hi hj e))

end E552.Frame
