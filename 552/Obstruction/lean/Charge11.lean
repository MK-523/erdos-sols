import Diff11

namespace E552.Robust
open E552.Defect E552.Network E552.Pres
variable {N x y u v d p t : Nat} {G H : Rows} {A : List Nat}

/-- Once both outside edges survive, a destroyed path charges one
missing middle edge. For fixed x and that oriented edge, the new
destination is unique by the common-neighbor property of H. -/
private theorem one (s : Simple N G) (h : Simple N H) (un : UniqueCommon N H)
    (xb : x<N) (xu : u ∈ both G H x) (uv : v ∈ G u) :
    S (Minus H G x) (fun y => if v ∈ both G H y then 1 else 0) ≤
      if v ∈ Minus G H u then 1 else 0 := by
  let A := (Minus H G x).filter fun y => decide (v ∈ both G H y)
  have nd : A.Nodup := List.filter_sublist.nodup ((diff h s).nodup _ xb)
  have sz : S (Minus H G x) (fun y => if v ∈ both G H y then 1 else 0)=A.length := by
    simpa [A,S_const] using (S_filter (Minus H G x)
      (fun y => decide (v ∈ both G H y)) (fun _ => 1)).symm
  rw [sz]
  have vb := s.bound u (s.bound x xb u (both_mem.mp xu).1) v uv
  have witness (i) (hi : i ∈ A) : i ∈ H x ∧ i ∉ G x ∧ i ∈ H v ∧ x≠v := by
    obtain ⟨new,iy⟩ := List.mem_filter.mp hi
    obtain ⟨ix,out⟩ := minus_mem.mp new
    obtain ⟨a,b⟩ := both_mem.mp (of_decide_eq_true iy)
    have ib := h.bound _ xb _ ix
    exact ⟨ix,out,h.symm i ib v b,fun e => out (s.symm i ib x (e.symm ▸ a))⟩
  by_cases emp : A=[]
  · rw [emp]; exact Nat.zero_le _
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil A emp
  obtain ⟨ix,no,iv,ne⟩ := witness i hi
  have lost : v ∈ Minus G H u := by
    refine minus_mem.mpr ⟨uv,fun keep => no ?_⟩
    obtain ⟨ux,hu⟩ := both_mem.mp xu
    have eq := un x xb v vb ne u hu (h.symm _ (h.bound _ xb _ hu) _ keep) i ix iv
    exact eq ▸ ux
  rw [if_pos lost]
  have sub : A ⊆ [i] := by
    intro j hj
    obtain ⟨jx,_,jv,_⟩ := witness _ hj
    exact List.mem_singleton.mpr (un x xb v vb ne j jx jv i ix iv)
  exact nd.length_le_of_subset sub

theorem charge (s : Simple N G) (h : Simple N H) (un : UniqueCommon N H)
    (xb : x<N) : S (Minus H G x) (middle G H x) ≤ S (G x) (loss G H) := by
  have sh := (shared s h).1
  have sd := diff h s
  have e : S (Minus H G x) (middle G H x) =
      S (both G H x) (fun u => S (Minus H G x) (fun y => hits G (both G H y) u)) :=
    S_swap _ _ (fun y u => hits G (both G H y) u)
  rw [e,decompose s h xb (loss G H)]
  refine Nat.le_trans (S_le ?_) (Nat.le_add_right _ _)
  intro u hu
  have ub := sh.bound _ xb _ hu
  have hz (y) (hy : y ∈ Minus H G x) := hits_row s ub
    (sh.nodup y (sd.bound _ xb _ hy)) (sh.bound y (sd.bound _ xb _ hy))
  rw [S_eq hz, S_swap _ _ (fun y v => if v ∈ both G H y then 1 else 0)]
  have right : loss G H u = S (G u) (fun v => if v ∈ Minus G H u then 1 else 0) := by
    have eq := S_sub ((diff s h).nodup u ub) (s.nodup u ub)
      (show Minus G H u ⊆ G u from fun _ hv => (minus_mem.mp hv).1) (fun _ => 1)
    simpa [loss,S_const] using eq
  rw [right]
  exact S_le fun v hv => one s h un xb hu hv

end E552.Robust
#print axioms E552.Robust.charge
