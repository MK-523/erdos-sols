import Net11Cover

namespace E552.Frame
open E552.Defect E552.PosSpec
variable {N x d : Nat} {G F W : Rows} {C : List Nat}

private theorem hit_line {i : Nat} {L : List Nat} (s : Simple N G) (ib : i<N)
    (nd : L.Nodup) (cl : ∀ a ∈ L, ∀ b ∈ L, a≠b → Gap G a b) :
    hits G L i ≤ 1 := by
  let P := L.filter fun z => decide (z ∈ G i)
  have n : P.Nodup := List.filter_sublist.nodup nd
  change P.length ≤ 1
  cases e : P with
  | nil => decide
  | cons a t =>
    have ha : a ∈ P := by rw [e]; simp
    have sub : P ⊆ [a] := by
      intro b hb
      simp only [P,List.mem_filter,decide_eq_true_eq] at ha hb
      exact List.mem_singleton.mpr (Classical.byContradiction fun ne =>
        (cl b hb.1 a ha.1 ne).2 ⟨i,s.symm i ib b hb.2,s.symm i ib a ha.2⟩)
    rw [← e]
    exact n.length_le_of_subset sub

private theorem peel (s : Simple N G) (xb : x<N)
    (vl : ValidLines N d G (C.flatMap F) W)
    (cov : ∀ a ∈ C, ∃ i ∈ F a, x ∈ W i) :
    ∃ Y : List Nat, Y.Nodup ∧ Valid N Y ∧
      Y.length + C.length*d ≤ (D N G x).length ∧
      (∀ i, i<N → hits G (D N G x) i ≤ hits G Y i + C.length) ∧
      ∀ z ∈ D N G x, (∀ i ∈ C.flatMap F, x ∈ W i → z ∉ W i) → z ∈ Y := by
  induction C with
  | nil =>
    exact ⟨D N G x, (simple_D N G).nodup _ xb, (simple_D N G).bound _ xb,
      by simp, fun i _ => by simp, fun _ hz _ => hz⟩
  | cons a C ih =>
    rw [List.flatMap_cons] at vl ⊢
    obtain ⟨i,ia,xi⟩ := cov a (by simp)
    have il : i ∈ F a ++ C.flatMap F := List.mem_append.mpr (Or.inl ia)
    have sub : C.flatMap F ⊆ F a ++ C.flatMap F := fun _ h => List.mem_append.mpr (Or.inr h)
    have parts := List.nodup_append.mp vl.1
    obtain ⟨L,nl,bl,sz,meet,keep⟩ := ih
      ⟨parts.2.1,fun j h => vl.2.1 j (sub h),fun j hj k hk => vl.2.2 j (sub hj) k (sub hk)⟩
      (fun b hb => cov b (List.mem_cons_of_mem _ hb))
    obtain ⟨ni,bi,len,gap⟩ := vl.2.1 i il
    let Y := L.filter fun z => decide (z ∉ W i)
    let Z := L.filter fun z => decide (z ∈ W i)
    have ny : Y.Nodup := List.filter_sublist.nodup nl
    have nz : Z.Nodup := List.filter_sublist.nodup nl
    have use : W i ⊆ x::Z := by
      intro z hz
      by_cases e : x=z
      · exact List.mem_cons.mpr (.inl e.symm)
      have zd := mem_D.mpr ⟨bi z hz,gap x xi z hz e⟩
      have zl := keep z zd (by
        intro j hj xj zj
        have ne := parts.2.2 i ia j hj
        exact e (vl.2.2 i il j (sub hj) ne x xi xj z hz zj))
      exact List.mem_cons.mpr (.inr (List.mem_filter.mpr ⟨zl,decide_eq_true hz⟩))
    have lz := ni.length_le_of_subset use
    rw [List.length_cons] at lz
    have nt : (Y++Z).Nodup := by
      refine List.nodup_append.mpr ⟨ny,nz,?_⟩
      intro v hv w hw eq
      exact (of_decide_eq_true (List.mem_filter.mp hv).2) (eq.symm ▸
        of_decide_eq_true (List.mem_filter.mp hw).2)
    have ly := nt.length_le_of_subset (show Y++Z ⊆ L from by
      intro z hz
      rcases List.mem_append.mp hz with h|h <;> exact (List.mem_filter.mp h).1)
    rw [List.length_append] at ly
    refine ⟨Y,ny,fun z hz => bl z (List.mem_filter.mp hz).1,?_,?_,?_⟩
    · rw [List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
    · intro j jb
      have cut : hits G L j ≤ hits G Y j + hits G (W i) j := by
        unfold hits
        rw [← List.length_append]
        apply (List.filter_sublist.nodup nl).length_le_of_subset
        intro z hz
        obtain ⟨zl,zj⟩ := List.mem_filter.mp hz
        apply List.mem_append.mpr
        by_cases e : z ∈ W i
        · exact .inr (List.mem_filter.mpr ⟨e,zj⟩)
        · exact .inl (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨zl,decide_eq_true e⟩,zj⟩)
      have hj := hit_line s jb ni gap
      have step := meet j jb
      rw [List.length_cons]
      omega
    · intro z hz miss
      exact List.mem_filter.mpr ⟨keep z hz (fun j hj => miss j (sub hj)),
        decide_eq_true (miss i il xi)⟩

theorem remainder (s : Simple N G) (xb : x<N)
    (vl : ValidLines N d G (C.flatMap F) W)
    (full : x ∉ exceptional N C F W) :
    ∃ Y : List Nat, Y.Nodup ∧ Valid N Y ∧
      Y.length + C.length*d ≤ (D N G x).length ∧
      ∀ i, i<N → hits G (D N G x) i ≤ hits G Y i + C.length := by
  have cov : ∀ a ∈ C, ∃ i ∈ F a, x ∈ W i := by
    intro a ha
    exact Classical.byContradiction fun no => full (exceptional_iff.mpr
      ⟨xb,a,ha,fun i hi hx => no ⟨i,hi,hx⟩⟩)
  obtain ⟨Y,n,b,h,m,_⟩ := peel s xb vl cov
  exact ⟨Y,n,b,h,m⟩
#print axioms remainder
end E552.Frame
