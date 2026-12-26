import Net11Rows

namespace E552.Frame
open E552.Defect
variable {N g a x d e r : Nat} {G F : Rows} {A C : List Nat}

private theorem thin_row (s : Simple N G) (u : UniqueCommon N G)
    (deg : ∀ x, x<N → (G x).length=g) (nz : 0<N) (ha : a ∈ G 0) :
    g ≤ ((G a).filter fun i => decide (i≠0 ∧ i ∉ G 0)).length + 2 := by
  let U := (G a).filter fun i => decide (i≠0 ∧ i ∉ G 0)
  let V := (G a).filter fun i => decide (i ∈ G 0)
  have ab := s.bound 0 nz a ha
  have ne : a ≠ 0 := fun eq => s.loopless 0 nz (eq ▸ ha)
  have h : V.length ≤ 1 := common_le_one s u ab nz ne
  have sub : G a ⊆ 0 :: (U ++ V) := by
    intro i hi
    by_cases z : i=0
    · exact List.mem_cons.mpr (Or.inl z)
    by_cases m : i ∈ G 0
    · exact List.mem_cons.mpr (.inr (List.mem_append.mpr (.inr
        (List.mem_filter.mpr ⟨hi,decide_eq_true m⟩))))
    exact List.mem_cons.mpr (.inr (List.mem_append.mpr (.inl
      (List.mem_filter.mpr ⟨hi,decide_eq_true ⟨z,m⟩⟩))))
  have q := (s.nodup a ab).length_le_of_subset sub
  rw [deg a ab,List.length_cons,List.length_append] at q
  change g ≤ U.length + 2
  omega

private theorem flat_nodup (s : Simple N G) (u : UniqueCommon N G)
    (nz : 0<N) (na : A.Nodup) (sub : A ⊆ G 0)
    (nd : ∀ v ∈ A, (F v).Nodup)
    (inc : ∀ v ∈ A, ∀ i ∈ F v, i ∈ G v ∧ i≠0) :
    (A.flatMap F).Nodup := by
  induction A with
  | nil => simp
  | cons v A ih =>
    have sn : A ⊆ v::A := fun _ h => List.mem_cons_of_mem _ h
    have av : v ∈ v::A := by simp
    obtain ⟨out,no⟩ := List.nodup_cons.mp na
    rw [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨nd v av,ih no (sn.trans sub)
      (fun a h => nd a (sn h)) (fun a h => inc a (sn h)),?_⟩
    intro i hi j hj eq
    obtain ⟨w,hw,wj⟩ := List.mem_flatMap.mp hj
    have vb := s.bound 0 nz v (sub av)
    have wb := s.bound 0 nz w (sub (sn hw))
    have vi := inc v av i hi
    exact vi.2 (u v vb w wb (fun e => out (e.symm ▸ hw)) i vi.1
      (eq.symm ▸ (inc w (sn hw) j wj).1)
      0 (s.symm 0 nz _ (sub av)) (s.symm 0 nz _ (sub (sn hw))))

private theorem hits_subset (G : Rows) {A B : List Nat} (na : A.Nodup) (sub : A ⊆ B) (x : Nat) :
    hits G A x ≤ hits G B x := by
  unfold hits
  apply (List.filter_sublist.nodup na).length_le_of_subset
  intro y h
  exact List.mem_filter.mpr ⟨sub (List.mem_filter.mp h).1,(List.mem_filter.mp h).2⟩

private theorem hit_bound (s : Simple N G) (u : UniqueCommon N G)
    (xb : x<N) (bd : Valid N A) (out : x ∉ A) :
    hits G (A.flatMap G) x ≤ A.length := by
  induction A with
  | nil => simp [hits]
  | cons v A ih =>
    have sn : A ⊆ v::A := fun _ h => List.mem_cons_of_mem _ h
    have av : v ∈ v::A := by simp
    have n := common_le_one s u (bd v av) xb (fun e => out (e ▸ av))
    have e := ih (fun _ h => bd _ (sn h)) (fun h => out (sn h))
    rw [List.flatMap_cons,hits,List.filter_append,List.length_append,List.length_cons]
    unfold hits at n e
    omega

/-- Delete the centers and a prescribed number of leaves at each center.
One extra center uses a partial row so the number deleted is exact. -/
theorem puncture (s : Simple N G) (u : UniqueCommon N G)
    (deg : ∀ x, x<N → (G x).length=g) (nz : 0<N)
    (rg : r+1≤g) (dg : d+2≤g) (ed : e≤d) :
    ∃ (C Z K : List Nat) (F : Rows),
      C.Nodup ∧ C.length=r ∧ (C.flatMap F).Nodup ∧
      (∀ v ∈ C, (F v).length=d ∧ F v ⊆ G v) ∧
      C ⊆ Z ∧ Z ⊆ K ∧ K.Nodup ∧ Valid N K ∧ K.length=r+2+e+r*d ∧
      (∀ i ∈ C.flatMap F, i ∈ K ∧ i ∉ Z) ∧
      (∀ x, x<N → x ∉ Z → hits G K x ≤ r+2) := by
  have al : ((G 0).take (r+1)).length=r+1 := by
    rw [List.length_take,deg 0 nz,Nat.min_eq_left rg]
  obtain ⟨a,C,ac⟩ : ∃ a C, (G 0).take (r+1)=a::C := by
    cases h : (G 0).take (r+1) with
    | nil => rw [h,List.length_nil] at al; omega
    | cons v C => exact ⟨v,C,rfl⟩
  let A := a::C
  let Z := 0::A
  let F : Rows := fun v => ((G v).filter fun i => decide (i≠0 ∧ i ∉ G 0)).take
    (if v=a then e else d)
  let K := Z ++ A.flatMap F
  have ca : C ⊆ A := fun _ h => List.mem_cons_of_mem _ h
  have az : A ⊆ Z := fun _ h => List.mem_cons_of_mem _ h
  have zk : Z ⊆ K := fun _ h => List.mem_append.mpr (.inl h)
  have la : A.length=r+1 := by unfold A; rw [← ac]; exact al
  have lc : C.length=r := by unfold A at la; rw [List.length_cons] at la; omega
  have na : A.Nodup := by
    unfold A
    rw [← ac]
    exact (List.take_sublist _ _).nodup (s.nodup 0 nz)
  obtain ⟨out,nc⟩ := List.nodup_cons.mp na
  have sub : A ⊆ G 0 := by unfold A; rw [← ac]; exact List.take_subset _ _
  have ba : Valid N A := fun v hv => s.bound 0 nz _ (sub hv)
  have len (v) (hv : v ∈ A) : (F v).length = if v=a then e else d := by
    unfold F
    rw [List.length_take]
    have h := thin_row s u deg nz (sub hv)
    exact Nat.min_eq_left (by split <;> omega)
  have lf (v) (hv : v ∈ C) : (F v).length=d :=
    (len v (ca hv)).trans (if_neg (show v≠a from fun h => out (h ▸ hv)))
  have nf (v) (hv : v ∈ A) : (F v).Nodup :=
    (List.take_sublist _ _).nodup (List.filter_sublist.nodup (s.nodup v (ba v hv)))
  have ef (v) (i) (hi : i ∈ F v) : i ∈ G v ∧ i≠0 ∧ i ∉ G 0 := by
    obtain ⟨m,p⟩ := List.mem_filter.mp (List.mem_of_mem_take hi)
    exact ⟨m,of_decide_eq_true p⟩
  have af (i) (hi : i ∈ A.flatMap F) : i ∉ Z ∧ i<N := by
    obtain ⟨v,hv,fv⟩ := List.mem_flatMap.mp hi
    obtain ⟨iv,no,non⟩ := ef v i fv
    exact ⟨fun iz => (List.mem_cons.mp iz).elim no (fun h => non (sub h)),s.bound v (ba v hv) i iv⟩
  have same (v) (_ : v ∈ A) (i) (hi : i ∈ F v) : i ∈ G v ∧ i≠0 :=
    ⟨(ef v i hi).1,(ef v i hi).2.1⟩
  have nA := flat_nodup s u nz na sub nf same
  have nC := flat_nodup s u nz nc (ca.trans sub) (fun v h => nf v (ca h)) (fun v h => same v (ca h))
  have zn : Z.Nodup := List.nodup_cons.mpr ⟨fun h => s.loopless 0 nz (sub h),na⟩
  have kn : K.Nodup := List.nodup_append.mpr
    ⟨zn,nA,fun _ h _ h' eq => (af _ h').1 (eq ▸ h)⟩
  have kb : Valid N K := by
    intro i hi
    rcases List.mem_append.mp hi with hz|hf
    · rcases List.mem_cons.mp hz with eq|ha
      · exact eq.symm ▸ nz
      · exact ba _ ha
    exact (af _ hf).2
  refine ⟨C,Z,K,F,nc,lc,nC,fun v h => ⟨lf v h,fun i hi => (ef v i hi).1⟩,
    ca.trans az,zk,kn,kb,?_,?_,?_⟩
  · have fl : (C.flatMap F).length = r*d := by
      rw [List.length_flatMap]
      change S C (fun v => (F v).length) = r*d
      rw [S_eq (g:=fun _ => d) lf,S_const,lc]
    have fa := len a (by simp [A])
    rw [if_pos rfl] at fa
    unfold K Z A
    rw [List.length_append,List.length_cons,List.length_cons,List.flatMap_cons,List.length_append,fa,fl]
    omega
  · intro i hi
    have ha : i ∈ A.flatMap F := by
      unfold A
      rw [List.flatMap_cons]
      exact List.mem_append.mpr (.inr hi)
    exact ⟨List.mem_append.mpr (.inr ha),(af _ ha).1⟩
  · intro x xb xz
    have env : K ⊆ A ++ A.flatMap G := by
      intro i hi
      rcases List.mem_append.mp hi with hz|hf
      · rcases List.mem_cons.mp hz with eq|ha
        · have m : a ∈ A := by simp [A]
          exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr
            ⟨a,m,eq.symm ▸ s.symm 0 nz _ (sub m)⟩))
        exact List.mem_append.mpr (.inl ha)
      obtain ⟨v,hv,fv⟩ := List.mem_flatMap.mp hf
      exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨v,hv,(ef v i fv).1⟩))
    have one := Nat.le_trans (hits_subset G na sub x)
      (common_le_one s u nz xb (fun eq => xz (List.mem_cons.mpr (.inl eq.symm))))
    have two := hit_bound s u xb ba (fun h => xz (az h))
    refine Nat.le_trans (hits_subset G kn env x) ?_
    rw [hits,List.filter_append,List.length_append]
    unfold hits at one two
    omega

end E552.Frame
