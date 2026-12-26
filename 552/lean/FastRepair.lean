import FastReach

namespace E552.FastBlock
open E552.Defect E552.Batch
variable {N k g a m : Nat} {A : List Nat} {G R M : Rows}

private def slots (A : List Nat) (m : Nat) :=
  A.flatMap fun x => (V m).map fun i => (x,i)

private theorem has {z : Nat × Nat} :
    z ∈ slots A m ↔ z.1 ∈ A ∧ z.2 < m := by
  rcases z with ⟨x,i⟩
  simp [slots,V]

private theorem size (A : List Nat) (m : Nat) : (slots A m).length = A.length*m := by
  unfold slots
  induction A with
  | nil => simp
  | cons x A ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_range,ih,
      List.length_cons,Nat.succ_mul,Nat.add_comm]

private theorem unique {α β : Type} {L : List α} {f : α → β}
    (nd : L.Nodup) (inj : ∀ i ∈ L, ∀ j ∈ L, f i = f j → i=j) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.nodup_cons] at nd
    rw [List.map_cons,List.nodup_cons]
    constructor
    · intro h
      obtain ⟨b,hb,e⟩ := List.mem_map.mp h
      have ba := inj b (by simp [hb]) a (by simp) e
      exact nd.1 (ba ▸ hb)
    · exact ih nd.2 fun i hi j hj => inj i (List.mem_cons_of_mem _ hi) j
        (List.mem_cons_of_mem _ hj)

private theorem slot_unique (na : A.Nodup) : (slots A m).Nodup := by
  induction A with
  | nil => simp [slots]
  | cons x A ih =>
    rw [List.nodup_cons] at na
    change (((V m).map fun i => (x,i)) ++ slots A m).Nodup
    refine List.nodup_append.mpr ⟨unique List.nodup_range
      (fun i _ j _ e => congrArg Prod.snd e), ih na.2, ?_⟩
    rintro a ha b hb rfl
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact na.1 (has.mp hb).1

private theorem injection (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ x, x<k^2 → (G x).length=g) (gk : g≤k) (kg : k≤2*g) (mk : 100*m≤k)
    (sub : ∀ x, x<k^2 → R x ⊆ G x)
    (nd : ∀ x, x<k^2 → (R x).Nodup)
    (lo : ∀ x, x<k^2 → g ≤ 2*(R x).length)
    (na : A.Nodup) (ba : Valid (k^2) A) (small : 100*m*A.length ≤ k^2) :
    ∃ f, Matching (slots A m) (fun z v => v ∈ R z.1) f := by
  apply hall_match (slot_unique na)
  intro T nt st B cov
  let X := A.filter fun x => decide (x ∈ T.map Prod.fst)
  let D := (V (k^2)).filter fun v => decide (v ∈ B)
  have nx : X.Nodup := List.filter_sublist.nodup na
  have bx : Valid (k^2) X := fun _ h => ba _ (List.mem_filter.mp h).1
  have nD : D.Nodup := List.filter_sublist.nodup List.nodup_range
  have bd : Valid (k^2) D := fun _ h => List.mem_range.mp (List.mem_filter.mp h).1
  have few : 100*m*X.length ≤ k^2 :=
    Nat.le_trans (Nat.mul_le_mul_left _ List.filter_sublist.length_le) small
  have all (x) (hx : x ∈ X) : R x ⊆ D := by
    intro v hv
    have ins : x ∈ T.map Prod.fst := of_decide_eq_true (List.mem_filter.mp hx).2
    obtain ⟨z,hz,e⟩ := List.mem_map.mp ins
    have vb := s.bound x (bx x hx) _ (sub x (bx x hx) hv)
    exact List.mem_filter.mpr ⟨List.mem_range.mpr vb,
      decide_eq_true (cov z hz v (show v ∈ R z.1 from e.symm ▸ hv))⟩
  have cover : T ⊆ slots X m := by
    intro z hz
    obtain ⟨a,b⟩ := has.mp (st hz)
    exact has.mpr ⟨List.mem_filter.mpr ⟨a,decide_eq_true (List.mem_map.mpr ⟨z,hz,rfl⟩)⟩,b⟩
  have right : D ⊆ B := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have e := nt.length_le_of_subset cover
  rw [size] at e
  exact Nat.le_trans e (Nat.le_trans
    (repair_expansion s u deg gk kg mk sub nd lo nx bx nD bd few all)
    (nD.length_le_of_subset right))

/-- Complete the residual demands by edges with pairwise distinct right
endpoints. Even m copies of every exceptional row can be accommodated. -/
theorem repair (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ x, x<k^2 → (G x).length=g) (gk : g≤k) (kg : k≤2*g) (mk : 100*m≤k)
    (sub : ∀ x, x<k^2 → R x ⊆ G x)
    (nd : ∀ x, x<k^2 → (R x).Nodup)
    (lo : ∀ x, x<k^2 → g ≤ 2*(R x).length)
    (mu : ∀ x, x<k^2 → (M x).length ≤ m)
    (small : 100*m*((List.range (k^2)).filter fun x => decide ((M x).length<m)).length ≤ k^2) :
    ∃ L : Rows, (∀ x, x<k^2 → L x ⊆ R x) ∧ (∀ x, x<k^2 → (L x).Nodup) ∧
      (∀ x, x<k^2 → (M x).length + (L x).length=m) ∧
      ∀ x, x<k^2 → ∀ y, y<k^2 → ∀ v, v ∈ L x → v ∈ L y → x=y := by
  let A := (V (k^2)).filter fun x => decide ((M x).length<m)
  have na : A.Nodup := List.filter_sublist.nodup List.nodup_range
  have ba : Valid (k^2) A := fun _ h => List.mem_range.mp (List.mem_filter.mp h).1
  obtain ⟨f,hf,inj⟩ := injection s u deg gk kg mk sub nd lo na ba small
  let L := fun x => (V (m-(M x).length)).map fun i => f (x,i)
  have here (x i) (hx : x<k^2) (hi : i ∈ V (m-(M x).length)) : (x,i) ∈ slots A m := by
    have := List.mem_range.mp hi
    exact has.mpr ⟨List.mem_filter.mpr ⟨List.mem_range.mpr hx,
      decide_eq_true (by dsimp; omega)⟩,by dsimp; omega⟩
  refine ⟨L,?_,?_,?_,?_⟩
  · intro x hx v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    exact hf _ (here _ _ hx hi)
  · intro x hx
    exact unique List.nodup_range fun i hi j hj e =>
      congrArg Prod.snd (inj _ (here _ _ hx hi) _ (here _ _ hx hj) e)
  · intro x hx
    unfold L
    rw [List.length_map,List.length_range,Nat.add_sub_of_le (mu x hx)]
  · intro x hx y hy v a b
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp a
    obtain ⟨j,hj,e⟩ := List.mem_map.mp b
    exact congrArg Prod.fst (inj _ (here _ _ hx hi) _ (here _ _ hy hj) e.symm)

end E552.FastBlock
