import BatchHall

namespace E552.Balanced
open E552.Defect E552.Batch

variable {N : Nat} {R : Rows} {A D : List Nat}

private theorem map_unique {α β : Type} {L : List α} {f : α → β}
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

private def fibre (B : List (Nat × Nat)) (v : Nat) :=
  B.filter (fun p => decide (p.1=v))

private theorem count (nd : D.Nodup) (B : List (Nat × Nat)) :
    S D (fun v => (fibre B v).length) ≤ B.length := by
  induction B with
  | nil => simp [fibre,S_const]
  | cons a B ih =>
    have eq (v : Nat) : (fibre (a::B) v).length =
        (if v ∈ [a.1] then 1 else 0) + (fibre B v).length := by
      by_cases e : a.1=v <;> simp [fibre,e,Ne.symm,Nat.add_comm]
    simp only [eq,S_add,List.length_cons]
    rw [S_mem]
    have sub : D.filter (fun v => decide (v ∈ [a.1])) ⊆ [a.1] :=
      fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
    have h := (List.filter_sublist.nodup nd).length_le_of_subset sub
    rw [List.length_singleton] at h
    omega

/-- Capacities may differ between right vertices. A list of slots replaces
each right vertex in the finite Hall matching. -/
theorem capacities (cost : Nat → Nat) (valid : ∀ x, x<N → Valid N (R x))
    (feasible : ∀ A : List Nat, A.Nodup → Valid N A → ∀ D : List Nat, D.Nodup →
      Valid N D → (∀ x ∈ A, R x ⊆ D) → A.length ≤ S D cost) :
    ∃ f : Nat → Nat, (∀ x, x<N → f x ∈ R x) ∧
      ∀ v, ((List.range N).filter (fun x => decide (f x=v))).length ≤ cost v := by
  let E := fun (x : Nat) (p : Nat × Nat) => p.1 ∈ R x ∧ p.2 < cost p.1
  have hall : Hall (V N) E := by
    classical
    intro A na sa B cov
    have ba : Valid N A := fun _ h => List.mem_range.mp (sa h)
    let D := (V N).filter (fun y => decide (∀ j, j<cost y → (y,j) ∈ B))
    have mem (y) : y ∈ D ↔ y<N ∧ ∀ j, j<cost y → (y,j) ∈ B := by simp [D,V]
    have nd : D.Nodup := List.filter_sublist.nodup List.nodup_range
    have bd : Valid N D := fun _ h => ((mem _).mp h).1
    have sub (x) (hx : x ∈ A) : R x ⊆ D := by
      intro y hy
      exact (mem y).mpr ⟨valid x (ba x hx) y hy,fun j hj => cov x hx (y,j) ⟨hy,hj⟩⟩
    refine Nat.le_trans (feasible _ na ba D nd bd sub) (Nat.le_trans ?_ (count nd B))
    refine S_le fun v hv => ?_
    have slots : (V (cost v)).map (fun j => (v,j)) ⊆ fibre B v := by
      intro p hp
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
      exact List.mem_filter.mpr ⟨((mem _).mp hv).2 j (List.mem_range.mp hj),by simp⟩
    have ns : ((V (cost v)).map (fun j => (v,j))).Nodup :=
      map_unique List.nodup_range (fun i _ j _ h => congrArg Prod.snd h)
    have sz := ns.length_le_of_subset slots
    rwa [List.length_map,List.length_range] at sz
  obtain ⟨f,hf,inj⟩ := hall_match List.nodup_range hall
  refine ⟨fun x => (f x).1,fun x hx => (hf x (List.mem_range.mpr hx)).1,fun v => ?_⟩
  let L := (V N).filter (fun x => decide ((f x).1=v))
  have nf : (L.map f).Nodup := map_unique (List.filter_sublist.nodup List.nodup_range)
    (fun x hx y hy => inj x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1)
  have contained : L.map f ⊆ (V (cost v)).map (fun j => (v,j)) := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    have h : (f x).1=v := of_decide_eq_true (List.mem_filter.mp hx).2
    rw [← h]
    exact List.mem_map.mpr ⟨(f x).2,List.mem_range.mpr
      (hf x (List.mem_filter.mp hx).1).2,rfl⟩
  have ub := nf.length_le_of_subset contained
  rw [List.length_map,List.length_map,List.length_range] at ub
  exact ub

end E552.Balanced
