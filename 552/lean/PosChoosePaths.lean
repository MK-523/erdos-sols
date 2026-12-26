import PosColours

namespace E552.Thin
open E552.Defect
open Colours

theorem nd_index {L : List Nat} {X : Nat → Nat} (nd : (L.map X).Nodup) :
    L.Nodup := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    exact List.nodup_cons.mpr ⟨fun h => nd.1 (List.mem_map.mpr ⟨a,h,rfl⟩),ih nd.2⟩

private theorem nd_map {L : List Nat} {X : Nat → Nat} (nd : L.Nodup)
    (inj : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → X j ≠ X i) :
    (L.map X).Nodup := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.nodup_cons] at nd
    rw [List.map_cons,List.nodup_cons]
    constructor
    · intro h
      obtain ⟨b,hb,e⟩ := List.mem_map.mp h
      exact inj a (by simp) b (by simp [hb]) (fun h => nd.1 (h.symm ▸ hb)) e
    · exact ih nd.2 fun i hi j hj => inj i (List.mem_cons_of_mem _ hi) j
        (List.mem_cons_of_mem _ hj)

private theorem capacity {L : List Nat} {W T : Nat → Nat} (nd : L.Nodup)
    (bd : ∀ i ∈ L, T i < 64)
    (sep : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → ¬ (W j = W i ∧ T j = T i)) (v : Nat) :
    (L.filter (fun i => decide (W i = v))).length ≤ 64 := by
  let F := L.filter (fun i => decide (W i = v))
  have m (i) : i ∈ F ↔ i ∈ L ∧ W i = v := by simp [F]
  have nt : (F.map T).Nodup := by
    refine nd_map (List.filter_sublist.nodup nd) ?_
    intro i hi j hj ne e
    obtain ⟨il,wi⟩ := (m i).mp hi
    obtain ⟨jl,wj⟩ := (m j).mp hj
    exact sep i il j jl ne ⟨wj.trans wi.symm,e⟩
  have sub : F.map T ⊆ V 64 := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact List.mem_range.mpr (bd _ ((m _).mp hi).1)
  have le := nt.length_le_of_subset sub
  rw [List.length_map,List.length_range] at le
  exact le

theorem selection_of_colours {k : Nat} {G : Rows} {L : List Nat} {X Y : Nat → Nat}
    {f : Nat → Colours.Option}
    (nd : L.Nodup) (hf : ∀ i ∈ L, f i ∈ opts (k^2) G X Y i)
    (safe : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → ¬ bad G X Y i (f i) j (f j)) :
    Selection (k^2) G L X Y (fun i => (f i).1) := by
  have path (i) (hi : i ∈ L) := mem.mp (hf i hi)
  refine ⟨fun i hi => (path i hi).1, ?_, ?_, ?_, ?_⟩
  · exact capacity (T:=fun i => (f i).2.1) nd (fun i hi => (path i hi).2.1)
      fun i hi j hj ne e => safe i hi j hj ne (Or.inl e)
  · exact capacity (T:=fun i => (f i).2.2.1) nd (fun i hi => (path i hi).2.2.1)
      fun i hi j hj ne e => safe i hi j hj ne (Or.inr (Or.inl e))
  · exact capacity (T:=fun i => (f i).2.2.2) nd (fun i hi => (path i hi).2.2.2)
      fun i hi j hj ne e => safe i hi j hj ne (Or.inr (Or.inr (Or.inl e)))
  · intro i hi j hj
    by_cases ne : i = j
    · subst j
      obtain ⟨_,xz,_,uy,px,up,_⟩ := paths_spec (path i hi).1
      exact ⟨Or.inr up,Or.inr uy,Or.inl xz,Or.inl (Ne.symm px)⟩
    have h := safe i hi j hj ne
    unfold bad sameLink at h
    grind

/-- Select one path for every pair, with at most 64 uses of each internal
vertex per role. Deletion requests on the first links are disjoint from
retention requests on the last two links. -/
theorem choose_paths {k c : Nat} {G : Rows} {L : List Nat} {X Y : Nat → Nat}
    (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (reg : ∀ v, v<k^2 → (G v).length = k-c) (big : 1000*(c+1) ≤ k)
    (hk : 100000 ≤ k) (pairs : PairList (k^2) L X Y) :
    ∃ Z, Selection (k^2) G L X Y Z := by
  have nd := nd_index pairs.nx
  have pq : 0 < 65536*(k^2) := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
  have lo (i : Nat) (hi : i ∈ L) : 2*(65536*(k^2)) ≤ (opts (k^2) G X Y i).length := by
    have h := paths_many s u reg big (pairs.bx i hi) (pairs.by' i hi) (pairs.ne i hi)
    unfold opts
    rw [amount]
    omega
  obtain ⟨f,hf,safe⟩ := E552.PosChoice.transversal nd (sym G X Y) pq lo
    (fun _ _ _ m => conflict_count s reg pairs hk m)
  exact ⟨_,selection_of_colours nd hf safe⟩

end E552.Thin
