import Base

namespace E552.Gap

/-- A fixed-point-free action of order three splits a finite list into triples. -/
private theorem free_three {α : Type} [DecidableEq α] (f : α → α) (l : List α)
    (nd : l.Nodup)
    (step : ∀ x ∈ l, f x ∈ l ∧ f x ≠ x ∧ f (f (f x)) = x) :
    3 ∣ l.length := by
  by_cases empty : l = []
  · rw [empty, List.length_nil]
    exact Nat.dvd_zero _
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil l empty
  obtain ⟨hy,hyx,cyc⟩ := step x hx
  obtain ⟨hz,hzy,_⟩ := step (f x) hy
  have hzx : f (f x) ≠ x := by
    intro e
    exact hyx ((congrArg f e).symm.trans cyc)
  let l₁ := l.erase x
  let l₂ := l₁.erase (f x)
  let l₃ := l₂.erase (f (f x))
  have nd₁ : l₁.Nodup := nd.erase _
  have nd₂ : l₂.Nodup := nd₁.erase _
  have nd₃ : l₃.Nodup := nd₂.erase _
  have hy₁ : f x ∈ l₁ := nd.mem_erase_iff.mpr ⟨hyx,hy⟩
  have hz₂ : f (f x) ∈ l₂ :=
    nd₁.mem_erase_iff.mpr ⟨hzy, nd.mem_erase_iff.mpr ⟨hzx,hz⟩⟩
  have len : l.length = l₃.length + 3 := by
    have h₁ : l₁.length = l.length - 1 := List.length_erase_of_mem hx
    have h₂ : l₂.length = l₁.length - 1 := List.length_erase_of_mem hy₁
    have h₃ : l₃.length = l₂.length - 1 := List.length_erase_of_mem hz₂
    have pos := List.length_pos_of_mem hz₂
    omega
  have mem (v : α) : v ∈ l₃ ↔ v ≠ f (f x) ∧ v ≠ f x ∧ v ≠ x ∧ v ∈ l := by
    rw [show l₃ = l₂.erase (f (f x)) from rfl, nd₂.mem_erase_iff,
      show l₂ = l₁.erase (f x) from rfl, nd₁.mem_erase_iff,
      show l₁ = l.erase x from rfl, nd.mem_erase_iff]
  have rest : ∀ v ∈ l₃, f v ∈ l₃ ∧ f v ≠ v ∧ f (f (f v)) = v := by
    intro v hv
    obtain ⟨hvz,hvy,hvx,hvl⟩ := (mem v).mp hv
    obtain ⟨hfv,hne,hcyc⟩ := step v hvl
    refine ⟨(mem _).mpr ⟨?_,?_,?_,hfv⟩,hne,hcyc⟩
    · intro e
      apply hvy
      calc
        v = f (f (f v)) := hcyc.symm
        _ = f (f (f (f x))) := congrArg (fun t => f (f t)) e
        _ = f x := congrArg f cyc
    · intro e
      exact hvx (hcyc.symm.trans ((congrArg (fun t => f (f t)) e).trans cyc))
    · intro e
      exact hvz (hcyc.symm.trans (congrArg (fun t => f (f t)) e))
  rw [len]
  exact Nat.dvd_add (free_three f l₃ nd₃ rest) (Nat.dvd_refl 3)
termination_by l.length
decreasing_by
  change l₃.length < l.length
  omega

private def edges (N : Nat) (G : Rows) : List (Nat × Nat) :=
  (List.range N).flatMap fun x => (G x).map fun y => (x,y)

private theorem edges_mem {N x y : Nat} {G : Rows} :
    (x,y) ∈ edges N G ↔ x < N ∧ y ∈ G x := by
  rw [edges, List.mem_flatMap]
  constructor
  · rintro ⟨u,hu,he⟩
    obtain ⟨v,hv,e⟩ := List.mem_map.mp he
    change (u,v) = (x,y) at e
    injection e with ex ey
    subst u
    subst v
    exact ⟨List.mem_range.mp hu,hv⟩
  · rintro ⟨hx,hy⟩
    exact ⟨x,List.mem_range.mpr hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩

private theorem edges_nodup {N : Nat} {G : Rows} (h : Simple N G) :
    (edges N G).Nodup := by
  rw [edges, List.Nodup, List.pairwise_flatMap]
  constructor
  · intro x hx
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun hne e => hne (Prod.mk.inj e).2)
      (h.nodup x (List.mem_range.mp hx))
  · refine List.Pairwise.imp ?_ List.nodup_range
    intro x y hxy a ha b hb e
    obtain ⟨v,_,ev⟩ := List.mem_map.mp ha
    obtain ⟨w,_,ew⟩ := List.mem_map.mp hb
    exact hxy (Prod.mk.inj (ev.trans (e.trans ew.symm))).1

private theorem edges_len {N d : Nat} {G : Rows}
    (reg : ∀ x, x < N → (G x).length = d) : (edges N G).length = N*d := by
  rw [edges, List.length_flatMap]
  have eq := List.map_congr_left (l := List.range N)
    (f := fun x => ((G x).map fun y => (x,y)).length) (g := Function.const Nat d)
    (fun x hx => Eq.trans (List.length_map _) (reg x (List.mem_range.mp hx)))
  rw [eq, List.map_const, List.sum_replicate_nat, List.length_range]

/-- Rotate a directed edge to the next edge in its unique triangle. -/
private def rotate (G : Rows) (e : Nat × Nat) : Nat × Nat :=
  (e.2, ((G e.1).filter fun z => (G e.2).contains z).headD 0)

private theorem rotate_eq {N x y z : Nat} {G : Rows} (uniq : UniqueCommon N G)
    (hx : x < N) (hy : y < N) (hne : x ≠ y) (hzx : z ∈ G x) (hzy : z ∈ G y) :
    rotate G (x,y) = (y,z) := by
  let l := (G x).filter fun t => (G y).contains t
  have hz : z ∈ l := List.mem_filter.mpr ⟨hzx,List.contains_iff_mem.mpr hzy⟩
  have hw : l.headD 0 ∈ l := by
    cases he : l with
    | nil => exact False.elim (List.ne_nil_of_mem hz he)
    | cons w t => exact List.mem_cons.mpr (Or.inl rfl)
  obtain ⟨hwx,hwy⟩ := List.mem_filter.mp hw
  exact Prod.ext rfl (uniq x hx y hy hne _ hwx (List.contains_iff_mem.mp hwy) z hzx hzy)

/-- Every edge lies in one triangle. Counting oriented edges gives 3 ∣ N*d. -/
theorem tri_div {N d : Nat} {G : Rows} (h : Simple N G) (uniq : UniqueCommon N G)
    (reg : ∀ x, x < N → (G x).length = d)
    (com : ∀ x, x < N → ∀ y, y < N → x ≠ y → ∃ z, z ∈ G x ∧ z ∈ G y) :
    3 ∣ N*d := by
  rw [← edges_len reg]
  apply free_three (rotate G) _ (edges_nodup h)
  rintro ⟨x,y⟩ he
  obtain ⟨hx,hyx⟩ := edges_mem.mp he
  have hy := h.bound x hx y hyx
  have hxy : x ≠ y := fun e => h.loopless x hx (e.symm ▸ hyx)
  obtain ⟨z,hzx,hzy⟩ := com x hx y hy hxy
  have hz := h.bound x hx z hzx
  have hyz : y ≠ z := fun e => h.loopless y hy (e.symm ▸ hzy)
  have hzx' : z ≠ x := fun e => h.loopless x hx (e ▸ hzx)
  have r₁ := rotate_eq uniq hx hy hxy hzx hzy
  have r₂ := rotate_eq uniq hy hz hyz (h.symm x hx y hyx) (h.symm x hx z hzx)
  have r₃ := rotate_eq uniq hz hx hzx' (h.symm y hy z hzy) hyx
  rw [r₁, r₂, r₃]
  exact ⟨edges_mem.mpr ⟨hy,hzy⟩,fun e => hxy (Prod.mk.inj e).1.symm,rfl⟩

end E552.Gap
