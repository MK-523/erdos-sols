import JointPlanForwardAssign

/-! # Forward covering by the typed plan -/
noncomputable section
namespace E1189.Joint.Plan
open Finset Sharp Extra
open scoped Classical
set_option maxHeartbeats 3800000
set_option linter.unusedSectionVars false

variable {J : Type} {Q : J → Type} [∀ j, Fintype (Q j)]
  {m d R D : ℕ} {N : ℕ → ℕ} {b : Book (Prime m N) Q} {z : b.Frame N D}
  (c : Plan z d R)

variable (ex : ∀ l : c.Extras, c.X (c.ep l)) (cross : ℕ → ∀ i, c.X i)
  (w : c.World) (miss : ∀ l, ¬ c.Hit w (c.intended ex cross l) l)

include miss in
theorem remaining_large (s : Book.Choices N)
    (pick : ∀ i : Fin m, w.ls i = c.largeOrder i (.inl (s i.val))) :
    ∀ p ∈ (active c.zero w.gate).image (z.sel s), ∃ r, w.lg p = c.keep p r := by
  intro p hp
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
  have bound := mem_range.mp (sub_active c.zero w.gate hj)
  rw [c.std s j bound]
  let i : Fin m := ⟨j,bound⟩
  let p : Prime m N := ⟨i,s j⟩
  have g : w.gate i = c.zero i := (mem_active c.zero w.gate i).mp hj
  rcases (c.big p).partition (w.lg p) with h|h
  · obtain ⟨r,e⟩ := h
    exact ⟨r,e.symm⟩
  obtain ⟨l,e⟩ := h
  apply False.elim (miss (.inr (.inr (.inr (.inl ⟨p,l⟩)))) _)
  simp only [Hit,intended,World.val,Function.update_self]
  refine ⟨e.symm,?_⟩
  intro t _
  change c.pair i (w.ls i) (w.gate i) t =
    c.pair i (c.largeOrder i (.inl (s i.val))) (c.zero i) t
  rw [g,pick]

include miss in
theorem remaining_medium (q : ∀ j, Q j)
    (pick : ∀ j, w.ms j = c.mediumOrder j (.inl (q j))) :
    ∀ j, w.md ⟨j,q j⟩ = c.one ⟨j,q j⟩ := by
  intro j
  let p : Sigma Q := ⟨j,q j⟩
  rcases (c.mid p).partition (w.md p) with h|h
  · obtain ⟨t,e⟩ := h
    rw [Subsingleton.elim t 0] at e
    exact e.symm
  obtain ⟨l,e⟩ := h
  apply False.elim (miss (.inr (.inr (.inr (.inr (.inl ⟨p,l⟩))))) _)
  simp only [Hit,intended,Function.update_self]
  exact ⟨e.symm,fun t _ => congrFun (pick j) t⟩

theorem forward (rp : 0 < R) (lim : z.sets.card ≤ R) (complete : Forward.Complete z R) :
    ∃ f, c.Cover (fun _ => True) f := by
  obtain ⟨ex,cross,cover⟩ := Forward.cover_values z c.zero c.keep c.one rp lim complete c.std
  refine ⟨c.intended ex cross,?_⟩
  intro w
  by_contra failure
  have miss : ∀ l, ¬ c.Hit w (c.intended ex cross l) l := fun l hit => failure ⟨l,trivial,hit⟩
  let v : Vectors c.zero := ⟨w.gate,c.open_gate ex cross w miss⟩
  obtain ⟨s,large⟩ := c.large_slots ex cross w miss
  obtain ⟨q,medium⟩ := c.medium_slots ex cross w miss
  rcases cover v s q w.lg w.md (c.remaining_large ex cross w miss s large)
    (c.remaining_medium ex cross w miss q medium) with h|h
  · obtain ⟨l,assigned,hit⟩ := h
    apply miss (.inr (.inr (.inr (.inr (.inr (.inl l))))))
    simp only [Hit,intended]
    exact ⟨congrArg Subtype.val assigned.symm,
      hit.trans (Function.update_self (c.ep l) (ex l) c.origin.lg).symm⟩
  obtain ⟨l,hl,largeHit,mediumHit⟩ := h
  apply miss (.inr (.inr (.inr (.inr (.inr (.inr ⟨l,hl⟩))))))
  exact ⟨largeHit,fun j hj => mediumHit _ (mem_image_of_mem _ hj)⟩

#print axioms remaining_large
#print axioms remaining_medium
#print axioms forward
end E1189.Joint.Plan
