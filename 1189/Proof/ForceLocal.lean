import ForceBase

/-!
# Local gate rigidity
A full gate makes the correspondence between surviving selectors and
primes bijective. In particular no prime can appear at a second gate value.
-/
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
namespace E1189.Force
open Finset
variable {ι P : Type} {α : ι → Type} {S W V : Type}
variable [Fintype ι] [DecidableEq ι] [Fintype P] [DecidableEq P] [∀ i, Fintype (α i)]
variable {g : Grid ι P α S W V}


@[simp] theorem inFiber {i : ι} {p : P} :
    p ∈ fiber g i ↔ g.group p = i := by simp [fiber]

theorem sel_nonempty (h : Valid g) (i : ι) : (g.sel i).Nonempty :=
  card_pos.mp ((card_pos.mpr (h.nonempty i)).trans_le (h.slower i))

/-- Fullness implies a bijection with the fiber. -/
theorem match_fiber (h : Valid g) {i : ι} {a : α i} (ha : full g i a) :
    (g.sel i).card = (fiber g i).card ∧
    (∀ p, g.group p = i → ∃ s ∈ g.sel i, g.eligible i p a s) ∧
    (∀ s p q, g.group p = i → g.group q = i →
      g.eligible i p a s → g.eligible i q a s → p = q) := by
  classical
  let f (s : ↥(g.sel i)) := Classical.choose (ha s.1 s.2)
  have hf (s : ↥(g.sel i)) : g.group (f s) = i ∧ g.eligible i (f s) a s :=
    Classical.choose_spec (ha s.1 s.2)
  have inj : Function.Injective f := by
    intro s t he
    have ht := (hf t).2
    rw [← he] at ht
    exact Subtype.ext (h.unique i (f s) (hf s).1 _ _ _ _ (hf s).2 ht).2
  have size : ((g.sel i).attach.image f).card = (g.sel i).card := by
    rw [card_image_of_injective _ inj, card_attach]
  have sub : (g.sel i).attach.image f ⊆ fiber g i := by
    intro p hp
    obtain ⟨s,_,rfl⟩ := mem_image.mp hp
    exact inFiber.mpr (hf s).1
  have eq := eq_of_subset_of_card_le sub ((h.slower i).trans size.ge)
  have rep (p : P) (hp : g.group p = i) : ∃ s : ↥(g.sel i), f s = p := by
    have hx : p ∈ (g.sel i).attach.image f := eq.symm ▸ inFiber.mpr hp
    obtain ⟨s,_,hs⟩ := mem_image.mp hx
    exact ⟨s,hs⟩
  refine ⟨size.symm.trans (congrArg card eq), ?_, ?_⟩
  · intro p hp
    obtain ⟨s,rfl⟩ := rep p hp
    exact ⟨s,s.2,(hf s).2⟩
  · intro s p q hp hq ep eq'
    obtain ⟨x,rfl⟩ := rep p hp
    obtain ⟨y,rfl⟩ := rep q hq
    have hx := (h.unique i (f x) hp _ _ _ _ (hf x).2 ep).2
    have hy := (h.unique i (f y) hq _ _ _ _ (hf y).2 eq').2
    exact congrArg f (Subtype.ext (hx.trans hy.symm))

theorem eligible_full (h : Valid g) {i : ι} {a b : α i} {p : P} {s : S}
    (ha : full g i a) (hp : g.group p = i) (he : g.eligible i p b s) : b = a := by
  obtain ⟨t,_,ht⟩ := (match_fiber h ha).2.1 p hp
  exact (h.unique i p hp _ _ _ _ he ht).1

theorem full_unique (h : Valid g) (i : ι) (a b : α i)
    (ha : full g i a) (hb : full g i b) : a = b := by
  obtain ⟨s,hs⟩ := sel_nonempty h i
  obtain ⟨p,hp,ep⟩ := ha s hs
  exact eligible_full h hb hp ep

/-- The local form of activity at a known group. -/
theorem atGroup {w : ∀ i, α i} {s : ι → S} {p : P} {i : ι}
    (hp : g.group p = i) :
    active g w s p ↔ g.eligible i p (w i) (s i) := by
  subst i
  rfl

/-- At missed gate patterns we may pick one selector per group avoiding
all eligible primes except in groups whose gate value is full. -/
theorem select (h : Valid g) (w : ∀ i, α i) :
    ∃ s : ι → S, (∀ i, s i ∈ g.sel i) ∧
      ∀ p, active g w s p → full g (g.group p) (w (g.group p)) := by
  classical
  have one (i : ι) :
      ∃ t ∈ g.sel i, ∀ p, g.group p = i → g.eligible i p (w i) t → full g i (w i) := by
    by_cases hf : full g i (w i)
    · obtain ⟨s,hs⟩ := sel_nonempty h i
      exact ⟨s,hs,fun _ _ _ => hf⟩
    · by_contra no
      apply hf
      intro s hs
      by_contra hn
      exact no ⟨s,hs,fun p hp ep => (hn ⟨p,hp,ep⟩).elim⟩
  exact ⟨fun i => Classical.choose (one i), fun i => (Classical.choose_spec (one i)).1,
    fun p hp => (Classical.choose_spec (one (g.group p))).2 p rfl hp⟩

end E1189.Force

