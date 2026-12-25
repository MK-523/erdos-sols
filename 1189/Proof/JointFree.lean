import JointAssign
import JointExtraCount
noncomputable section
namespace E1189.Joint
open Finset Sharp Extra
open scoped Classical
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false
variable {J : Type} [Fintype J] [DecidableEq J] {Q : J → Type} [∀ j, Fintype (Q j)]
  {m d R D : ℕ} {N : ℕ → ℕ} {b : Book (Prime m N) Q} {z : b.Frame N D}
namespace Plan
variable (c : Plan z d R)
variable (use : c.Label → Prop) (f : c.Label → c.World)

theorem witness : ∀ g i p, ∃ hit : c.Extras → (c.block use f i).W p,
    ∀ y ∈ c.banned use f g i p, ∃ l ∈ c.rest use, c.dest f l = g ∧
      position c.zero z.sets l = ⟨i.val,p⟩ ∧ hit l = y := by
  intro g i p
  refine ⟨fun l => (f (c.ex l)).lg ⟨i,p⟩,?_⟩
  intro y hy
  obtain ⟨l,hl,e⟩ := mem_image.mp hy
  obtain ⟨u,v,w⟩ := mem_filter.mp hl
  exact ⟨l,u,v,congrArg (fun t : Prime m N => (⟨t.1.val,t.2⟩ : Axis N)) w,e⟩


theorem unslot {T V : Type} [Fintype V] [DecidableEq V]
    (A : Finset T) (g : T → V) (i : T) (v : ↥(slots A g)) (hi : i ∈ A)
    (hv : v.val = g i) : False :=
  (mem_sdiff.mp v.property).2 (mem_image.mpr ⟨i,hi,hv.symm⟩)


theorem noextra {K V : Type} {Z : K → Type} [Fintype V] {a r : ℕ}
    (a₁ : SharpTrigger.Data K V Z a r) (t : ∀ d, Z d) (E : Finset V) (v : V)
    (h : v ∈ a₁.free t E) : v ∉ E := fun m => (mem_sdiff.mp h).2 (mem_union_right _ m)

theorem setAt (l : ↥b.labels) : c.assign f l.val = f (c.cr l) := by
  unfold assign
  rw [dif_pos l.property]

theorem residual (cov : c.Cover use f) :
    Extra.Covered (W:=c.Y) (c.block use f) (c.banned use f) (c.gb use f) b (c.system use f)
      (fun l => (c.assign f l).md) (c.alive use) (fun l => (c.assign f l).lg) := by
  intro s g hg y hy w hw
  let v : c.World := ⟨g,fun i => (s i).val,fun j => (y j).1.val,w,fun i => (y i.1).2 i.2⟩
  obtain ⟨l,u,h⟩ := cov v
  rcases l with l|l|l|l|l|l|l
  · exact (hg (mem_image.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,u⟩,Eq.symm h⟩)).elim
  · exact (unslot (c.gl use l.1) (c.vl f l.1) l.2 (s l.1)
      (mem_filter.mpr ⟨mem_univ _,u⟩) h).elim
  · exact (unslot (c.gm use l.1) (c.vm f l.1) l.2 (y l.1).1
      (mem_filter.mpr ⟨mem_univ _,u⟩) h).elim
  · exact ((c.big l.1).misses (fun t => use (c.bg ⟨l.1,t⟩))
      (fun t => (f (c.bg ⟨l.1,t⟩)).lg l.1) (fun t => (f (c.bg ⟨l.1,t⟩)).val l.1.1)
      (Nat.lt_trans Nat.zero_lt_one (c.ap l.1)) (c.origin.val l.1.1) (v.val l.1.1) (w l.1) (c.banned use f g l.1.1 l.1.2)
      (hw l.1) l.2 u h.1 h.2).elim
  · exact ((c.mid l.1).misses (fun t => use (c.mi ⟨l.1,t⟩))
      (fun t => (f (c.mi ⟨l.1,t⟩)).md l.1) (fun t => (f (c.mi ⟨l.1,t⟩)).ms l.1.1)
      (Nat.lt_trans Nat.zero_lt_one (c.aq l.1)) (c.origin.ms l.1.1) (v.ms l.1.1) (v.md l.1) ∅
      (hy l.1.1 l.1.2) l.2 u h.1 h.2).elim
  · have off := hw (c.ep l)
    change w (c.ep l) ∈ (c.largeRows use f (c.ep l)).free _ _ at off
    have no := noextra (c.largeRows use f (c.ep l)) _ _ _ off
    exact (no (mem_image.mpr ⟨l,mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,u⟩,h.1.symm,rfl⟩,h.2.symm⟩)).elim
  refine ⟨l.val,l.property,mem_filter.mpr ⟨l.property,l.property,u⟩,?_,?_⟩
  · intro j hj
    simp only [c.setAt f l]
    exact h.2 j hj
  intro i hi
  simp only [c.setAt f l]
  exact h.1 i hi

#print axioms witness
#print axioms residual
end Plan
end E1189.Joint
