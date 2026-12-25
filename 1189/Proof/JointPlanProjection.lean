import JointPlanAxis

/-! # Recovering the large and medium primes in any row -/
noncomputable section
namespace E1189.Joint.Plan
open Finset Sharp Extra
open scoped Classical
set_option maxHeartbeats 3800000
set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false
variable {J : Type} [Fintype J] [DecidableEq J] {Q : J → Type} [∀ j, Fintype (Q j)]
  {m d R D : ℕ} {N : ℕ → ℕ} {b : Book (Prime m N) Q} {z : b.Frame N D}
  (c : Plan z d R)

include z in
theorem cr_two (l : ↥b.labels) : 2 ≤ (b.lg l.val).card :=
  (z.size _ (z.shape _ l.property)).1.trans card_image_le

theorem axes_nonempty (hm : 2 ≤ m) (hd : 1 ≤ d) (l : c.Label) : (c.axes l).Nonempty := by
  rcases l with g|l|l|l|l|l|l
  · exact ⟨c.cg ⟨0,by omega⟩,mem_image_of_mem _ (mem_univ _)⟩
  · exact ⟨c.cl l.1 ⟨0,hd⟩,mem_image_of_mem _ (mem_univ _)⟩
  · exact ⟨c.cm l.1 ⟨0,hd⟩,mem_image_of_mem _ (mem_univ _)⟩
  · exact ⟨_,mem_insert_self _ _⟩
  · exact ⟨_,mem_insert_self _ _⟩
  · exact ⟨_,mem_insert_self _ _⟩
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) (cr_two (z:=z) l))
  exact ⟨c.cp p,mem_union_left _ (mem_image_of_mem _ hp)⟩

def largeSet (s : Finset c.Coord) := univ.filter (fun p => c.cp p ∈ s)
def medSet (s : Finset c.Coord) := univ.filter (fun q => c.cq q ∈ s)
def allGates (s : Finset c.Coord) := ∀ i, c.cg i ∈ s

@[simp] theorem cd_ne_cp (i : Fin m) (t : Option (Fin d)) (p : Prime m N) :
    c.cd i t ≠ c.cp p := by cases t <;> simp [cd,cp,cg,cl]

@[simp] theorem cd_ne_cq (i : Fin m) (t : Option (Fin d)) (q : Sigma Q) :
    c.cd i t ≠ c.cq q := by cases t <;> simp [cd,cq,cg,cl]

theorem no_all (hm : 2 ≤ m) (p : Prime m N) (l : (c.big p).Label) :
    ¬ c.allGates (c.axes (c.bg ⟨p,l⟩)) := by
  obtain ⟨j,hj⟩ := Fintype.exists_ne_of_one_lt_card
    (show 1 < Fintype.card (Fin m) by rw [Fintype.card_fin]; exact hm) p.1
  intro all
  rcases mem_insert.mp (all j) with e|e
  · cases e
  obtain ⟨t,_,eq⟩ := mem_image.mp e
  cases t with
  | none => exact hj (Sum.inl.inj eq).symm
  | some => cases eq

@[simp] theorem largeSet_gt (l : c.Gates) : c.largeSet (c.axes (c.gt l)) = ∅ := by
  ext p
  simp [largeSet,axes,gt,cg,cl,cm,cp,cq]

@[simp] theorem medSet_gt (l : c.Gates) : c.medSet (c.axes (c.gt l)) = ∅ := by
  ext p
  simp [medSet,axes,gt,cg,cl,cm,cp,cq]

@[simp] theorem largeSet_sl (l : Σ i, c.LS i) : c.largeSet (c.axes (c.sl l)) = ∅ := by
  ext p
  simp [largeSet,axes,sl,cg,cl,cm,cp,cq]

@[simp] theorem medSet_sl (l : Σ i, c.LS i) : c.medSet (c.axes (c.sl l)) = ∅ := by
  ext p
  simp [medSet,axes,sl,cg,cl,cm,cp,cq]

@[simp] theorem largeSet_sm (l : Σ j, c.MS j) : c.largeSet (c.axes (c.sm l)) = ∅ := by
  ext p
  simp [largeSet,axes,sm,cg,cl,cm,cp,cq]

@[simp] theorem medSet_sm (l : Σ j, c.MS j) : c.medSet (c.axes (c.sm l)) = ∅ := by
  ext p
  simp [medSet,axes,sm,cg,cl,cm,cp,cq]

@[simp] theorem largeSet_bg (l : Σ i, (c.big i).Label) : c.largeSet (c.axes (c.bg l)) = {l.1} := by
  ext p
  simp [largeSet,axes,bg,cg,cl,cm,cp,cq]

@[simp] theorem medSet_bg (l : Σ i, (c.big i).Label) : c.medSet (c.axes (c.bg l)) = ∅ := by
  ext p
  simp [medSet,axes,bg,cg,cl,cm,cp,cq]

@[simp] theorem largeSet_mi (l : Σ i, (c.mid i).Label) : c.largeSet (c.axes (c.mi l)) = ∅ := by
  ext p
  simp [largeSet,axes,mi,cg,cl,cm,cp,cq]

@[simp] theorem medSet_mi (l : Σ i, (c.mid i).Label) : c.medSet (c.axes (c.mi l)) = {l.1} := by
  ext p
  simp [medSet,axes,mi,cg,cl,cm,cp,cq]

@[simp] theorem largeSet_ex (l : c.Extras) : c.largeSet (c.axes (c.ex l)) = {c.ep l} := by
  ext p
  simp [largeSet,axes,ex,cg,cl,cm,cp,cq]

@[simp] theorem medSet_ex (l : c.Extras) : c.medSet (c.axes (c.ex l)) = ∅ := by
  ext p
  simp [medSet,axes,ex,cg,cl,cm,cp,cq]

@[simp] theorem largeSet_cr (l : ↥b.labels) : c.largeSet (c.axes (c.cr l)) = b.lg l.val := by
  ext p
  simp [largeSet,axes,cr,cg,cl,cm,cp,cq]

@[simp] theorem medSet_cr (l : ↥b.labels) : c.medSet (c.axes (c.cr l)) = b.medium l.val := by
  ext p
  simp [medSet,axes,cr,cg,cl,cm,cp,cq]

#print axioms cr_two
#print axioms axes_nonempty
#print axioms no_all
end E1189.Joint.Plan
