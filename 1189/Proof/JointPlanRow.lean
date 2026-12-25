import JointPlanProjection

/-! # Distinguishing rows using the set of coordinates -/
noncomputable section
namespace E1189.Joint.Plan
open Finset Sharp Extra
open scoped Classical
set_option maxHeartbeats 3800000
set_option linter.unusedSectionVars false

variable {J : Type} [Fintype J] [DecidableEq J] {Q : J → Type} [∀ j, Fintype (Q j)]
  {m d R D : ℕ} {N : ℕ → ℕ} {b : Book (Prime m N) Q} {z : b.Frame N D}
  (c : Plan z d R)

abbrev Row (_ : Plan z d R) := Unit ⊕ Fin m ⊕ J ⊕ Prime m N ⊕ Sigma Q ⊕ Prime m N ⊕
  (Finset (Prime m N) × Finset (Sigma Q))

abbrev gateRow : c.Row := .inl ()
abbrev largeSlot (i : Fin m) : c.Row := .inr (.inl i)
abbrev medSlot (j : J) : c.Row := .inr (.inr (.inl j))
abbrev largeRow (p : Prime m N) : c.Row := .inr (.inr (.inr (.inl p)))
abbrev medRow (q : Sigma Q) : c.Row := .inr (.inr (.inr (.inr (.inl q))))
abbrev extraRow (p : Prime m N) : c.Row := .inr (.inr (.inr (.inr (.inr (.inl p)))))
abbrev crossRow (s : Finset (Prime m N)) (t : Finset (Sigma Q)) : c.Row :=
  .inr (.inr (.inr (.inr (.inr (.inr (s,t))))))

def row : c.Label → c.Row
  | .inl _ => c.gateRow
  | .inr (.inl l) => c.largeSlot l.1
  | .inr (.inr (.inl l)) => c.medSlot l.1
  | .inr (.inr (.inr (.inl l))) => c.largeRow l.1
  | .inr (.inr (.inr (.inr (.inl l)))) => c.medRow l.1
  | .inr (.inr (.inr (.inr (.inr (.inl l))))) => c.extraRow (c.ep l)
  | .inr (.inr (.inr (.inr (.inr (.inr l))))) => c.crossRow (b.lg l.val) (b.medium l.val)

def read (t : Fin d) (s : Finset c.Coord) : c.Row :=
  if 2 ≤ (c.largeSet s).card then c.crossRow (c.largeSet s) (c.medSet s)
  else if h : (c.largeSet s).Nonempty then
    if c.allGates s then c.extraRow h.choose else c.largeRow h.choose
  else if h : (c.medSet s).Nonempty then c.medRow h.choose
  else if h : ∃ i, c.cl i t ∈ s then c.largeSlot h.choose
  else if h : ∃ j, c.cm j t ∈ s then c.medSlot h.choose
  else c.gateRow

theorem chosen {A : Type} (i : A) (h : ({i} : Finset A).Nonempty) : h.choose = i :=
  mem_singleton.mp h.choose_spec

theorem read_axes (hm : 2 ≤ m) (t : Fin d) (l : c.Label) :
    c.read t (c.axes l) = c.row l := by
  rcases l with g|l|l|l|l|l|l
  · have h : ¬∃ i, c.cl i t ∈ c.axes (c.gt g) := by simp [axes,cl,cg]
    have k : ¬∃ j, c.cm j t ∈ c.axes (c.gt g) := by simp [axes,cm,cg]
    change c.read t (c.axes (c.gt g)) = _
    simp only [read, largeSet_gt,medSet_gt,card_empty, show ¬2 ≤ 0 by decide,
      if_false,Finset.not_nonempty_empty,dif_neg h,dif_neg k]
    rfl
  · have h : ∃ i, c.cl i t ∈ c.axes (c.sl l) := ⟨l.1,mem_image_of_mem _ (mem_univ _)⟩
    have e : h.choose = l.1 := by
      simp [axes,cl,eq_comm]
    change c.read t (c.axes (c.sl l)) = _
    rw [read,largeSet_sl,medSet_sl,if_neg (by simp),dif_neg Finset.not_nonempty_empty,
      dif_neg Finset.not_nonempty_empty,dif_pos h,e]
    rfl
  · have n : ¬∃ i, c.cl i t ∈ c.axes (c.sm l) := by simp [axes,cl,cm]
    have h : ∃ j, c.cm j t ∈ c.axes (c.sm l) := ⟨l.1,mem_image_of_mem _ (mem_univ _)⟩
    have e : h.choose = l.1 := by
      simp [axes,cm,eq_comm]
    change c.read t (c.axes (c.sm l)) = _
    rw [read,largeSet_sm,medSet_sm,if_neg (by simp),dif_neg Finset.not_nonempty_empty,
      dif_neg Finset.not_nonempty_empty,dif_neg n,dif_pos h,e]
    rfl
  · change c.read t (c.axes (c.bg l)) = _
    rw [read,largeSet_bg,if_neg (by simp),dif_pos (singleton_nonempty _),
      if_neg (c.no_all hm l.1 l.2),chosen]
    rfl
  · change c.read t (c.axes (c.mi l)) = _
    rw [read,largeSet_mi,medSet_mi,if_neg (by simp),dif_neg Finset.not_nonempty_empty,
      dif_pos (singleton_nonempty _),chosen]
    rfl
  · change c.read t (c.axes (c.ex l)) = _
    have h : c.allGates (c.axes (c.ex l)) := fun _ =>
      mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
    rw [read,largeSet_ex,if_neg (by simp),dif_pos (singleton_nonempty _),if_pos h,chosen]
    rfl
  change c.read t (c.axes (c.cr l)) = _
  rw [read,largeSet_cr,medSet_cr,if_pos (cr_two (z:=z) l)]
  rfl

theorem same_row (hm : 2 ≤ m) (hd : 1 ≤ d) {l t : c.Label} (eq : c.axes l = c.axes t) :
    c.row l = c.row t := by
  rw [←c.read_axes hm ⟨0,hd⟩ l,eq,c.read_axes hm]

#print axioms same_row
end E1189.Joint.Plan

