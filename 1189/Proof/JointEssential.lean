import JointFree
noncomputable section
namespace E1189.Joint
open Finset Sharp Extra
open scoped Classical
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
variable {J : Type} [Fintype J] [DecidableEq J] {Q : J → Type} [∀ j, Fintype (Q j)]
  {m d R D : ℕ} {N : ℕ → ℕ} {b : Book (Prime m N) Q} {z : b.Frame N D}
namespace Plan
variable (c : Plan z d R)
variable (use : c.Label → Prop) (f : c.Label → c.World)

variable {x U A r : ℕ} {lo : Prime m N → ℕ}

def ceiling (i : ℕ) (p : Fin (N i)) :=
  if e : i < m then c.p ⟨⟨i,e⟩,p⟩ else 0

structure Bounds (x U A r : ℕ) (lo : Prime m N → ℕ) : Prop where
  par : b.Parameters D A R x U r
  room : Book.Room (Prime m N) D U z.G.card lo
  lim : Book.Frame.Limits z x R
  spare : ∀ i, 3*(lo i+Fintype.card (Point c.G)*R) ≤ 3*R+c.a i
  size : ∀ T ∈ z.sets, ∀ s : Book.Choices N, volume (fun j => c.ceiling j (s j)) T ≤ x

theorem essential (u : c.Bounds x U A r lo) (cov : c.Cover use f) : ∀ l, use l := by
  have many (i : Fin m) : 2 ≤ Fintype.card (c.G i) := by
    simpa only [G,Fintype.card_fin] using c.ag i
  have numG : Fintype.card c.Gates = ∏ i, (Fintype.card (c.G i) - 1) := by
    simp only [Gates,G,Fintype.card_fin]
  have size : (c.gb use f).card ≤ ∏ i, (Fintype.card (c.G i) - 1) :=
    card_image_le.trans ((card_le_univ _).trans numG.le)
  have wide := wide_of_stock c.zero z.sets (c.block use f) (c.banned use f) lo (c.dest f)
    (c.rest use) (fun i p => u.spare ⟨i,p⟩) (c.witness use f)

  have sz : ∀ T ∈ z.sets, ∀ s : Book.Choices N,
      volume (fun j => Extra.ceiling (c.block use f) j (s j)) T ≤ x := by
    have e : Extra.ceiling (c.block use f) = c.ceiling := by
      funext j p
      by_cases h : j < m
      · rw [Extra.ceiling,ceiling,dif_pos h,dif_pos h]
        exact Fintype.card_fin _
      rw [Extra.ceiling,ceiling,dif_neg h,dif_neg h]
    rw [e]
    exact u.size
  obtain ⟨ga,ls,large,exts,labels⟩ := Extra.inversion (W:=c.Y) (c.block use f)
    (c.banned use f) (c.gb use f) (c.system use f) (fun l => (c.assign f l).md)
    (c.alive use) (fun l => (c.assign f l).lg) z u.par u.room many size wide
    (c.residual use f cov) c.full c.std sz u.lim c.zero (c.dest f) (c.rest use) (c.witness use f)
  have mm (j : J) (q : Q j) :
      Fintype.card (c.hm use f j) = Fintype.card (Q j) ∧ ¬ (c.mediumRows use f ⟨j,q⟩).lost := by
    obtain ⟨l,hl,hj,rfl⟩ := c.part j q
    obtain ⟨e,s,_,one⟩ := (labels l hl).2 j hj
    refine ⟨e,fun miss => ?_⟩
    have two := ((c.mediumRows use f ⟨j,b.pick l j⟩).medium s.val).2 miss
    exact absurd one (ne_of_gt two)

  rintro (l|l|l|l|l|l|l)
  · exact (mem_filter.mp ((exactly (c.kept use c.gt) (fun i => (f (c.gt i)).gate)
      (numG.trans ga.symm).le).1 l)).2
  · exact (mem_filter.mp ((slots_live (c.gl use l.1) (c.vl f l.1) _
      (c.slnum l.1) (ls l.1).le).1 l.2)).2
  · obtain ⟨q⟩ := Fintype.card_pos_iff.mp (c.qp l.1)
    exact (mem_filter.mp ((slots_live (c.gm use l.1) (c.vm f l.1) _
      (c.smnum l.1) (mm l.1 q).1.le).1 l.2)).2
  · exact (c.big l.1).needed _ _ _ _ _ (large l.1.1 l.1.2) l.2
  · exact (c.mid l.1).needed _ _ _ _ _ (mm l.1.1 l.1.2).2 l.2
  · exact (mem_filter.mp (exts l)).2
  exact (mem_filter.mp (labels l.val l.property).1).2.choose_spec

#print axioms essential
end Plan
end E1189.Joint
