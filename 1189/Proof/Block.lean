import Edges
/-! # From coverage of the full grid to forbidden pairs on surviving values -/
noncomputable section
namespace E1189.Construct.Data
open Finset
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
variable {I P Q : Type} [Fintype I] [Fintype P] [Fintype Q]
  [DecidableEq I] [DecidableEq Q] [LinearOrder P] {d : Data I P Q}

namespace Against
variable (a : d.Against)

def mkGrid (w : d.Gate) (s : ∀ i, d.Sel i) (o : a.Outcome)
    (f : ∀ p, Fin (d.p p)) : d.Grid
  | .inl i => w i
  | .inr (.inl (i,j)) => s i j
  | .inr (.inr (.inl b)) => (o b).val
  | .inr (.inr (.inr p)) => f p

theorem projector (w : d.Gate) (s : ∀ i, d.Sel i) (o : a.Outcome)
    (f : ∀ p, Fin (d.p p)) (p : P) (j : Option (Fin 20)) :
    (a.mkGrid w s o f (d.trigIx p j)).val =
    localVal (d:=d) (i:=d.group p) (w (d.group p)) (unpack (d:=d) (i:=d.group p) (s (d.group p))) j := by
  cases j <;> rfl

theorem blocked (covers : a.Covers) (w : d.Gate) (hw : w ∈ a.missed)
    (s : I → Vector) (hs : ∀ i, s i ∈ a.sel i) (o : a.Outcome) :
    ¬∃ f, E1189.Gate.Avoids (a.dom w s o) a.edges univ f := by
  rintro ⟨f,hf,hpairs⟩
  have doms (p : P) := mem_sdiff.mp (hf p (mem_univ p))
  let big (p : P) : Fin (d.p p) := ⟨f p,mem_range.mp (doms p).1⟩
  choose u hu ue using fun i => mem_image.mp (hs i)
  let x := a.mkGrid w u o big
  obtain ⟨l,hl,h⟩ := covers x
  rcases l with z|⟨i,v⟩|⟨b,v⟩|⟨p,v⟩|⟨p,v⟩|⟨p,b,v⟩|⟨⟨⟨p,q⟩,hp,hg⟩,v⟩
  · apply (mem_sdiff.mp hw).2
    refine mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,hl⟩,?_⟩
    funext i
    exact (h (d.gateIx i) (mem_image.mpr ⟨i,mem_univ _,rfl⟩)).symm
  · apply (mem_sdiff.mp (hu i)).2
    refine mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hl⟩,?_⟩
    funext j
    exact (h (d.selIx i j) (mem_image.mpr ⟨j,mem_univ _,rfl⟩)).symm
  · apply (mem_sdiff.mp (o b).property).2
    exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hl⟩,
      (h (d.medIx b) (mem_singleton_self _)).symm⟩
  · apply (doms p).2
    apply mem_union_left
    apply mem_union_left
    exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hl⟩,
      congrArg Fin.val (h (d.bigIx p) (mem_singleton_self _)).symm⟩
  · apply (doms p).2
    apply mem_union_left
    apply mem_union_right
    refine mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hl⟩,?_⟩,
      congrArg Fin.val (h (d.bigIx p) (mem_insert_self _ _)).symm⟩
    unfold matchTrig
    rw [← ue (d.group p), ← projector a w u o big p (d.axis p v)]
    exact congrArg Fin.val (h (d.trigIx p (d.axis p v)) (mem_insert_of_mem (mem_singleton_self _))).symm
  · apply (doms p).2
    apply mem_union_right
    refine mem_biUnion.mpr ⟨b,mem_univ _,?_⟩
    exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hl⟩,
      (h (d.medIx b) (mem_insert_of_mem (mem_singleton_self _))).symm⟩,
      congrArg Fin.val (h (d.bigIx p) (mem_insert_self _ _)).symm⟩
  · apply hpairs p (mem_univ _) q (mem_univ _) hp.ne
    rw [edges,if_pos hp,forwardEdges,dif_pos ⟨hp,hg⟩]
    exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hl⟩,
      Prod.ext (congrArg Fin.val (h (d.bigIx p) (mem_insert_self _ _)).symm)
        (congrArg Fin.val (h (d.bigIx q) (mem_insert_of_mem (mem_singleton_self _))).symm)⟩

#print axioms blocked
end Against
end E1189.Construct.Data
