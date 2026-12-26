import Erdos778.Local
import Erdos778.Combine

/-! # Building a four-clique while blocking five-cliques on split boards -/
namespace Erdos778.Local
open Finset Replay

def covers (b : Cells) (q u v : Task) : Bool :=
  (q.make.all fun t =>
    (chooseVertices 11 4 (List.finRange 11)).any fun S =>
      decide (S.card = 4 ∧ cliqueEdges S ⊆ b ∪ t)) &&
  (cliqueTargets 11 5).all fun T =>
    decide (¬Disjoint T b) ||
      (q.stop ++ u.stop ++ v.stop).any (fun d => decide (d ⊆ T))

def Both (r b : Cells) :=
  Force (remaining r b).card true (remaining r b)
    (fun B R => 4 ≤ score (b ∪ B) ∧ score (r ∪ R) ≤ 4)

theorem finish {r b B R : Cells} {q u v : Task}
    (hd : Disjoint r b) (hc : covers b q u v = true)
    (part : B ∪ R = remaining r b) (apart : Disjoint B R)
    (hq : wins q B = true) (hu : wins u B = true) (hv : wins v B = true) :
    4 ≤ score (b ∪ B) ∧ score (r ∪ R) ≤ 4 := by
  simp only [wins,covers,Bool.and_eq_true,Bool.or_eq_true,List.any_eq_true,
    List.all_eq_true,decide_eq_true_eq] at hc hq hu hv
  have sep : Disjoint (r ∪ R) (b ∪ B) := by
    have gap : Disjoint (B ∪ R) (r ∪ b) := by rw [part]; exact disjoint_sdiff.symm
    obtain ⟨x,y⟩ := disjoint_union_left.mp gap
    exact disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨hd,(disjoint_union_right.mp x).1.symm⟩,
        disjoint_union_right.mpr ⟨(disjoint_union_right.mp y).2,apart.symm⟩⟩
  constructor
  · obtain ⟨t,ht,hsub⟩ := hq.1
    obtain ⟨S,_,h4,hs⟩ := hc.1 t ht
    rw [← h4]
    exact blue_lower (hs.trans (union_subset_union (Subset.refl b) hsub))
  apply score_of_blocked_targets (cliqueTargets_cover 11 5)
  intro T ht hsub
  have h := sep.mono_left hsub
  rcases hc.2 T ht with hit | ⟨d,hmem,hdt⟩
  · exact hit (h.mono_right subset_union_left)
  have miss : Disjoint d B := h.mono hdt subset_union_right
  simp only [List.mem_append] at hmem
  rcases hmem with (hm | hm) | hm
  · exact hq.2 d hm miss
  · exact hu.2 d hm miss
  · exact hv.2 d hm miss

theorem assemble_turn {turn : Bool} {r b S T V : Cells} {q u v : Task}
    (hd : Disjoint r b) (hc : covers b q u v = true)
    (dst : Disjoint S T) (dsv : Disjoint (S ∪ T) V)
    (eq : S ∪ T ∪ V = remaining r b)
    (one : Force S.card turn S (goal q))
    (two : Force T.card false T (goal u))
    (three : Force V.card false V (goal v)) :
    Force (remaining r b).card turn (remaining r b)
      (fun B R => 4 ≤ score (b ∪ B) ∧ score (r ∪ R) ≤ 4) := by
  have h := combine one two dst (fav q) (fav u)
  have g := combine h three dsv (by
    intro a b' c d sub _ hab
    exact ⟨wins_mono hab.1 (inter_subset_inter sub (Subset.refl S)),
      wins_mono hab.2 (inter_subset_inter sub (Subset.refl T))⟩) (fav v)
  rw [eq] at g
  refine adapt rfl ?_ g
  intro B R part apart ok
  exact finish hd hc part apart
    (wins_mono ok.1.1 (inter_subset_left.trans inter_subset_left))
    (wins_mono ok.1.2 (inter_subset_left.trans inter_subset_left))
    (wins_mono ok.2 inter_subset_left)

theorem assemble {r b S T V : Cells} {q u v : Task}
    (hd : Disjoint r b) (hc : covers b q u v = true)
    (dst : Disjoint S T) (dsv : Disjoint (S ∪ T) V)
    (eq : S ∪ T ∪ V = remaining r b)
    (one : Force S.card true S (goal q))
    (two : Force T.card false T (goal u))
    (three : Force V.card false V (goal v)) : Both r b := by
  exact assemble_turn hd hc dst dsv eq one two three

end Erdos778.Local
