import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! # A shared pivotal edge for two disjoint graphs -/
namespace Erdos778
open Finset SimpleGraph
noncomputable section

abbrev graphOf {n : ℕ} (s : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (s : Set (Sym2 (Fin n)))

abbrev score {n : ℕ} (s : Finset (Sym2 (Fin n))) := (graphOf s).cliqueNum

variable {n : ℕ} {e : Sym2 (Fin n)} {a b : Finset (Sym2 (Fin n))}

theorem score_mono (h : a ⊆ b) : score a ≤ score b := by
  obtain ⟨S, hS, hcard⟩ := (graphOf a).exists_isNClique_cliqueNum
  have hg : graphOf a ≤ graphOf b := by
    intro u v huv
    exact ⟨h huv.1, huv.2⟩
  exact hcard.symm.le.trans (hS.mono hg).card_le_cliqueNum

/-- Erasing one endpoint of the new edge suffices to recover an old clique. -/
theorem score_step (e : Sym2 (Fin n)) (a : Finset (Sym2 (Fin n))) :
    score (insert e a) ≤ score a + 1 := by
  refine Sym2.inductionOn e (fun x y => ?_)
  obtain ⟨S, hS, hcard⟩ := (graphOf (insert s(x,y) a)).exists_isNClique_cliqueNum
  have h : (graphOf a).IsClique ↑(S.erase x) := by
    intro u hu v hv huv
    obtain ⟨hux, huS⟩ := mem_erase.mp hu
    obtain ⟨hvx, hvS⟩ := mem_erase.mp hv
    have hm : s(u,v) ∈ insert s(x,y) a := (hS huS hvS huv).1
    refine ⟨(mem_insert.mp hm).resolve_left ?_, huv⟩
    rw [Sym2.eq_iff]
    exact fun eq => eq.elim (fun he => hux he.1) (fun he => hvx he.2)
  have hle : S.card - 1 ≤ score a := pred_card_le_card_erase.trans h.card_le_cliqueNum
  change S.card = score (insert s(x,y) a) at hcard
  omega

private theorem pivot_scores (ha : score b < score (insert e a))
    (hb : score a < score (insert e b)) :
    score a = score b ∧ score (insert e a) = score a + 1 ∧
      score (insert e b) = score b + 1 := by
  have := score_step e a
  have := score_step e b
  omega

/-- Every newly attained maximum clique uses both endpoints of the pivotal edge. -/
theorem clique_uses_edge {S : Finset (Fin n)} (hS : (graphOf (insert e a)).IsClique ↑S)
    (hc : score a < S.card) : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ s(x,y) = e := by
  by_contra hn
  have h : (graphOf a).IsClique ↑S := by
    intro x hx y hy hxy
    have hm : s(x,y) ∈ insert e a := (hS hx hy hxy).1
    exact ⟨(mem_insert.mp hm).resolve_left (fun he => hn ⟨x,hx,y,hy,hxy,he⟩), hxy⟩
  exact (Nat.not_lt_of_ge h.card_le_cliqueNum) hc

/-- Two cliques raised by the same edge intersect exactly in its endpoints. -/
theorem raised_cliques_inter (hd : Disjoint a b) {S T : Finset (Fin n)}
    (hS : (graphOf (insert e a)).IsClique ↑S) (hT : (graphOf (insert e b)).IsClique ↑T)
    (hc : score a < S.card) (hd' : score b < T.card) :
    ∃ x y : Fin n, x ≠ y ∧ e = s(x,y) ∧ S ∩ T = {x,y} := by
  obtain ⟨x,hx,y,hy,hxy,rfl⟩ := clique_uses_edge hS hc
  obtain ⟨u,hu,v,hv,_,he⟩ := clique_uses_edge hT hd'
  have hxt : x ∈ T ∧ y ∈ T := by
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hu,hv⟩
    · exact ⟨hv,hu⟩
  refine ⟨x,y,hxy,rfl,?_⟩
  ext z
  rw [mem_inter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hz,hzt⟩
    by_cases hzx : z = x
    · exact Or.inl hzx
    have ha : s(z,x) ∈ insert s(x,y) a := (hS hz hx hzx).1
    have hb : s(z,x) ∈ insert s(x,y) b := (hT hzt hxt.1 hzx).1
    have eq : s(z,x) = s(x,y) := by
      by_contra hne
      exact disjoint_left.mp hd ((mem_insert.mp ha).resolve_left hne)
        ((mem_insert.mp hb).resolve_left hne)
    exact (Sym2.eq_iff.mp eq).imp And.left And.left
  · rintro (rfl | rfl)
    · exact ⟨hx,hxt.1⟩
    · exact ⟨hy,hxt.2⟩

theorem pivot_cliques (hd : Disjoint a b) (ha : score b < score (insert e a))
    (hb : score a < score (insert e b)) :
    ∃ (S T : Finset (Fin n)), (graphOf (insert e a)).IsNClique (score a + 1) S ∧
      (graphOf (insert e b)).IsNClique (score b + 1) T ∧
      ∃ x y : Fin n, x ≠ y ∧ e = s(x,y) ∧ S ∩ T = {x,y} := by
  obtain ⟨_,hua,hub⟩ := pivot_scores ha hb
  obtain ⟨S, hS, hsc⟩ := (graphOf (insert e a)).exists_isNClique_cliqueNum
  obtain ⟨T, hT, htc⟩ := (graphOf (insert e b)).exists_isNClique_cliqueNum
  have hs := hsc.trans hua
  have ht := htc.trans hub
  exact ⟨S,T,⟨hS,hs⟩,⟨hT,ht⟩,raised_cliques_inter hd hS hT (by omega) (by omega)⟩

theorem pivot (hd : Disjoint a b) (ha : score b < score (insert e a))
    (hb : score a < score (insert e b)) :
    score a = score b ∧ score (insert e a) = score a + 1 ∧
      score (insert e b) = score b + 1 ∧ 2 * score a ≤ n := by
  obtain ⟨heq,hua,hub⟩ := pivot_scores ha hb
  refine ⟨heq,hua,hub,?_⟩
  obtain ⟨S,T,⟨_,hs⟩,⟨_,ht⟩,x,y,hxy,_,hi⟩ := pivot_cliques hd ha hb
  have hsize := card_union_add_card_inter S T
  have hbound := card_le_univ (S ∪ T)
  rw [Fintype.card_fin] at hbound
  rw [hi, card_pair hxy] at hsize
  omega

end
end Erdos778
