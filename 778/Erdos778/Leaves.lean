import Erdos778.Clique
import Erdos778.Potential

/-! # Certificates for positions with Bob to move

The target family is an explicit list of edge sets. It can contain all
cliques of the required size or a smaller family covering every such clique.
The potential is computed with the existing red edges on the attacking side.
-/
namespace Erdos778
open Finset
variable {n : ℕ}

def cliqueEdges (U : Finset (Fin n)) : Finset (Edge n) :=
  U.offDiag.image fun p => s(p.1,p.2)

/-- Enumerate subsets of a given size, keeping a list order for evaluation. -/
def chooseVertices (n : ℕ) : ℕ → List (Fin n) → List (Finset (Fin n))
  | 0, _ => [∅]
  | _ + 1, [] => []
  | k + 1, v :: vs =>
      chooseVertices n (k + 1) vs ++ (chooseVertices n k vs).map (insert v)

theorem chooseVertices_complete (vs : List (Fin n)) (U : Finset (Fin n))
    (h : ∀ v ∈ U, v ∈ vs) (k : ℕ) (hc : U.card = k) :
    U ∈ chooseVertices n k vs := by
  induction vs generalizing U k with
  | nil =>
    have he : U = ∅ := eq_empty_of_forall_notMem (by
      intro v hv
      have := h v hv
      contradiction)
    subst U
    simp at hc
    subst k
    simp [chooseVertices]
  | cons v vs ih =>
    cases k with
    | zero => simp [chooseVertices,card_eq_zero.mp hc]
    | succ k =>
      rw [chooseVertices, List.mem_append]
      by_cases hv : v ∈ U
      · right
        apply List.mem_map.mpr
        refine ⟨U.erase v,ih _ ?_ _ ?_,insert_erase hv⟩
        · intro w hw
          obtain ⟨hne,hwU⟩ := mem_erase.mp hw
          exact (List.mem_cons.mp (h w hwU)).resolve_left hne
        · rw [card_erase_of_mem hv,hc,Nat.add_sub_cancel]
      · left
        refine ih U ?_ _ hc
        intro w hw
        exact (List.mem_cons.mp (h w hw)).resolve_left (by rintro rfl; contradiction)

def cliqueTargets (n size : ℕ) : List (Finset (Edge n)) :=
  (chooseVertices n size (List.finRange n)).map cliqueEdges

def CoversCliques (size : ℕ) (L : List (Finset (Edge n))) : Prop :=
  ∀ U : Finset (Fin n), U.card = size → ∃ T ∈ L, T ⊆ cliqueEdges U

theorem cliqueTargets_cover (n size : ℕ) : CoversCliques size (cliqueTargets n size) := by
  intro U hc
  refine ⟨cliqueEdges U,List.mem_map.mpr ⟨U,?_,rfl⟩,fun _ h => h⟩
  exact chooseVertices_complete _ U (by intro v _; simp) _ hc

theorem score_of_blocked_targets {r : Finset (Edge n)} {k : ℕ}
    {L : List (Finset (Edge n))} (cover : CoversCliques (k+1) L)
    (blocked : ∀ T ∈ L, ¬ T ⊆ r) : score r ≤ k := by
  obtain ⟨P,hP,hc⟩ := (graphOf r).exists_isNClique_cliqueNum
  change P.card = score r at hc
  by_contra hn
  obtain ⟨U,hU,hsize⟩ := exists_subset_card_eq (show k+1 ≤ P.card by omega)
  obtain ⟨T,hT,hsub⟩ := cover U hsize
  apply blocked T hT
  intro e he
  obtain ⟨⟨u,v⟩,huv,rfl⟩ := mem_image.mp (hsub he)
  obtain ⟨hu,hv,hne⟩ := mem_offDiag.mp huv
  exact (hP (hU hu) (hU hv) hne).1

abbrev remaining {n : ℕ} (r b : Finset (Edge n)) := boardEdges n \ (r ∪ b)

/-- The Ramsey premise is needed only when blue has no known clique of size k. -/
def RamseyFloor (n k : ℕ) : Prop :=
  ∀ R B : Finset (Edge n), R ∪ B = boardEdges n → Disjoint R B →
    k < score R ∨ k ≤ score B

theorem potential_leaf {r b : Finset (Edge n)} {k m : ℕ}
    {L : List (Finset (Edge n))}
    (legal : r ∪ b ⊆ boardEdges n) (apart : Disjoint r b)
    (cover : CoversCliques (k+1) L) (small : potential m r (remaining r b) L < 2^m)
    (floor : k ≤ score b ∨ RamseyFloor n k) :
    ¬ FirstWins n 1 1 (fun R B => (graphOf B).cliqueNum < (graphOf R).cliqueNum)
      (remaining r b).card false r b := by
  rw [firstWins_iff _ _ _ _ _ rfl]
  apply dual.mpr
  have free : Disjoint (remaining r b) (r ∪ b) := disjoint_sdiff.symm
  obtain ⟨fr,fb⟩ := disjoint_union_right.mp free
  refine adapt rfl ?_ (potential_blocks rfl fr small)
  intro blue red hu hd blocked
  change ¬ score (b ∪ blue) < score (r ∪ red)
  have upper := score_of_blocked_targets cover blocked
  have lower : k ≤ score (b ∪ blue) := by
    rcases floor with hb | ramsey
    · exact hb.trans (score_mono subset_union_left)
    · have complete : (r ∪ red) ∪ (b ∪ blue) = boardEdges n := by
        calc
          _ = (r ∪ b) ∪ (blue ∪ red) := by ext; simp; grind
          _ = boardEdges n := by rw [hu]; exact union_sdiff_of_subset legal
      unfold remaining at fr fb
      rw [← hu] at fr fb
      have final : Disjoint (r ∪ red) (b ∪ blue) :=
        disjoint_union_left.mpr
          ⟨disjoint_union_right.mpr ⟨apart,(disjoint_union_left.mp fr).1.symm⟩,
           disjoint_union_right.mpr ⟨(disjoint_union_left.mp fb).2,hd.symm⟩⟩
      exact (ramsey _ _ complete final).resolve_left (Nat.not_lt_of_ge upper)
  exact Nat.not_lt_of_ge (upper.trans lower)

/-- All four-vertex targets on K9, with the exact Ramsey step as a premise. -/
theorem k9_potential_leaf {r b : Finset (Edge 9)}
    (legal : r ∪ b ⊆ boardEdges 9) (apart : Disjoint r b)
    (small : potential 6 r (remaining r b) (cliqueTargets 9 4) < 64)
    (ramsey : RamseyFloor 9 3) :
    ¬ FirstWins 9 1 1 (fun R B => (graphOf B).cliqueNum < (graphOf R).cliqueNum)
      (remaining r b).card false r b :=
  potential_leaf (k := 3) (m := 6) legal apart (cliqueTargets_cover 9 4) small (.inr ramsey)

end Erdos778
