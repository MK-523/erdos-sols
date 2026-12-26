import Erdos778.Replay

/-! # Building a four-clique through a prescribed vertex

The responder claims one available edge at the root on every turn
until all such edges are owned. Counting the opponent's moves then
reduces the problem to a triangle game on the blue neighbors.
-/

namespace Erdos778.Rooted
open Finset

variable {n : ℕ} {y : Fin n} {r b : Finset (Edge n)}

def HasRoot (y : Fin n) (b : Finset (Edge n)) : Prop :=
  ∃ U : Finset (Fin n), y ∈ U ∧ U.card = 4 ∧ cliqueEdges U ⊆ b

def neighbors (y : Fin n) (b : Finset (Edge n)) : Finset (Fin n) :=
  (univ.erase y).filter fun z => s(y,z) ∈ b

/-- The finishing strategy starts with blue to move. -/
def Finish (y : Fin n) : Prop :=
  ∀ r b : Finset (Edge n), r ∪ b ⊆ boardEdges n → Disjoint r b →
    Disjoint (cliqueEdges (neighbors y b)) b →
    5 ≤ (neighbors y b).card →
    (cliqueEdges (neighbors y b) ∩ r).card + 10 ≤ 2 * (neighbors y b).card →
    Force (remaining r b).card true (remaining r b) (fun u _ => HasRoot y (b ∪ u))

private def StarOnly (y : Fin n) (b : Finset (Edge n)) : Prop :=
  ∀ e ∈ b, ∃ z, z ≠ y ∧ s(y,z) = e

private theorem not_core (y z : Fin n) (b : Finset (Edge n)) :
    s(y,z) ∉ cliqueEdges (neighbors y b) := by
  intro he
  obtain ⟨⟨v,w⟩,hm,heq⟩ := mem_image.mp he
  obtain ⟨hv,hw,_⟩ := mem_offDiag.mp hm
  have hv' := (mem_erase.mp (mem_filter.mp hv).1).1
  have hw' := (mem_erase.mp (mem_filter.mp hw).1).1
  change s(v,w) = s(y,z) at heq
  rcases Sym2.eq_iff.mp heq with h | h
  · exact hv' h.1
  exact hw' h.2

/-- Once all root edges are taken, at least n−1−t red moves have been
spent at the root and cannot occupy any of the edges in the core. -/
private theorem start_finish {lag : ℕ} (hn : 11 + lag ≤ n) (hy : Finish y)
    (legal : r ∪ b ⊆ boardEdges n) (hd : Disjoint r b) (star : StarOnly y b)
    (bal : r.card ≤ b.card + lag)
    (full : ∀ z, z ≠ y → s(y,z) ∉ remaining r b) :
    Force (remaining r b).card true (remaining r b) (fun u _ => HasRoot y (b ∪ u)) := by
  have off : Disjoint (cliqueEdges (neighbors y b)) b := by
    apply disjoint_right.mpr
    intro e he
    obtain ⟨z,_,rfl⟩ := star e he
    exact not_core y z b
  have cover : univ.erase y ⊆ neighbors y r ∪ neighbors y b := by
    intro z hz
    have hzy := (mem_erase.mp hz).1
    have hm : s(y,z) ∈ boardEdges n := by
      rw [boardEdges,SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet,SimpleGraph.top_adj]
      exact hzy.symm
    have owned : s(y,z) ∈ r ∪ b := by
      by_contra hh
      exact full z hzy (mem_sdiff.mpr ⟨hm,hh⟩)
    rcases mem_union.mp owned with hr | hb
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hz,hr⟩))
    exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hz,hb⟩))
  have total := (card_le_card cover).trans (card_union_le _ _)
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at total
  have sub : b ⊆ (neighbors y b).image (fun z => s(y,z)) := by
    intro e he
    obtain ⟨z,hz,rfl⟩ := star e he
    exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_erase.mpr ⟨hz,mem_univ _⟩,he⟩,rfl⟩
  have blue : b.card ≤ (neighbors y b).card := (card_le_card sub).trans card_image_le
  let L := (neighbors y r).image (fun z => s(y,z))
  have red : L ⊆ r := by
    intro e he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp he
    exact (mem_filter.mp hz).2
  have inj : Function.Injective (fun z : Fin n => s(y,z)) := by
    intro z w he
    change s(y,z) = s(y,w) at he
    rcases Sym2.eq_iff.mp he with h | h
    · exact h.2
    exact h.2.trans h.1
  have lc : L.card = (neighbors y r).card := card_image_of_injective _ inj
  have apart : Disjoint (cliqueEdges (neighbors y b) ∩ r) L := by
    apply disjoint_right.mpr
    intro e he hh
    obtain ⟨z,_,rfl⟩ := mem_image.mp he
    exact not_core y z b (mem_inter.mp hh).1
  have bound := card_le_card (union_subset
    (show cliqueEdges (neighbors y b) ∩ r ⊆ r from inter_subset_right) red)
  rw [card_union_of_disjoint apart,lc] at bound
  exact hy r b legal hd off (by omega) (by omega)

/-- The move count lag is 0 when blue starts and 1 when red starts. -/
private theorem play_star {lag : ℕ} (hn : 11 + lag ≤ n) (hy : Finish y) {k : ℕ} {turn : Bool}
    (size : (remaining r b).card = k) (legal : r ∪ b ⊆ boardEdges n)
    (hd : Disjoint r b) (star : StarOnly y b)
    (bal : r.card + (if turn then 0 else 1) = b.card + lag) :
    Force k turn (remaining r b) (fun u _ => HasRoot y (b ∪ u)) := by
  induction k generalizing r b turn with
  | zero =>
    have limit : r.card ≤ b.card + lag := by omega
    have w := start_finish hn hy legal hd star limit (by
      intro z _
      rw [card_eq_zero.mp size]
      exact notMem_empty _)
    rw [size] at w
    exact w
  | succ k ih =>
    cases turn with
    | false =>
      rw [Force]
      intro x hx
      have step := mem_sdiff.mp hx
      obtain ⟨hr,hb⟩ := not_or.mp (mt mem_union.mpr step.2)
      have leg : insert x r ∪ b ⊆ boardEdges n := by
        rw [insert_union]
        intro e he
        rcases mem_insert.mp he with rfl | he
        · exact step.1
        exact legal he
      have sz : (remaining (insert x r) b).card = k := by
        rw [after_red,card_erase_of_mem hx,size,Nat.add_sub_cancel]
      rw [←after_red]
      apply ih (turn := true) sz leg (disjoint_insert_left.mpr ⟨hb,hd⟩) star
      simpa [card_insert_of_notMem hr] using bal
    | true =>
      by_cases free : ∃ z, z ≠ y ∧ s(y,z) ∈ remaining r b
      · obtain ⟨z,hz,hx⟩ := free
        have step := mem_sdiff.mp hx
        obtain ⟨hr,hb⟩ := not_or.mp (mt mem_union.mpr step.2)
        have leg : r ∪ insert s(y,z) b ⊆ boardEdges n := by
          rw [union_insert]
          intro e he
          rcases mem_insert.mp he with rfl | he
          · exact step.1
          exact legal he
        have sz : (remaining r (insert s(y,z) b)).card = k := by
          rw [after_blue,card_erase_of_mem hx,size,Nat.add_sub_cancel]
        have star' : StarOnly y (insert s(y,z) b) := by
          intro e he
          rcases mem_insert.mp he with rfl | he
          · exact ⟨z,hz,rfl⟩
          exact star e he
        have w := ih (turn := false) sz leg (disjoint_insert_right.mpr ⟨hr,hd⟩) star'
          (by
            simp [card_insert_of_notMem hb] at bal ⊢
            omega)
        rw [Force]
        refine ⟨s(y,z),hx,?_⟩
        change Force k false ((remaining r b).erase s(y,z))
          (fun a _ => HasRoot y (b ∪ insert s(y,z) a))
        simpa only [after_blue,union_insert,insert_union] using w
      · rw [←size]
        exact start_finish hn hy legal hd star (by simpa using bal.le)
          (fun z hz hx => free ⟨z,hz,hx⟩)

/-- Blue can build a four-clique through any prescribed vertex while
playing second, given the finishing strategy on the blue neighbors. -/
theorem can_build (hn : 12 ≤ n) (hy : Finish y) :
    Force (boardEdges n).card false (boardEdges n) (fun b _ => HasRoot y b) := by
  have w := play_star (r := ∅) (b := ∅) (turn := false) (lag := 1) hn hy rfl
    (by simp) (by simp) (by simp [StarOnly]) (by simp)
  simpa only [remaining,empty_union,sdiff_empty] using w

/-- Starting the same strategy as first player saves one vertex. -/
theorem can_build_first (hn : 11 ≤ n) (hy : Finish y) :
    Force (boardEdges n).card true (boardEdges n) (fun b _ => HasRoot y b) := by
  have w := play_star (r := ∅) (b := ∅) (turn := true) (lag := 0) hn hy rfl
    (by simp) (by simp) (by simp [StarOnly]) (by simp)
  simpa only [remaining,empty_union,sdiff_empty] using w

end Erdos778.Rooted
