import JointPlanBundle

/-! # Uniform and row-dependent capacities -/
noncomputable section
namespace E1189.Joint.Plan
open Finset Sharp Extra
open scoped Classical
set_option maxHeartbeats 3800000
set_option linter.unusedSectionVars false

variable {J : Type} [Fintype J] [DecidableEq J] {Q : J → Type} [∀ j, Fintype (Q j)]
  {m d R D : ℕ} {N : ℕ → ℕ} {b : Book (Prime m N) Q} {z : b.Frame N D}
  (c : Plan z d R)

variable (hm : 2 ≤ m) (hd : 1 ≤ d) {o : ℕ}
  (gate : Fintype.card c.Gates ≤ o) (ls : ∀ i, Fintype.card (c.LS i) ≤ o)
  (ms : ∀ j, Fintype.card (c.MS j) ≤ o)
  (large : ∀ i, c.p i ≤ o) (small : ∀ i, c.q i ≤ o)
  (extras : Fintype.card (Point c.G) * R ≤ o)

include gate ls ms large small extras
theorem bundle_bound (U : Finset c.Coord → ℕ)
    (fit : ∀ l, (∀ i, l ≠ c.cr i) → o ≤ U (c.axes l))
    (cross : ∀ l : ↥b.labels,
      (b.labels.filter fun t => b.lg t = b.lg l.val ∧ b.medium t = b.medium l.val).card ≤
        U (c.axes (c.cr l))) (l : c.Label) :
    (c.bundle (c.row l)).card ≤ U (c.axes l) := by
  rcases l with g|l|l|l|l|l|l
  · exact card_image_le.trans (card_univ.le.trans (gate.trans (fit _ (fun i h => by cases h))))
  · exact card_image_le.trans (card_univ.le.trans ((ls l.1).trans (fit _ (fun i h => by cases h))))
  · exact card_image_le.trans (card_univ.le.trans ((ms l.1).trans (fit _ (fun i h => by cases h))))
  · apply le_trans _ (fit _ (fun i h => by cases h))
    exact card_image_le.trans (card_univ.le.trans ((reel_count _).trans (large l.1)))
  · apply le_trans _ (fit _ (fun i h => by cases h))
    exact card_image_le.trans (card_univ.le.trans ((reel_count _).trans (small l.1)))
  · apply le_trans _ (fit _ (fun i h => by cases h))
    exact card_image_le.trans ((stock_count c.zero z.sets _ _ _).trans extras)
  exact card_image_le.trans (card_attach.le.trans (cross l))

include hm hd

theorem capacity (U : Finset c.Coord → ℕ)
    (fit : ∀ l, (∀ i, l ≠ c.cr i) → o ≤ U (c.axes l))
    (cross : ∀ l : ↥b.labels,
      (b.labels.filter fun t => b.lg t = b.lg l.val ∧ b.medium t = b.medium l.val).card ≤
        U (c.axes (c.cr l))) (s : Finset c.Coord) :
    (univ.filter (fun l => c.axes l = s)).card ≤ U s := by
  by_cases h : ∃ l, c.axes l = s
  · obtain ⟨l,rfl⟩ := h
    exact (card_le_card (c.bundle_contains hm hd l)).trans
      (c.bundle_bound gate ls ms large small extras U fit cross l)
  rw [filter_eq_empty_iff.mpr (fun l _ e => h ⟨l,e⟩),card_empty]
  exact Nat.zero_le _

theorem capacity_uniform
    (cross : ∀ P T, ((b.atRow P).filter (fun l => b.medium l = T)).card ≤ o)
    (s : Finset c.Coord) : (univ.filter (fun l => c.axes l = s)).card ≤ o := by
  apply c.capacity hm hd gate ls ms large small extras (fun _ => o) (fun _ _ => le_rfl) _ s
  intro l
  simpa only [Book.atRow,filter_filter] using cross (b.lg l.val) (b.medium l.val)

#print axioms capacity
#print axioms capacity_uniform
end E1189.Joint.Plan
