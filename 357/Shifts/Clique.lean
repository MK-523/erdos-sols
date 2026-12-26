import ListShift
open Finset
noncomputable section
namespace Echo357
set_option maxHeartbeats 3600000
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

/-- Simultaneously avoid every nonzero exceptional difference in a thin
set while keeping at least a fixed fraction of the remaining set. -/
theorem avoid (T E R : Finset G) (hT : Thin T) :
    ∃ Q : Finset G, Q ⊆ T ∧ T.card ≤ E.card + 1024^R.card*Q.card ∧
      ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b →
        a-b ∉ E ∧ ∀ r ∈ R, 0 ≤ (ZMod.stdAddChar (r*(a-b))).re := by
  let D := (T ×ˢ T).filter (fun p => p.1 ≠ p.2 ∧ p.1-p.2 ∈ E)
  have bound : D.card ≤ E.card := by
    apply card_le_card_of_injOn (fun p : G × G => p.1-p.2)
    · exact fun _ hp => (mem_filter.mp hp).2.2
    · intro p hp q hq e
      obtain ⟨p1,p2⟩ := mem_product.mp (mem_filter.mp hp).1
      obtain ⟨q1,q2⟩ := mem_product.mp (mem_filter.mp hq).1
      have v := hT _ p1 _ p2 _ q1 _ q2 e (mem_filter.mp hp).2.1
      exact Prod.ext v.1 v.2
  let U := T \ D.image Prod.fst
  have loss : T.card ≤ E.card + U.card := by
    have cu : T ⊆ D.image Prod.fst ∪ U := by
      intro x hx
      by_cases v : x ∈ D.image Prod.fst
      · exact mem_union_left _ v
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,v⟩)
    exact (card_le_card cu).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_image_le.trans bound) _))
  obtain ⟨Q,sub,c,ph⟩ := phase_cell R U id
  have qt : Q ⊆ T := fun _ h => (mem_sdiff.mp (sub h)).1
  refine ⟨Q,qt,by omega,?_⟩
  intro a ha b hb ne
  constructor
  · intro he
    have pair : (a,b) ∈ D :=
      mem_filter.mpr ⟨mem_product.mpr ⟨qt ha,qt hb⟩,ne,he⟩
    exact (mem_sdiff.mp (sub ha)).2 (mem_image.mpr ⟨(a,b),pair,rfl⟩)
  intro r hr
  have opp := near_re r b a b b (by simp) (ph a ha b hb r hr)
  rw [sub_self,sub_zero] at opp
  linarith

/-- A single subfamily of every thin set works for all of its differences. -/
theorem shift_clique {C P : Finset G} {ι : Type} [DecidableEq ι]
    {b : G → ι} {x Z : ℝ} {E : Finset G} {J : ℕ}
    (rank : (high C x).card ≤ J)
    (rich : ∀ t ∉ E, (∀ r ∈ high C x, 0 ≤ (ZMod.stdAddChar (r*t)).re) →
        Z ≤ (N:ℝ)*offHits C P b t)
    (T : Finset G) (hT : Thin T) :
    ∃ Q : Finset G, Q ⊆ T ∧ T.card ≤ E.card + 1024^J*Q.card ∧
      ∀ a ∈ Q, ∀ d ∈ Q, a ≠ d → Z ≤ (N:ℝ)*offHits C P b (a-d) := by
  obtain ⟨Q,s,c,h⟩ := avoid T E (high C x) hT
  refine ⟨Q,s,c.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) rank)) _),?_⟩
  intro a ha d hd ne
  obtain ⟨e,ph⟩ := h a ha d hd ne
  exact rich _ e ph

#print axioms avoid
#print axioms shift_clique
end Echo357
