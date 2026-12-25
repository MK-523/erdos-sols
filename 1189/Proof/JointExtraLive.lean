import JointExtraVectors

/-! # Equality in the blocked selector and gate counts recovers every label
This applies to the large and the medium selectors, allowing arbitrary
reassignment of the surviving labels. -/
noncomputable section
namespace E1189.Joint.Extra
open Finset Sharp
open scoped Classical
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

variable {T Y : Type} [Fintype T] [Fintype Y] [DecidableEq Y]

def slots (on : Finset T) (f : T → Y) := univ \ on.image f

theorem enough_slots (on : Finset T) (f : T → Y) (n : ℕ)
    (h : Fintype.card T + n ≤ Fintype.card Y) : n ≤ Fintype.card ↥(slots on f) := by
  rw [Fintype.card_coe,slots,card_sdiff_of_subset (subset_univ _),card_univ]
  have := (card_image_le (s:=on) (f:=f)).trans (card_le_univ _)
  omega

theorem exactly (on : Finset T) (f : T → Y)
    (h : Fintype.card T ≤ (on.image f).card) :
    (∀ l, l ∈ on) ∧ Function.Injective f := by
  have eq : on = univ := eq_of_subset_of_card_le (subset_univ _)
    ((card_univ.trans_le h).trans card_image_le)
  have inj : Set.InjOn f ↑on := card_image_iff.mp
    (le_antisymm card_image_le ((card_le_univ _).trans h))
  exact ⟨fun l => eq.symm ▸ mem_univ l,fun l r e =>
    inj (show l ∈ on from eq.symm ▸ mem_univ l)
      (show r ∈ on from eq.symm ▸ mem_univ r) e⟩

theorem slots_live (on : Finset T) (f : T → Y) (n : ℕ)
    (h : Fintype.card T + n = Fintype.card Y)
    (surv : Fintype.card ↥(slots on f) ≤ n) :
    (∀ l, l ∈ on) ∧ Function.Injective f := by
  rw [Fintype.card_coe,slots,card_sdiff_of_subset (subset_univ _),card_univ] at surv
  exact exactly on f (by omega)

variable {m R : ℕ} {P Q S : Fin m → Type}
  [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)] [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]

open SharpSlots

theorem recover_rows [∀ i, Fintype (S i)] {U : Fin m → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
    (on : Finset T) (gate : T → Point P)
    (sel : ∀ i, Finset (S i)) (res : ∀ i, S i → U i)
    (numG : Fintype.card T = ∏ i, (Fintype.card (P i) - 1))
    (numS : ∀ i, Fintype.card (S i) + Fintype.card (Q i) = Fintype.card (U i))
    (A : ∀ i, Block ↥(slots (sel i) (res i)) (Q i) (P i) R)
    (E : Point P → ∀ i q, Finset ((A i).W q))
    (hG : ∀ i, 2 ≤ Fintype.card (P i))
    (few : ∀ g i q, 3*(E g i q).card < 3*R + (A i).a q)
    (passing : ∀ (s : ∀ i, ↥(slots (sel i) (res i))) (g : Point P),
      (∀ i, (A i).localData.good (s i)) → (∀ i, ¬(A i).localData.activates (s i) (g i)) →
      g ∉ on.image gate → Nonempty (Test (space A E s g))) :
    ((∀ l, l ∈ on) ∧ Function.Injective gate) ∧
    (∀ i, (∀ l, l ∈ sel i) ∧ Function.Injective (res i)) ∧
    ∃ (a : Point P) (f : ∀ i, ↥(slots (sel i) (res i)) ≃ Q i),
      (∀ i s g q, ((A i).rows q).eligible ((A i).pattern (s,g)) ↔
        g = a i ∧ f i s = q) ∧
      (∀ g, g ∈ on.image gate ↔ ¬(active a g).Nonempty) := by
  have lim := ((card_image_le (s:=on) (f:=gate)).trans (card_le_univ _)).trans numG.le
  obtain ⟨a,f,rigid,shape,eq⟩ := selectors A E hG (on.image gate) lim few passing
  exact ⟨exactly on gate (numG.trans_le eq.ge),
    fun i => slots_live (sel i) (res i) _ (numS i) (Fintype.card_congr (f i)).le,
    a,f,rigid,fun g => (shape g).trans (empty_iff a g).symm⟩

#print axioms slots_live
#print axioms recover_rows
end E1189.Joint.Extra
