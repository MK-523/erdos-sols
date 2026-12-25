import SharpMarginalSlots

/-! # Trigger tests at one prime under an arbitrary reassignment
Distinct labels of the ordinary rows may forbid equal values. Lost labels are
absent from the two live sets. Extra rows at a gate forbid the set E. -/
noncomputable section
namespace E1189.SharpTrigger
open Finset
open scoped Classical
set_option maxHeartbeats 1800000

structure Data (D W : Type) (V : D → Type) [Fintype W] (a b : ℕ) where
  singles : Finset ℕ
  triggers : Finset ℕ
  available : Finset ℕ
  active : Finset ℕ
  subS : available ⊆ singles
  subT : active ⊆ triggers
  digit : ℕ → D
  test : ∀ t, V (digit t)
  singleHit : ℕ → W
  triggerHit : ℕ → W
  size : singles.card + triggers.card + b = Fintype.card W
  stock : ∀ d, a ≤ (triggers.filter fun t => digit t = d).card

namespace Data
variable {D W : Type} {V : D → Type} [Fintype W] {a b : ℕ}
variable (A : Data D W V a b)

def passing (s : ∀ d, V d) := A.active.filter fun t => s (A.digit t) = A.test t
def failures (s : ∀ d, V d) := A.triggers.card - (A.passing s).card
def eligible (s : ∀ d, V d) := 3 * A.failures s < a
def blocked (s : ∀ d, V d) :=
  A.available.image A.singleHit ∪ (A.passing s).image A.triggerHit
def free (s : ∀ d, V d) (E : Finset W) := univ \ (A.blocked s ∪ E)
def lost := A.available ≠ A.singles ∨ A.active ≠ A.triggers

theorem passing_sub (s : ∀ d, V d) : A.passing s ⊆ A.triggers :=
  (filter_subset _ _).trans A.subT

theorem failure_cost {s r : ∀ d, V d} {d : D} (ne : s d ≠ r d) :
    a ≤ A.failures s + A.failures r := by
  let T := A.triggers.filter fun t => A.digit t = d
  have sub : A.passing s ∩ A.passing r ⊆ A.triggers \ T := by
    intro t ht
    obtain ⟨hs,hr⟩ := mem_inter.mp ht
    refine mem_sdiff.mpr ⟨A.passing_sub s hs,fun mem => ?_⟩
    have eq := (mem_filter.mp mem).2
    subst d
    exact ne ((mem_filter.mp hs).2.trans (mem_filter.mp hr).2.symm)
  have h₁ := card_le_card sub
  have h₂ := card_sdiff_add_card_eq_card (show T ⊆ A.triggers from filter_subset _ _)
  have h₃ := card_union_add_card_inter (A.passing s) (A.passing r)
  have h₄ := card_le_card (union_subset (A.passing_sub s) (A.passing_sub r))
  have h₅ : a ≤ T.card := A.stock d
  unfold failures
  omega

theorem unique {s r : ∀ d, V d} (hs : A.eligible s) (hr : A.eligible r) : s = r := by
  funext d
  by_contra ne
  have := A.failure_cost ne
  unfold eligible at hs hr
  omega

theorem accounting (s : ∀ d, V d) (E : Finset W) :
    b + A.failures s + (A.singles.card - A.available.card) ≤
      (A.free s E).card + E.card := by
  have h₁ := card_sdiff_add_card_eq_card (subset_univ (A.blocked s ∪ E))
  rw [card_univ] at h₁
  have h₂ := card_union_le (A.blocked s) E
  have h₃ : (A.blocked s).card ≤ A.available.card + (A.passing s).card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  have h₄ := card_le_card A.subS
  have h₅ := card_le_card (A.passing_sub s)
  have h₆ := A.size
  unfold free failures
  omega

theorem loss_extra (s : ∀ d, V d) (E : Finset W) (h : A.lost) :
    b + 1 ≤ (A.free s E).card + E.card := by
  have h₁ := A.accounting s E
  rcases h with h|h
  · have := card_lt_card (lt_of_le_of_ne A.subS h)
    omega
  · have := card_lt_card (lt_of_le_of_ne A.subT h)
    have m := card_le_card (show A.passing s ⊆ A.active from filter_subset _ _)
    unfold failures at h₁
    omega

theorem inactive {s : ∀ d, V d} (E : Finset W) (h : ¬ A.eligible s) :
    3*b + a ≤ 3*((A.free s E).card + E.card) := by
  have := A.accounting s E
  unfold eligible at h
  omega

theorem medium (A : Data D W V a 1) (s : ∀ d, V d) :
    1 ≤ (A.free s ∅).card ∧ (A.lost → 2 ≤ (A.free s ∅).card) := by
  have h := A.accounting s ∅
  rw [card_empty] at h
  refine ⟨by omega,fun m => ?_⟩
  simpa using A.loss_extra s ∅ m

theorem spare (A : Data D W V a 1) {s : ∀ d, V d} {N : ℕ}
    (ha : 12*N ≤ a) (h : ¬ A.eligible s) : 4*N+1 ≤ (A.free s ∅).card := by
  have := A.inactive ∅ h
  rw [card_empty] at this
  omega

/-- A group of local reassigned rows feeds the finite sampling theorem. -/
def system {S Q : Type} [Fintype S] [Fintype Q] {Y : Q → Type} [∀ q, Fintype (Y q)]
    {m : Q → ℕ} (rows : ∀ q, Data D (Y q) V (m q) 1)
    (slot : S → ∀ d, V d) (inj : Function.Injective slot)
    (pos : 0 < Fintype.card Q) (slots : Fintype.card Q ≤ Fintype.card S)
    (cap : ∀ q, 12*Fintype.card Q ≤ m q) : SharpMarginal.System S Q Y where
  eligible s q := (rows q).eligible (slot s)
  free s q := (rows q).free (slot s) ∅
  pos := pos
  slots := slots
  unique _ _ q h k := inj ((rows q).unique h k)
  enough s q _ := ((rows q).medium (slot s)).1
  spare _ q h := (rows q).spare (cap q) h

#print axioms system
#print axioms unique
#print axioms loss_extra
#print axioms inactive
#print axioms spare
end Data
end E1189.SharpTrigger
