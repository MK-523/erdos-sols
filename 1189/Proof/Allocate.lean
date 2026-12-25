import Attach

/-!
# Allocation of distinct base multipliers, including mandatory ones

The family of labels can have repeated outside moduli. Each such modulus
forms one row. Assign distinct divisors of D inside each row, then use
coprimality to separate the products across rows.
-/
noncomputable section
namespace E1189.Chain
open Finset
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {L : Type} [Fintype L] {D W : ℕ} {d q : L → ℕ}
variable {supply must : ℕ → Finset ℕ}

def rows (q : L → ℕ) := univ.image q
def labels (q : L → ℕ) (r : ℕ) := univ.filter fun l => q l = r

@[simp] theorem in_labels {r : ℕ} {l : L} : l ∈ labels q r ↔ q l = r := by
  simp [labels]

@[simp] theorem in_rows (q : L → ℕ) (l : L) : q l ∈ rows q :=
  mem_image_of_mem q (mem_univ l)

/-- Per-row feasibility conditions, indexed only by occupied rows. -/
structure Stock (D W : ℕ) (q : L → ℕ) (supply must : ℕ → Finset ℕ) : Prop where
  cop : D.Coprime W
  outside : ∀ l, q l ∣ W
  large : ∀ l, 1 < q l
  divides : ∀ r ∈ rows q, ∀ a ∈ supply r, a ∣ D
  allowed : ∀ r ∈ rows q, must r ⊆ supply r
  lower : ∀ r ∈ rows q, (must r).card ≤ (labels q r).card
  upper : ∀ r ∈ rows q, (labels q r).card ≤ (supply r).card

/-- The mandatory multipliers can include the maximal power of each
base prime. It suffices that their joint divisibility forces D. -/
def Top (D : ℕ) (q : L → ℕ) (must : ℕ → Finset ℕ) :=
  ∀ z : ℤ, (∀ r ∈ rows q, ∀ a ∈ must r, (a : ℤ) ∣ z) → (D : ℤ) ∣ z

structure Allocated (d q : L → ℕ) (supply must : ℕ → Finset ℕ) : Prop where
  supplied : ∀ l, d l ∈ supply (q l)
  prescribed : ∀ r ∈ rows q, ∀ a ∈ must r, ∃ l, q l = r ∧ d l = a
  unique : ∀ i j, q i = q j → d i = d j → i = j

/-- A bijection with each chosen row can be promoted to a single total
assignment of base multipliers to all labels. -/
theorem choose_rows
    (allowed : ∀ r ∈ rows q, must r ⊆ supply r)
    (lower : ∀ r ∈ rows q, (must r).card ≤ (labels q r).card)
    (upper : ∀ r ∈ rows q, (labels q r).card ≤ (supply r).card) :
    ∃ d, Allocated d q supply must := by
  have per (r : ℕ) :
      ∃ u : Finset ℕ, (∀ _ : r ∈ rows q, must r ⊆ u ∧ u ⊆ supply r) ∧
        u.card = (labels q r).card := by
    by_cases hr : r ∈ rows q
    · obtain ⟨u,hm,hs,hc⟩ := exists_subsuperset_card_eq (allowed r hr) (lower r hr) (upper r hr)
      exact ⟨u,fun _ => ⟨hm,hs⟩,hc⟩
    · exact ⟨range (labels q r).card,fun h => (hr h).elim,card_range _⟩
  choose u hu hs using per
  let equiv (r : ℕ) : ↥(labels q r) ≃ ↥(u r) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_coe,hs])
  let d (l : L) := (equiv (q l) ⟨l,in_labels.mpr rfl⟩).val
  have expr (r : ℕ) (i : L) (hi : q i = r) :
      d i = (equiv r ⟨i,in_labels.mpr hi⟩).val := by
    subst r
    rfl
  refine ⟨d,fun i => (hu _ (in_rows q i)).2 (equiv (q i) ⟨i,in_labels.mpr rfl⟩).property,?_,?_⟩
  · intro r hr a ha
    obtain ⟨⟨i,hi⟩,he⟩ := (equiv r).surjective ⟨a,(hu r hr).1 ha⟩
    refine ⟨i,in_labels.mp hi,?_⟩
    rw [expr r i (in_labels.mp hi)]
    exact congrArg Subtype.val he
  · intro i j he hd
    rw [expr _ _ he,expr (q j) j rfl] at hd
    exact congrArg Subtype.val ((equiv (q j)).injective (Subtype.ext hd))

theorem recover_outside {a b r s : ℕ} (co : D.Coprime W)
    (ha : a ∣ D) (hb : b ∣ D) (hr : r ∣ W) (hs : s ∣ W)
    (eq : a * r = b * s) : r = s := by
  apply Nat.dvd_antisymm
  · apply (Nat.Coprime.of_dvd hr hb co.symm).dvd_of_dvd_mul_left
    rw [← eq]
    exact dvd_mul_left _ _
  · apply (Nat.Coprime.of_dvd hs ha co.symm).dvd_of_dvd_mul_left
    rw [eq]
    exact dvd_mul_left _ _

namespace Stock
variable (st : Stock D W q supply must)
include st

theorem base (a : Allocated d q supply must) (l : L) : d l ∣ D :=
  st.divides _ (in_rows q l) _ (a.supplied l)

theorem injective (a : Allocated d q supply must) :
    Function.Injective (fun l => d l * q l) := by
  intro i j he
  change d i * q i = d j * q j at he
  have same := recover_outside st.cop (st.base a i) (st.base a j)
    (st.outside i) (st.outside j) he
  rw [same] at he
  exact a.unique i j same (Nat.mul_right_cancel (Nat.zero_lt_of_lt (st.large j)) he)

theorem plan (top : Top D q must) (a : Allocated d q supply must) :
    Plan D W d q := by
  refine ⟨st.cop,st.base a,st.outside,st.large,st.injective a,?_⟩
  intro z hz
  apply top z
  intro r hr m hm
  obtain ⟨l,_,rfl⟩ := a.prescribed r hr m hm
  exact hz l

theorem allocate (top : Top D q must) :
    ∃ d, Allocated d q supply must ∧ Plan D W d q := by
  obtain ⟨d,hd⟩ := choose_rows st.allowed st.lower st.upper
  exact ⟨d,hd,st.plan top hd⟩

end Stock

/-- The required multipliers give a lower bound for the new reciprocal
sum. Prescribing entire rows of the desired size makes this exact. -/
def requiredMass (q : L → ℕ) (must : ℕ → Finset ℕ) : ℚ :=
  ∑ r ∈ rows q, ∑ m ∈ must r, 1 / ((m*r : ℕ) : ℚ)

theorem Allocated.lower_mass (a : Allocated d q supply must) :
    requiredMass q must ≤ ∑ l, 1 / ((d l * q l : ℕ) : ℚ) := by
  classical
  unfold requiredMass
  rw [← sum_fiberwise_of_maps_to (s:=univ) (t:=rows q) (g:=q) (fun l _ => in_rows q l)]
  refine sum_le_sum (fun r hr => ?_)
  change _ ≤ ∑ l ∈ labels q r, (1 : ℚ) / ((d l * q l : ℕ) : ℚ)
  have sub : must r ⊆ (labels q r).image d := by
    intro m hm
    obtain ⟨l,hl,he⟩ := a.prescribed r hr m hm
    exact mem_image.mpr ⟨l,in_labels.mpr hl,he⟩
  have inj : Set.InjOn d ↑(labels q r) := by
    intro i hi j hj he
    exact a.unique i j ((in_labels.mp hi).trans (in_labels.mp hj).symm) he
  apply le_trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _)))
  rw [sum_image inj]
  apply le_of_eq
  apply sum_congr rfl
  intro l hl
  rw [in_labels.mp hl]

#print axioms Stock.allocate
#print axioms Allocated.lower_mass

variable {B : Finset ℕ}

theorem Plan.mass (pl : Plan D W d q) (b : Base D B) :
    reciprocal (join B d q) = reciprocal B + ∑ i, 1 / ((d i * q i : ℕ) : ℚ) := by
  have dis : Disjoint B (univ.image fun i => d i * q i) := by
    apply disjoint_left.mpr
    intro v hv hv'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv'
    exact pl.separate b i hv
  rw [join,reciprocal,sum_union dis,sum_image pl.inj.injOn]
  rfl

theorem Stock.realize (st : Stock D W q supply must) (top : Top D q must)
    (b : Base D B) (real : Realized q) (ess : Essential q) {x : ℕ}
    (hb : ∀ m ∈ B, m ≤ x) (ho : ∀ r ∈ rows q, ∀ m ∈ supply r, m * r ≤ x) :
    ∃ S, Irred S ∧ S.card = B.card + Fintype.card L ∧ S.sup id ≤ x ∧
      reciprocal B + requiredMass q must ≤ reciprocal S := by
  obtain ⟨d,a,pl⟩ := st.allocate top
  refine ⟨join B d q,pl.irreducible b real ess,pl.size b,?_,?_⟩
  · apply Finset.sup_le_iff.mpr
    intro u hu
    rcases mem_union.mp hu with h | h
    · exact hb u h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact ho _ (in_rows q i) _ (a.supplied i)
  · rw [pl.mass b]
    exact add_le_add_right a.lower_mass _

#print axioms Stock.realize

end E1189.Chain
end

