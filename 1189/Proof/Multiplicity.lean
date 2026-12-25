import AllocateTop

/-!
# Counting distinct irreducible sets admitted by a finite multiplier supply

One independent choice of a set of optional divisors is made in each
occupied row. Different choices are recoverable from the final modulus
set. Thus the lower bound counts sets, not bijections or residue assignments.
-/
noncomputable section
namespace E1189.Chain
open Finset
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {L : Type} [Fintype L] {D W : ℕ} {d q : L → ℕ}
variable {supply must : ℕ → Finset ℕ}


def options (q : L → ℕ) (supply must : ℕ → Finset ℕ) (r : ℕ) :=
  powersetCard ((labels q r).card - (must r).card) (supply r \ must r)

abbrev Choices (q : L → ℕ) (supply must : ℕ → Finset ℕ) :=
  ∀ r : ↥(rows q), ↥(options q supply must r)

def chosen (c : Choices q supply must) (r : ℕ) :=
  if hr : r ∈ rows q then must r ∪ (c ⟨r,hr⟩).val else ∅

def multiplicity (q : L → ℕ) (supply must : ℕ → Finset ℕ) :=
  ∏ r ∈ rows q, ((supply r).card - (must r).card).choose
    ((labels q r).card - (must r).card)

theorem chosen_subset (c : Choices q supply must) {r : ℕ} (hr : r ∈ rows q) :
    must r ⊆ chosen c r := by
  rw [chosen,dif_pos hr]
  exact subset_union_left

theorem optional (c : Choices q supply must) (r : ↥(rows q)) :
    chosen c r \ must r = (c r).val := by
  rw [chosen,dif_pos r.2]
  have sub := (mem_powersetCard.mp (c r).2).1
  ext m
  rw [mem_sdiff,mem_union]
  constructor
  · rintro ⟨h,h'⟩
    exact h.resolve_left h'
  · intro h
    exact ⟨Or.inr h,(mem_sdiff.mp (sub h)).2⟩

theorem actual (c : Choices q supply must) (a : Allocated d q (chosen c) (chosen c))
    {r : ℕ} (hr : r ∈ rows q) {m : ℕ} :
    m ∈ chosen c r ↔ ∃ l, q l = r ∧ d l = m := by
  refine ⟨a.prescribed r hr m,?_⟩
  rintro ⟨l,rfl,rfl⟩
  exact a.supplied l

namespace Stock
variable (st : Stock D W q supply must)
include st

theorem choices_count : Fintype.card (Choices q supply must) = multiplicity q supply must := by
  rw [Fintype.card_pi,multiplicity,← prod_attach (rows q)]
  apply Finset.prod_congr rfl
  intro r _
  rw [Fintype.card_coe,options,card_powersetCard,card_sdiff,inter_eq_left.mpr (st.allowed _ r.2)]

theorem chosen_sub (c : Choices q supply must) {r : ℕ} (hr : r ∈ rows q) :
    chosen c r ⊆ supply r := by
  rw [chosen,dif_pos hr]
  exact union_subset (st.allowed r hr) ((mem_powersetCard.mp (c ⟨r,hr⟩).2).1.trans sdiff_subset)

theorem chosen_card (c : Choices q supply must) {r : ℕ} (hr : r ∈ rows q) :
    (chosen c r).card = (labels q r).card := by
  have size := card_sdiff_add_card_eq_card (chosen_subset c hr)
  rw [optional c ⟨r,hr⟩,(mem_powersetCard.mp (c ⟨r,hr⟩).2).2] at size
  exact size.symm.trans (Nat.sub_add_cancel (st.lower r hr))

theorem assign (c : Choices q supply must) :
    ∃ d, Allocated d q (chosen c) (chosen c) :=
  choose_rows (fun _ _ => Subset.rfl) (fun _ hr => (st.chosen_card c hr).le)
    (fun _ hr => (st.chosen_card c hr).ge)

theorem ordinary {c : Choices q supply must} (a : Allocated d q (chosen c) (chosen c)) :
    Allocated d q supply must :=
  ⟨fun l => st.chosen_sub c (in_rows q l) (a.supplied l),
   fun r hr m hm => a.prescribed r hr m (chosen_subset c hr hm),a.unique⟩

variable {B : Finset ℕ} {c c' : Choices q supply must} {d' : L → ℕ}

/-- A divisor assigned in the first set is read back uniquely from
any larger joined set. It cannot be mistaken for a base class. -/
theorem recover (top : Top D q must) (b : Base D B)
    (a : Allocated d q (chosen c) (chosen c)) (a' : Allocated d' q (chosen c') (chosen c'))
    (sub : join B d q ⊆ join B d' q) {r : ℕ} (hr : r ∈ rows q) :
    chosen c r ⊆ chosen c' r := by
  intro m hm
  obtain ⟨i,rfl,rfl⟩ := (actual c a hr).mp hm
  have hi : d i * q i ∈ join B d q :=
    mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  have pl := st.plan top (st.ordinary a)
  have off := (mem_union.mp (sub hi)).resolve_left (pl.separate b i)
  obtain ⟨j,_,he⟩ := mem_image.mp off
  have eq := recover_outside st.cop (st.base (st.ordinary a') j) (pl.base i)
    (st.outside j) (st.outside i) he
  change d' j * q j = d i * q i at he
  rw [eq] at he
  exact (actual c' a' hr).mpr ⟨j,eq,Nat.mul_right_cancel (Nat.zero_lt_of_lt (pl.large i)) he⟩

theorem recover_choices (top : Top D q must) (b : Base D B)
    (a : Allocated d q (chosen c) (chosen c)) (a' : Allocated d' q (chosen c') (chosen c'))
    (eq : join B d q = join B d' q) : c = c' := by
  funext r
  have same : chosen c r = chosen c' r :=
    Subset.antisymm (st.recover top b a a' eq.subset r.2) (st.recover top b a' a eq.symm.subset r.2)
  apply Subtype.ext
  rw [← optional c r, ← optional c' r,same]

/-- The bound counts irreducible integer sets, each once, with all
three constraints (size, maximum, reciprocal sum) imposed together. -/
theorem count (top : Top D q must) (b : Base D B)
    (real : Realized q) (ess : Essential q) {x : ℕ}
    (hb : ∀ m ∈ B, m ≤ x) (ho : ∀ r ∈ rows q, ∀ m ∈ supply r, m * r ≤ x) :
    multiplicity q supply must ≤
      ((familyAt (B.card + Fintype.card L) x).filter
        fun S => reciprocal B + requiredMass q must ≤ reciprocal S).card := by
  choose d a using st.assign
  let S (c : Choices q supply must) := join B (d c) q
  rw [← st.choices_count, ← card_univ]
  apply card_le_card_of_injOn S
  · intro c _
    have ac := st.ordinary (a c)
    have pl := st.plan top ac
    refine mem_filter.mpr ⟨familyAt_spec.mpr ⟨pl.irreducible b real ess,pl.size b,?_⟩,?_⟩
    · apply Finset.sup_le_iff.mpr
      intro u hu
      rcases mem_union.mp hu with h | h
      · exact hb u h
      · obtain ⟨l,_,rfl⟩ := mem_image.mp h
        exact ho _ (in_rows q l) _ (ac.supplied l)
    · unfold S
      rw [pl.mass b]
      exact add_le_add_right ac.lower_mass _
  · intro c _ c' _ eq
    exact st.recover_choices top b (a c) (a c') eq

/-- Version using only the input data of the digit construction for
the base and its required powers. -/
theorem count_digits {ns : List ℕ} {e : ℕ → ℕ} {mult : ℕ → ℕ → Finset ℕ}
    (period : D = Digits.D e ns) (base : Digits.Ready e mult ns)
    (powers : ∀ n ∈ ns, ∃ r ∈ rows q, n ^ e n ∈ must r)
    (real : Realized q) (ess : Essential q) {x : ℕ}
    (hb : ∀ m ∈ Digits.moduli e mult ns, m ≤ x)
    (ho : ∀ r ∈ rows q, ∀ m ∈ supply r, m * r ≤ x) :
    multiplicity q supply must ≤
      ((familyAt (Digits.count e ns + Fintype.card L) x).filter
        fun S => Digits.mass e mult ns + requiredMass q must ≤ reciprocal S).card := by
  subst D
  rw [← base.card, ← base.reciprocal_eq]
  exact st.count (top_of_powers base.cop powers) base.base real ess hb ho

#print axioms choices_count
#print axioms recover_choices
#print axioms count
#print axioms count_digits

end Stock
end E1189.Chain
end

