import SharpMarginalJoint

/-! # Choosing the sampled selector slots

The input consists of all live selectors. If any live selector has no
eligible prime we use that one slot alone. Otherwise every live selector
can be sampled, because uniqueness and cardinality imply a bijection.
-/
noncomputable section
namespace E1189.SharpMarginal
open Finset
open scoped Classical
set_option maxHeartbeats 1700000
variable {S Q : Type} [Fintype S] [Fintype Q] {W : Q → Type} [∀ q, Fintype (W q)]

structure System (S Q : Type) [Fintype S] [Fintype Q] (W : Q → Type) where
  eligible : S → Q → Prop
  free : S → (q : Q) → Finset (W q)
  pos : 0 < Fintype.card Q
  slots : Fintype.card Q ≤ Fintype.card S
  unique : ∀ s t q, eligible s q → eligible t q → s = t
  enough : ∀ s q, eligible s q → 1 ≤ (free s q).card
  spare : ∀ s q, ¬eligible s q → 4*Fintype.card Q + 1 ≤ (free s q).card

namespace System
variable (A : System S Q W)

def empty : Finset S := univ.filter fun s => ∀ q, ¬ A.eligible s q

def sample : Finset S := if h : A.empty.Nonempty then {h.choose} else univ

omit [∀ q, Fintype (W q)] in
theorem nonempty : A.sample.Nonempty := by
  unfold sample
  split
  · exact singleton_nonempty _
  · apply card_pos.mp
    rw [card_univ]
    exact A.pos.trans_le A.slots

omit [∀ q, Fintype (W q)] in
theorem no_empty (s : ↥A.sample) (q : Q) (hs : A.eligible s q) : ¬ A.empty.Nonempty := by
  intro he
  have mem : (s.val : S) = he.choose := by
    have hset : A.sample = {he.choose} := dif_pos he
    exact mem_singleton.mp (show (s.val : S) ∈ ({he.choose} : Finset S) from hset ▸ s.property)
  exact (mem_filter.mp he.choose_spec).2 q (mem ▸ hs)

omit [∀ q, Fintype (W q)] in
theorem bijection (h : ¬ A.empty.Nonempty) :
    ∃ f : S → Q, Function.Bijective f ∧ ∀ s q, A.eligible s q ↔ f s = q := by
  have all (s : S) : ∃ q, A.eligible s q := by
    by_contra! hn
    exact h ⟨s,mem_filter.mpr ⟨mem_univ _,hn⟩⟩
  choose f hf using all
  have inj : Function.Injective f := by
    intro s t eq
    exact A.unique s t _ (hf s) (eq.symm ▸ hf t)
  have sur : Function.Surjective f := by
    have full : univ.image f = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [card_image_of_injective _ inj,card_univ,card_univ]
      exact A.slots
    intro q
    have mem : q ∈ univ.image f := full.symm ▸ mem_univ q
    obtain ⟨s,_,hit⟩ := mem_image.mp mem
    exact ⟨s,hit⟩
  refine ⟨f,⟨inj,sur⟩,fun s q => ⟨fun hs => ?_,fun eq => eq ▸ hf s⟩⟩
  obtain ⟨t,rfl⟩ := sur q
  exact congrArg f (A.unique s t _ hs (hf t))

omit [∀ q, Fintype (W q)] in
theorem one_prime (s : ↥A.sample) {q r : Q} (hq : A.eligible s q) (hr : A.eligible s r) :
    q = r := by
  obtain ⟨f,_,he⟩ := A.bijection (A.no_empty s q hq)
  exact ((he s q).mp hq).symm.trans ((he s r).mp hr)

omit [∀ q, Fintype (W q)] in
theorem full (s : ↥A.sample) (q : Q) (he : A.eligible s q) :
    Fintype.card ↥A.sample = Fintype.card Q := by
  have h := A.no_empty s q he
  obtain ⟨f,bij,_⟩ := A.bijection h
  rw [Fintype.card_coe,sample,dif_neg h,card_univ]
  exact Fintype.card_congr (Equiv.ofBijective f bij)

omit [∀ q, Fintype (W q)] in
theorem extra (h : Fintype.card Q < Fintype.card S) (s : ↥A.sample) (q : Q) :
    ¬ A.eligible s q := by
  intro he
  obtain ⟨f,bij,_⟩ := A.bijection (A.no_empty s q he)
  exact h.not_ge (Fintype.card_le_of_injective f bij.1)

def choice (q : Q) : Local ↥A.sample (W q) (Fintype.card Q) where
  eligible s := A.eligible s q
  free s := A.free s q
  pos := A.pos
  slots := by rw [Fintype.card_coe];exact card_pos.mpr A.nonempty
  unique s t hs ht := Subtype.ext (A.unique _ _ _ hs ht)
  full s he := A.full s q he
  enough s := A.enough s q
  spare s := A.spare s q

abbrev Space := Outcome ↥A.sample W

def law (y : A.Space) : ℚ := joint A.choice y

theorem law_norm : ∑ y, A.law y = 1 :=
  joint_norm A.choice (by rw [Fintype.card_coe];exact card_pos.mpr A.nonempty)

theorem law_nn (y : A.Space) : 0 ≤ A.law y := joint_nn A.choice y

theorem law_free {y : A.Space} (h : 0 < A.law y) (q : Q) : y.2 q ∈ A.free y.1 q :=
  joint_free A.choice h q

theorem law_cap (q : Q) (v : W q) (mark : A.Space → ℚ)
    (one : ∀ y, mark y ≤ 1) (support : ∀ y, y.2 q ≠ v → mark y = 0) :
    (∑ y, A.law y * mark y) ≤ 1 / Fintype.card Q :=
  joint_upper A.choice q v mark one support

theorem law_loss (q : Q) (v : W q) (mark : A.Space → ℚ)
    (one : ∀ y, mark y ≤ 1) (support : ∀ y, y.2 q ≠ v → mark y = 0)
    (hit : Fintype.card Q < Fintype.card S ∨
      ∀ s, A.eligible s q → 2 ≤ (A.free s q).card) :
    (∑ y, A.law y * mark y) ≤ 3/4 * (1 / Fintype.card Q) := by
  apply joint_loss A.choice q v mark one support
  intro s hs
  rcases hit with lt|h
  · exact (A.extra lt s q hs).elim
  · exact h s hs

#print axioms law_norm
#print axioms law_cap
#print axioms law_loss
end System
end E1189.SharpMarginal
