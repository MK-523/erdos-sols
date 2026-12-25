import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Basic

/-!
# Saturation of gate patterns

Each of finitely many groups has its own gate alphabet. A full gate value
is one at which every surviving selector pattern in that group has an
eligible prime. We use only the hypothesis that a gate has at most one
such value. A cardinality lower bound specified using an arbitrary initial
designation then forces existence at every gate, and identifies the full
set of missed gate patterns.
-/

namespace E1189.Gates

variable {ι : Type} [Fintype ι] {α : ι → Type} [∀ i, Fintype (α i)]

def two (full : ∀ i, α i → Prop) (w : ∀ i, α i) : Prop :=
  ∃ i j : ι, i ≠ j ∧ full i (w i) ∧ full j (w j)

noncomputable def designated (z : ∀ i, α i) : Finset (∀ i, α i) := by
  classical
  exact Finset.univ.filter (two (fun i x => x = z i))

@[simp] theorem mem_designated {z w : ∀ i, α i} :
    w ∈ designated z ↔ two (fun i x => x = z i) w := by
  classical
  simp [designated]

/-- Relabelling the designated values preserves the pattern count. -/
theorem count_le (z z' : ∀ i, α i) :
    (designated z).card ≤ (designated z').card := by
  classical
  let swap : (∀ i, α i) → (∀ i, α i) :=
    fun w i => Equiv.swap (z i) (z' i) (w i)
  apply Finset.card_le_card_of_injOn swap
  · intro w hw
    obtain ⟨i,j,hij,hi,hj⟩ := mem_designated.mp hw
    apply mem_designated.mpr
    refine ⟨i,j,hij,?_,?_⟩
    · change Equiv.swap (z i) (z' i) (w i) = z' i
      rw [hi, Equiv.swap_apply_left]
    · change Equiv.swap (z j) (z' j) (w j) = z' j
      rw [hj, Equiv.swap_apply_left]
  · intro w _ w' _ he
    funext i
    exact (Equiv.swap (z i) (z' i)).injective (congrFun he i)

theorem count_eq (z z' : ∀ i, α i) :
    (designated z).card = (designated z').card :=
  Nat.le_antisymm (count_le z z') (count_le z' z)

/-- A pattern attaining exactly any prescribed pair of positions. -/
theorem exact_pair [∀ i, Nontrivial (α i)] (z : ∀ i, α i)
    (i j : ι) (h : i ≠ j) :
    ∃ w ∈ designated z, ∀ k, w k = z k ↔ k = i ∨ k = j := by
  classical
  let w : ∀ k, α k := fun k =>
    if k = i ∨ k = j then z k else Classical.choose (exists_ne (z k))
  have hw (k : ι) : w k = z k ↔ k = i ∨ k = j := by
    unfold w
    split
    next ht => exact iff_of_true rfl ht
    next hf => exact iff_of_false (Classical.choose_spec (exists_ne (z k))) hf
  exact ⟨w, mem_designated.mpr
    ⟨i,j,h,(hw i).mpr (Or.inl rfl),(hw j).mpr (Or.inr rfl)⟩,hw⟩

/-- In particular the missed family contains every pattern having
exactly two full gate values. The bound uses any given designation z. -/
theorem saturation [Nontrivial ι] [∀ i, Nontrivial (α i)]
    (z : ∀ i, α i) (full : ∀ i, α i → Prop) (missed : Finset (∀ i, α i))
    (unique : ∀ i a b, full i a → full i b → a = b)
    (lower : (designated z).card ≤ missed.card)
    (covered : ∀ w ∈ missed, two full w) :
    (∀ i, ∃! a, full i a) ∧
    (∀ w, w ∈ missed ↔ two full w) ∧
    missed.card = (designated z).card ∧
    (∀ i j, i ≠ j → ∃ w ∈ missed, ∀ k, full k (w k) ↔ k = i ∨ k = j) := by
  classical
  have can (i : ι) : ∃ a : α i, ∀ x, full i x → x = a := by
    by_cases h : ∃ x, full i x
    · obtain ⟨a,ha⟩ := h
      exact ⟨a,fun x hx => unique i x a hx ha⟩
    · exact ⟨z i,fun x hx => (h ⟨x,hx⟩).elim⟩
  let d : ∀ i, α i := fun i => Classical.choose (can i)
  have extend (i : ι) (x : α i) : full i x → x = d i :=
    Classical.choose_spec (can i) x
  have sub : missed ⊆ designated d := by
    intro w hw
    obtain ⟨i,j,hij,hi,hj⟩ := covered w hw
    exact mem_designated.mpr ⟨i,j,hij,extend i _ hi,extend j _ hj⟩
  have eq := Finset.eq_of_subset_of_card_le sub ((count_le d z).trans lower)
  have all (i : ι) : full i (d i) := by
    obtain ⟨j,hji⟩ := exists_ne i
    obtain ⟨w,hw,hw'⟩ := exact_pair d i j (Ne.symm hji)
    obtain ⟨a,b,hab,ha,hb⟩ := covered w (eq.symm ▸ hw)
    rcases (hw' a).mp (extend a _ ha) with rfl | rfl
    · rwa [← extend a _ ha]
    · rcases (hw' b).mp (extend b _ hb) with rfl | rfl
      · rwa [← extend b _ hb]
      · exact (hab rfl).elim
  have iff_d (i : ι) (x : α i) : full i x ↔ x = d i :=
    ⟨extend i x,fun h => h.symm ▸ all i⟩
  refine ⟨fun i => ⟨d i, all i, extend i⟩, ?_, ?_, ?_⟩
  · intro w
    rw [eq, mem_designated]
    simp only [two, iff_d]
  · rw [eq, count_eq d z]
  · intro i j hij
    obtain ⟨w,hw,hw'⟩ := exact_pair d i j hij
    exact ⟨w, eq.symm ▸ hw,fun k => (iff_d k _).trans (hw' k)⟩

#print axioms saturation
end E1189.Gates
