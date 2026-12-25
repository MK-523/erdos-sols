import SharpRigid
import SharpTrigger
import SharpAvoidMultiplicity

/-! # Large selectors after an arbitrary reassignment
This step assumes the passing labels with the multiplicity and free-space
budgets at the test slots. A cover by these labels outside the gate row
forces all selector and gate cardinalities and their common orientation.
-/
noncomputable section
namespace E1189.SharpSlots
open SharpAvoid Finset
open scoped Classical
set_option maxHeartbeats 2800000

structure Block (S Q G : Type) [Fintype S] [Fintype Q] (R : ℕ) where
  D : Type
  V : D → Type
  W : Q → Type
  [fw : ∀ q, Fintype (W q)]
  a : Q → ℕ
  rows : ∀ q, SharpTrigger.Data D (W q) V (a q) R
  pattern : S × G → ∀ d, V d
  inject : Function.Injective pattern
  pos : 0 < Fintype.card Q
  slots : Fintype.card Q ≤ Fintype.card S

namespace Block
variable {S Q G : Type} [Fintype S] [Fintype Q] {R : ℕ}
attribute [instance] fw

def localData (A : Block S Q G R) : Local S Q G where
  eligible s g q := (A.rows q).eligible (A.pattern (s,g))
  pos := A.pos
  slots := A.slots
  unique := by
    intro s g t h q u v
    exact Prod.mk.inj (A.inject ((A.rows q).unique u v))

def values (A : Block S Q G R) (s : S) (g : G) (q : Q) (E : Finset (A.W q)) :=
  (A.rows q).free (A.pattern (s,g)) E

theorem enough (A : Block S Q G R) (s : S) (g : G) (q : Q) (E : Finset (A.W q))
    (none : ¬ A.localData.activates s g)
    (ok : 3 * E.card < 3*R + A.a q) : (A.values s g q E).Nonempty := by
  have h := (A.rows q).inactive (s:=A.pattern (s,g)) E (fun elig => none ⟨q,elig⟩)
  apply card_pos.mp
  unfold values
  omega
end Block

structure Test {J : Type} [Fintype J] [DecidableEq J]
    (W : J → Type) [∀ j, Fintype (W j)] where
  D : ℕ
  M : ℕ
  labels : Finset ℕ
  supp : ℕ → Finset J
  mark : ℕ → ∀ i, W i → Prop
  single : ∀ e ∈ labels, ∀ i ∈ supp e, ∀ a b : W i, mark e i a → mark e i b → a = b
  pos : 0 < D
  arity : ∀ e ∈ labels, (supp e).card ≤ D
  used : ∀ e ∈ labels, (supp e).Nonempty
  mult : SharpMoment.Multiplicity labels supp M
  room : ∀ i, (1 / (Fintype.card (W i) : ℚ)) *
      (M * (1 + ∑ j, charge W ∅ j)^D) ≤ 1 / (4 * (D:ℚ))
  covered : ∀ x : ∀ i, W i, ∃ e ∈ labels, ∀ i ∈ supp e, mark e i (x i)

theorem Test.impossible {J : Type} [Fintype J] [DecidableEq J]
    {W : J → Type} [∀ j, Fintype (W j)] (h : Test W)
    (ne : ∀ i, Nonempty (W i)) : False := by
  obtain ⟨e,he,empty,_⟩ := gridOfMultiplicity h.labels h.supp h.mark ∅
    (fun i _ => ne i) h.single h.pos h.arity h.mult (fun i _ => h.room i) h.covered
    (fun _ h => (notMem_empty _ h).elim)
  obtain ⟨i,hi⟩ := h.used e he
  exact notMem_empty i (empty hi)

end E1189.SharpSlots
