import Allocate
import Digits

/-! # Occupying each top prime power is enough for allocation -/
namespace E1189.Chain
open Finset
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {L : Type} [Fintype L] {D W : ℕ} {d q : L → ℕ}
variable {supply must : ℕ → Finset ℕ}

variable {ns : List ℕ} {e : ℕ → ℕ} {mult : ℕ → ℕ → Finset ℕ}

theorem top_of_powers (pair : ns.Pairwise Nat.Coprime)
    (powers : ∀ n ∈ ns, ∃ r ∈ rows q, n ^ e n ∈ must r) :
    Top (Digits.D e ns) q must := by
  intro z hz
  apply Int.natCast_dvd.mpr
  induction ns with
  | nil => simp [Digits.D]
  | cons n ns ih =>
    obtain ⟨co,tail⟩ := List.pairwise_cons.mp pair
    have left := ih tail (fun p hp => powers p (List.mem_cons_of_mem _ hp))
    obtain ⟨r,hr,hn⟩ := powers n List.mem_cons_self
    have right := Int.natCast_dvd.mp (hz r hr _ hn)
    exact ((Digits.cop_D co).pow_left (e n)).symm.mul_dvd_of_dvd_of_dvd left right

/-- From numerical supply, prime powers and an outside label cover to
the original finite-set formulation, with a bound on the maximum and mass. -/
theorem Stock.digits (st : Stock (Digits.D e ns) W q supply must)
    (base : Digits.Ready e mult ns)
    (powers : ∀ n ∈ ns, ∃ r ∈ rows q, n ^ e n ∈ must r)
    (real : Realized q) (ess : Essential q) {x : ℕ}
    (hb : ∀ m ∈ Digits.moduli e mult ns, m ≤ x)
    (ho : ∀ r ∈ rows q, ∀ m ∈ supply r, m * r ≤ x) :
    ∃ S, Irred S ∧ S.card = Digits.count e ns + Fintype.card L ∧ S.sup id ≤ x ∧
      Digits.mass e mult ns + requiredMass q must ≤ reciprocal S := by
  rw [← base.card,← base.reciprocal_eq]
  exact st.realize (top_of_powers base.cop powers) base.base real ess hb ho

#print axioms top_of_powers
#print axioms Stock.digits
end E1189.Chain

