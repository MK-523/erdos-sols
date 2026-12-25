import SharpIsolation
import SharpMomentGrid
import SharpMomentPack
noncomputable section
namespace E1189.Sharp
open Finset
open scoped Classical
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {R D M i : ℕ} {F : Finset (Finset ℕ)} {T S : Finset ℕ} {d : ℕ → ℕ}
variable {σ b ε : ℚ}

open SharpMoment SharpMoment.Test
variable {Q L : Type} [Fintype Q] [DecidableEq Q] {W : Q → Type} [∀ q, Fintype (W q)]
variable {x : ℚ}

/-- One grid test after fixing the base, the gate vector and the large selectors.
The medium group experiment includes its own random selector. -/
structure Trial (Q L : Type) [Fintype Q] [DecidableEq Q]
    (W : Q → Type) [∀ q, Fintype (W q)] (F : Finset (Finset ℕ)) (R : ℕ) (x : ℚ) where
  n : Q → ℕ
  f : ∀ q, W q → ℚ
  nonneg : ∀ q v, 0 ≤ f q v
  norm : ∀ q, ∑ v, f q v = 1
  tests : Finset ℕ → Test Q L W
  live : Finset ℕ → Finset L
  pack : ∀ S ∈ F, (tests S).Pack n (R^(S.card-1)) x
  marginal : ∀ S ∈ F, ∀ l ∈ (tests S).labels, ∀ q ∈ (tests S).supp l,
    (∑ v, f q v * (tests S).mark l q v) ≤ atom n q
  good : Finset (∀ q, W q)
  tail : 1 - 1/x^5 ≤ ∑ w ∈ good, wt f w

namespace Trial

variable (a : Trial Q L W F R x)

def massAt (w : ∀ q, W q) (S : Finset ℕ) := (a.tests S).active (a.live S) w

def passed (w : ∀ q, W q) (S : Finset ℕ) :=
  (a.tests S).labels.filter fun l => l ∈ a.live S ∧ (a.tests S).event l w = 1

theorem first (S : Finset ℕ) (hs : S ∈ F) :
    ∑ w, wt a.f w * a.massAt w S ≤ (R:ℚ)^(S.card-1) := by
  simpa only [Nat.cast_pow,massAt] using
    (a.pack S hs).first (a.live S) a.nonneg a.norm (a.marginal S hs)

theorem positive (w : ∀ q, W q) (S : Finset ℕ) (_ : S ∈ F) : 0 ≤ a.massAt w S := by
  refine sum_nonneg fun l _ => ?_
  split
  · exact prod_nonneg fun j _ => (a.tests S).nn l j _
  exact le_rfl

theorem dominated (w : ∀ q, W q) (S : Finset ℕ) :
    ((a.passed w S).card:ℚ) ≤ a.massAt w S := by
  have le : ∑ _ ∈ a.passed w S, (1:ℚ) ≤ a.massAt w S := by
    unfold passed massAt active
    rw [sum_filter]
    apply sum_le_sum
    intro l _
    split
    · next h => rw [if_pos h.1,h.2]
    split
    · exact prod_nonneg fun j _ => (a.tests S).nn l j _
    exact le_rfl
  simpa using le

def HitsGrid (T : Finset ℕ) (d : ℕ → ℕ) : Prop :=
  ∀ w ∈ a.good, ∃ t, GridCovered T d F (a.passed w) t

theorem hit_bound (sub : ∀ S ∈ F, S ⊆ T)
    (ht : ∀ j ∈ T, 0 < d j) (hit : a.HitsGrid T d) (w : ∀ q, W q) (hw : w ∈ a.good) :
    1 ≤ ∑ S ∈ F, a.massAt w S / volume d S := by
  obtain ⟨t,h⟩ := hit w hw
  apply (grid_inequality (a.passed w) t sub ht h).trans
  apply sum_le_sum
  exact fun S _ => div_le_div_of_nonneg_right (a.dominated w S)
    (prod_nonneg fun _ _ => Nat.cast_nonneg _)

theorem average (sub : ∀ S ∈ F, S ⊆ T)
    (ht : ∀ j ∈ T, 0 < d j) (hit : a.HitsGrid T d) : CoversGrid F R (1/x^5) d :=
  grid_average (wt a.f) a.massAt a.good (wt_nn a.nonneg) a.positive a.tail
    (a.hit_bound sub ht hit) a.first

def Missing (S : Finset ℕ) (l : L) : Prop := l ∉ a.live S ∨
    ∃ q ∈ (a.tests S).supp l, (∑ v, a.f q v * (a.tests S).mark l q v) ≤ 3/4 * atom a.n q

theorem intact (hr : 0 < R) (ht : T ∈ F) (common : ∀ S ∈ F, i ∈ S)
    (sub : ∀ S ∈ F, S ⊆ T) (eq : d i = C F i)
    (rest : ∀ j ∈ T, j ≠ i → R ≤ d j)
    (hx : 2 ≤ x) (size : volume d T ≤ x) (hit : a.HitsGrid T d) :
    ∀ l ∈ (a.tests T).labels, ¬a.Missing T l := by
  intro l hl bad
  have deficit := (a.pack T ht).deficit (a.live T) a.nonneg a.norm (a.marginal T ht) hl bad
  rw [Nat.cast_pow] at deficit
  have dd : ∀ j ∈ T, 0 < d j := by
    intro j hj
    by_cases e : j = i
    · rw [e,eq,all_touch common]
      exact card_pos.mpr ⟨_,ht⟩
    exact hr.trans_le (rest j hj e)
  have loss := grid_average_loss (wt a.f) a.massAt a.good (wt_nn a.nonneg)
    a.positive a.tail (a.hit_bound sub dd hit) a.first ht deficit
  exact no_loss hr ht common sub eq rest (loss_small hx size) (le_sub_iff_add_le.mpr loss)

#print axioms average
#print axioms intact
end Trial
end E1189.Sharp
