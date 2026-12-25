import JointExtra

/-! # The exact number and cost of the designated extra triggers -/
noncomputable section
namespace E1189.Joint.Extra
open Finset Sharp
open scoped Classical
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

variable {H L : Type} [Fintype H] [Fintype L] {N : ℕ → ℕ} {w : ℕ → ℚ}
variable {R : ℕ}

/-- One row for each prescribed gate vector, one block per prime in
the top group, and one label for every forbidden color at that prime. -/
abbrev Labels (N : ℕ → ℕ) (top c : H → ℕ) (R : ℕ) :=
  Σ v : H, Fin (N (top v)) × Fin (R - c v)

abbrev Axis (N : ℕ → ℕ) := Σ i : ℕ, Fin (N i)

def coord (top c : H → ℕ) (l : Labels N top c R) : Axis N :=
  ⟨top l.1,l.2.1⟩

def target (N : ℕ → ℕ) (w : ℕ → ℚ) (top c : H → ℕ) (R : ℕ) (v : H) :=
  price N w (top v) * ((R:ℚ) - c v)

theorem stock (top c : H → ℕ) (count : ∀ v, c v ≤ R) :
    (∑ l : Labels N top c R, w (coord top c l).1) =
      ∑ v, target N w top c R v := by
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun v _ => ?_
  simp only [coord,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_mul,Nat.cast_sub (count v),target,price]
  ring

theorem total (N : ℕ → ℕ) (top c : H → ℕ) (R : ℕ) :
    Fintype.card (Labels N top c R) = ∑ v, N (top v) * (R - c v) := by
  simp only [Labels,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]

theorem stock_of_equiv (top c : H → ℕ) (count : ∀ v, c v ≤ R)
    (a : L → Axis N) (e : L ≃ Labels N top c R)
    (group : ∀ l, (a l).1 = (coord top c (e l)).1) :
    (∑ l, w (a l).1) = ∑ v, target N w top c R v := by
  rw [← stock top c count]
  exact Fintype.sum_equiv e _ _ fun l => congrArg w (group l)

/-- A charge count by actual prime, restricted to the active groups.
This counts all labels, even when some hit the same residue. -/
def bin (a : L → Axis N) (s : Finset L) (j : ℕ) (p : Fin (N j)) :=
  s.filter fun l => a l = ⟨j,p⟩

theorem sum_bins (a : L → Axis N) (s : Finset L) (T : Finset ℕ) :
    (∑ j ∈ T, w j * ∑ p, ((bin a s j p).card:ℚ)) =
    ∑ l ∈ s with (a l).1 ∈ T, w (a l).1 := by
  let U := T.sigma (fun j => (univ : Finset (Fin (N j))))
  have e : s.filter (fun l => (a l).1 ∈ T) = s.filter (fun l => a l ∈ U) := by
    ext l
    simp [U]
  rw [e,←sum_fiberwise_eq_sum_filter s U a (fun l => w (a l).1)]
  unfold U
  rw [sum_sigma]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun p _ => ?_
  change w j * ((bin a s j p).card:ℚ) = ∑ l ∈ bin a s j p, w (a l).1
  trans ∑ _ ∈ bin a s j p, w j
  · rw [sum_const,nsmul_eq_mul,mul_comm]
  exact sum_congr rfl fun l hl => congrArg w (congrArg Sigma.fst (mem_filter.mp hl).2).symm

#print axioms stock
#print axioms total
#print axioms stock_of_equiv
#print axioms sum_bins
end E1189.Joint.Extra
