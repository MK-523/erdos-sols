import SharpSettings
import JointHits
noncomputable section
namespace E1189.Joint
open Finset SharpMoment SharpMoment.Test SharpMarginal Sharp
open scoped Classical
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
variable {J I : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
variable {S Q : J → Type} [∀ j, Fintype (S j)] [∀ j, Fintype (Q j)]
variable {W : Sigma Q → Type} [∀ z, Fintype (W z)]
variable {x R D A U r : ℕ}
namespace Book
variable (b : Book I Q) (a : ∀ j, System (S j) (Q j) (fun q => W ⟨j,q⟩))
  (f : ℕ → ∀ z, W z) (live : Finset ℕ)
variable {F : Finset (Finset ℕ)} {T : Finset ℕ}
variable {b : Book I Q} (h : b.Parameters D A R x U r)
variable {sel : ℕ → I} {d : ℕ → ℕ} {w : I → ℕ} {group : I → ℕ}

/-- A uniform numerical budget with no eligible-index dependence in the sum.
Off-slot widths dominate lo. Eligible primes contribute at most one each. -/
structure Room (I : Type) [Fintype I] (D U m : ℕ) (lo : I → ℕ) : Prop where
  degree : 0 < D
  size : ∀ i, 0 < lo i
  budget : ∀ i, (1 / (lo i:ℚ)) * ((↑(U^2:ℕ):ℚ) *
    (1 + ((m:ℚ) + ∑ j, 1 / (lo j:ℚ)))^D) ≤ 1 / (4 * (D:ℚ))

theorem Room.fit {lo : I → ℕ} {m : ℕ} (hr : Room I D U m lo)
    (E : Finset I) (card : E.card ≤ m) (other : ∀ i ∉ E, lo i ≤ w i)
    (i : I) (hi : i ∉ E) :
    1 / (w i : ℚ) * ((↑(U^2:ℕ):ℚ) *
      (1 + ∑ j, SharpAvoid.charge (fun k => Fin (w k)) E j)^D) ≤ 1 / (4 * (D:ℚ)) := by
  let g j := SharpAvoid.charge (fun k => Fin (w k)) E j
  have cm (j : I) : g j ≤ (if j ∈ E then (1:ℚ) else 0) + 1 / (lo j:ℚ) := by
    by_cases l : j ∈ E
    · simp only [g,SharpAvoid.charge,if_neg (not_not.mpr l),if_pos l]
      exact le_add_of_nonneg_right (div_nonneg zero_le_one (Nat.cast_nonneg _))
    simp only [g,SharpAvoid.charge,if_pos l,if_neg l,Fintype.card_fin,zero_add]
    exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (hr.size j)) (Nat.cast_le.mpr (other j l))
  have s := sum_le_sum (s:=univ) (fun j _ => cm j)
  rw [sum_add_distrib,sum_boole] at s
  simp only [filter_mem_eq_inter,univ_inter] at s
  have charge : ∑ j, g j ≤ (m:ℚ) + ∑ j, 1 / (lo j:ℚ) :=
    s.trans (add_le_add_left (Nat.cast_le.mpr card) _)
  have nn : 0 ≤ ∑ j, g j := sum_nonneg fun j _ => SharpAvoid.charge_nn E j
  have base := add_nonneg zero_le_one nn
  apply le_trans _ (hr.budget i)
  apply mul_le_mul (one_div_le_one_div_of_le (Nat.cast_pos.mpr (hr.size i))
    (Nat.cast_le.mpr (other i hi))) _ (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg base _))
    (div_nonneg zero_le_one (Nat.cast_nonneg _))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ base (add_le_add_right charge _) _)
    (Nat.cast_nonneg _)

structure Selection (b : Book I Q) (T : Finset ℕ) (F : Finset (Finset ℕ))
    (sel : ℕ → I) (d : ℕ → ℕ) (w lo : I → ℕ) (m : ℕ) : Prop where
  small : T.card ≤ m
  inj : Set.InjOn sel ↑T
  size : ∀ j ∈ T, w (sel j) = d j
  wide : ∀ i ∉ T.image sel, lo i ≤ w i
  sub : ∀ S ∈ F, S ⊆ T
  occurs : ∀ l ∈ b.labels, b.lg l ⊆ T.image sel → ∃ S ∈ F, S.image sel = b.lg l

variable {lo : I → ℕ} {m : ℕ}

theorem Selection.inj_on (c : Selection b T F sel d w lo m) :
    ∀ t ∈ F, Set.InjOn sel ↑t :=
  fun t ht => c.inj.mono (show (↑t : Set ℕ) ⊆ ↑T from c.sub _ ht)

def window (hr : Room I D U m lo) (c : Selection b T F sel d w lo m)
    (value : ℕ → I → ℕ) (y : SharpMarginal.Joint a)
    (hy : y ∈ b.clear a f U) :
    Fibre I ℕ T d F ((experiment a f live h F sel c.inj_on).trial.passed y) where
  widths := w
  labels := b.passed a f live y
  supp := b.lg
  value := value
  sel := sel
  inj := c.inj
  size := c.size
  nonempty i hi := (hr.size i).trans_le (c.wide i hi)
  matchRow l hl sub := by
    obtain ⟨t,ht,e⟩ := c.occurs l (mem_filter.mp hl).1 sub
    exact ⟨t,ht,pass_of a f live h c.inj_on hl e.symm,e⟩
  bound := U^2
  degree := D
  pos := hr.degree
  arity l hl := h.degree l (mem_filter.mp hl).1
  mult := b.capped a f live hy
  room := hr.fit _ (card_image_le.trans c.small) c.wide

end Book
end E1189.Joint
