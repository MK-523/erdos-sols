import SharpCharge
noncomputable section
namespace E1189.Sharp
open Finset
open scoped Classical
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {R D M i : ℕ} {F : Finset (Finset ℕ)} {T S : Finset ℕ} {d : ℕ → ℕ}
variable {σ b ε : ℚ}

variable {N : ℕ → ℕ} {w : ℕ → ℚ} {L : ℚ}

/-- The normalized price for a group is its size times the price per trigger. -/
def price (N : ℕ → ℕ) (w : ℕ → ℚ) (j : ℕ) : ℚ := w j * N j

structure Pattern (N : ℕ → ℕ) (w : ℕ → ℚ) (M R D : ℕ) (σ ε : ℚ) where
  active : Finset ℕ
  top : ℕ
  selected : top ∈ active
  priority : ∀ j ∈ active, j ≠ top → price N w top ≤ price N w j * σ
  supports : Finset (Finset ℕ)
  count : supports.card ≤ M
  shape : ∀ S ∈ supports, S.Nonempty ∧ S.card ≤ D ∧ S ⊆ active
  /-- Number of remaining values and number of available extra triggers, per prime. -/
  free : (j : ℕ) → Fin (N j) → ℕ
  extra : (j : ℕ) → Fin (N j) → ℕ
  residual : ∀ j ∈ active, ∀ p, R ≤ free j p + extra j p
  depth : ℕ → ℕ
  upper : ∀ j ∈ active, ∀ p, free j p ≤ depth j
  grid : (∀ j ∈ active, 0 < depth j) → CoversGrid supports R ε depth

namespace Pattern
variable (a : Pattern N w M R D σ ε)

def cost (j : ℕ) := w j * ∑ p, (a.extra j p : ℚ)
def spent := ∑ j ∈ a.active, a.cost j
def need := price N w a.top * (R - (C a.supports a.top : ℚ))

theorem local_cost (wp : ∀ j, 0 < w j) (j : ℕ) (mem : j ∈ a.active) :
    price N w j * (R - (a.depth j : ℚ)) ≤ a.cost j := by
  rw [price,mul_assoc,cost]
  apply mul_le_mul_of_nonneg_left _ (wp j).le
  have h : ∀ p : Fin (N j), (R:ℚ) - a.depth j ≤ a.extra j p := by
    intro p
    have ht := a.residual j mem p
    have le := a.upper j mem p
    exact sub_le_iff_le_add.mpr (by exact_mod_cast (show R ≤ a.extra j p + a.depth j by omega))
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    (sum_le_sum (s:=univ) (fun p _ => h p))

theorem cost_nonneg (wp : ∀ j, 0 < w j) (j : ℕ) : 0 ≤ a.cost j :=
  mul_nonneg (wp j).le (sum_nonneg fun _ _ => Nat.cast_nonneg _)

theorem cost_le (wp : ∀ j, 0 < w j) {j : ℕ} (mem : j ∈ a.active) :
    a.cost j ≤ a.spent := single_le_sum (fun k _ => a.cost_nonneg wp k) mem

theorem price_pos (np : ∀ j, 0 < N j) (wp : ∀ j, 0 < w j) (j : ℕ) :
    0 < price N w j := mul_pos (wp j) (Nat.cast_pos.mpr (np j))

theorem forced (cfg : Settings M R D σ b ε) (np : ∀ j, 0 < N j) (wp : ∀ j, 0 < w j)
    (afford : a.spent ≤ a.need) : a.depth a.top ≤ C a.supports a.top := by
  apply pivot_count cfg a.count a.shape a.grid
  intro j hj ne
  by_contra! low
  have big := a.priority j hj ne
  have pp := price_pos np wp j
  have diff : price N w a.top * R < price N w j * (R - (a.depth j:ℚ)) := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right big (Nat.cast_nonneg R))
    rw [mul_assoc]
    apply mul_lt_mul_of_pos_left _ pp
    linarith only [low]
  have budget := (a.local_cost wp j hj).trans ((a.cost_le wp hj).trans afford)
  exact diff.not_ge (budget.trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg _)) (price_pos np wp a.top).le))

theorem necessary (cfg : Settings M R D σ b ε) (np : ∀ j, 0 < N j) (wp : ∀ j, 0 < w j) :
    a.need ≤ a.spent := by
  rcases le_total a.need a.spent with h|h
  · exact h
  apply le_trans _ ((a.local_cost wp _ a.selected).trans (a.cost_le wp a.selected))
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (Nat.cast_le.mpr (a.forced cfg np wp h)) _) (price_pos np wp _).le

theorem tight (cfg : Settings M R D σ b ε) (np : ∀ j, 0 < N j) (wp : ∀ j, 0 < w j)
    (afford : a.spent ≤ a.need) (p : Fin (N a.top)) :
    a.free a.top p = C a.supports a.top ∧ a.extra a.top p + C a.supports a.top = R := by
  have le (p : Fin (N a.top)) := (a.upper _ a.selected p).trans (a.forced cfg np wp afford)
  have h (p : Fin (N a.top)) : (R:ℚ) - C a.supports a.top ≤ a.extra a.top p := by
    have ht := a.residual _ a.selected p
    have hl := le p
    exact sub_le_iff_le_add.mpr (by
      exact_mod_cast (show R ≤ a.extra a.top p + C a.supports a.top by omega))
  have ub := (a.cost_le wp a.selected).trans afford
  rw [cost,need,price,mul_assoc] at ub
  have e := le_of_mul_le_mul_left ub (wp a.top)
  have t := sum_eq_sum_iff_of_le (s:=univ) (fun p _ => h p)
  have u := t.mp (le_antisymm (sum_le_sum fun q _ => h q) (by
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using e)) p (mem_univ p)
  have final : R = a.extra a.top p + C a.supports a.top := by
    exact_mod_cast (sub_eq_iff_eq_add.mp u)
  have := a.residual _ a.selected p
  have lt := le p
  omega

theorem paid_eq (cfg : Settings M R D σ b ε) (np : ∀ j, 0 < N j) (wp : ∀ j, 0 < w j)
    (afford : a.spent ≤ a.need) {j : ℕ} (hj : j ∈ a.active) (ne : j ≠ a.top)
    (p : Fin (N j)) : a.extra j p = 0 ∧ R ≤ a.free j p := by
  have top := a.forced cfg np wp afford
  have a1 : a.need ≤ a.cost a.top := by
    apply le_trans _ (a.local_cost wp _ a.selected)
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (Nat.cast_le.mpr top) _) (price_pos np wp _).le
  have left : a.cost j + a.cost a.top ≤ a.spent := by
    rw [spent,← sum_erase_add _ _ a.selected]
    exact add_le_add_left (single_le_sum (fun j _ => a.cost_nonneg wp j)
      (mem_erase.mpr ⟨ne,hj⟩)) _
  have cj : a.cost j ≤ 0 := by linarith only [left,a1,afford]
  have ce : (a.extra j p:ℚ) ≤ 0 := by
    have sm : (∑ p, (a.extra j p:ℚ)) ≤ 0 :=
      nonpos_of_mul_nonpos_right cj (wp j)
    exact le_trans (single_le_sum (fun _ _ => Nat.cast_nonneg _) (mem_univ p)) sm
  have ez : a.extra j p ≤ 0 := by exact_mod_cast ce
  have ht := a.residual j hj p
  omega

theorem saturation {V : Type} [Fintype V] (p : V → Pattern N w M R D σ ε)
    (cfg : Settings M R D σ b ε) (np : ∀ j, 0 < N j) (wp : ∀ j, 0 < w j)
    (bound : ∑ v, (p v).spent ≤ ∑ v, (p v).need) :
    (∀ v, (p v).spent = (p v).need) ∧
    (∀ v, ∀ q : Fin (N (p v).top),
      (p v).free (p v).top q = C (p v).supports (p v).top ∧
      (p v).extra (p v).top q + C (p v).supports (p v).top = R) ∧
    (∀ v, ∀ j ∈ (p v).active, j ≠ (p v).top → ∀ q : Fin (N j),
      (p v).extra j q = 0 ∧ R ≤ (p v).free j q) := by
  have le (v : V) (_ : v ∈ univ) := (p v).necessary cfg np wp
  have e := (sum_eq_sum_iff_of_le le).mp (le_antisymm (sum_le_sum le) bound)
  have eq (v : V) := (e v (mem_univ v)).symm
  exact ⟨eq,fun v => (p v).tight cfg np wp (eq v).le,
    fun v _ hj ne => (p v).paid_eq cfg np wp (eq v).le hj ne⟩

#print axioms saturation
#print axioms necessary
#print axioms tight
end Pattern
end E1189.Sharp
