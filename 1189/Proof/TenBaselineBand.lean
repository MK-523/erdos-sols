import TenBaselinePrefix

/-! The removed auxiliary primes cost less than a millionth of each
band's scaled sum because all primes in the bands exceed 10^12. -/
noncomputable section
namespace E1189.Ten
open Wide Finset Construct Construct.Data Chain Chain.Digits
open scoped Classical
set_option maxRecDepth 12000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
variable {u s r : ℕ}

def retained (a : Choice u) (r : ℕ) := (band u r).filter (fun p => p ∉ a.E)

theorem afterExclusions (h : Huge u) (hs : 10000000000 ≤ s) (su : s^(2*s) ≤ u)
    (a : Choice u) (lo : 10 ≤ r) (hi : r ≤ 599) :
    999998 * u^(r+1) ≤ 1000000 * (r+1) * ∑ p ∈ retained a r, u^(r+1)/p := by
  let S := (band u r).filter (fun p => p ∈ a.E)
  let y := u^(r+1)
  have card : S.card ≤ 358 := (card_le_card
    (show S ⊆ a.E from fun _ hm => (mem_filter.mp hm).2)).trans a.E_card
  have small : 10^12 * (∑ p ∈ S, y/p) ≤ 358 * y := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _p ∈ S, y := by
        apply sum_le_sum
        intro p hp
        have low := (mem_band.mp (mem_filter.mp hp).1).2.1
        have big : 10^12 ≤ p :=
          (h.big.trans (Nat.le_self_pow (by omega : r ≠ 0) u)).trans low.le
        rw [Nat.mul_comm]
        exact (Nat.mul_le_mul_left _ big).trans (Nat.div_mul_le_self _ _)
      _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ card
  have loss : 1000000 * (r+1) * (∑ p ∈ S, y/p) ≤ y := by
    have m := Nat.mul_le_mul_right (∑ p ∈ S, y/p)
      (show 1000000 * (r+1) ≤ 600000000 by omega)
    omega
  have old := exact_band_mass h hs su (r:=r) (by omega) (by omega)
  have eq : (∑ p ∈ S, y/p) + (∑ p ∈ retained a r, y/p) = (∑ p ∈ band u r, y/p) :=
    sum_filter_add_sum_filter_not _ (fun p => p ∈ a.E) _
  change 999999 * y ≤ 1000000*(r+1)*(∑ p ∈ band u r, y/p) at old
  rw [← eq,Nat.mul_add] at old
  change 999998 * y ≤ 1000000*(r+1)*(∑ p ∈ retained a r, y/p)
  omega

theorem reducedWeight (h : Huge u) (hs : 10000000000 ≤ s) (su : s^(2*s) ≤ u)
    (a : Choice u) (lo : 10 ≤ r) (hi : r ≤ 599) (m : ℕ)
    (ratio : 1000000*(r+1)*m ≤ 1000*r*999998) :
    m*u^(r+1) ≤ 1000*r * ∑ p ∈ retained a r, u^(r+1)/p := by
  have base := afterExclusions h hs su a lo hi
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 1000000*(r+1) by omega)
  calc
    _ = 1000000*(r+1)*m*u^(r+1) := by ac_rfl
    _ ≤ 1000*r * (999998 * u^(r+1)) :=
      (Nat.mul_le_mul_right _ ratio).trans_eq (Nat.mul_assoc _ _ _)
    _ ≤ _ := (Nat.mul_le_mul_left (1000*r) base).trans_eq (Nat.mul_left_comm _ _ _)

theorem lowerTransfer {s : Finset ℕ} {y r : ℕ} {H : ℚ} {W : ℕ → ℚ}
    (hy : 0 < y) (hh : 0 ≤ H) (pos : ∀ p ∈ s, 0 < p)
    (mass : 908 * y ≤ 1000 * r * ∑ p ∈ s, y/p)
    (val : ∀ p ∈ s, (995/1000:ℚ) * (999/1000 * r * H) ≤ W p) :
    (900/1000:ℚ) * H ≤ ∑ p ∈ s, W p / (p:ℚ) := by
  have fp (p : ℕ) (hp : p ∈ s) : ((y/p : ℕ):ℚ) ≤ (y:ℚ) * (1/(p:ℚ)) := by
    rw [← mul_div_assoc, mul_one]
    apply (le_div_iff₀ (Nat.cast_pos.mpr (pos p hp))).mpr
    exact_mod_cast Nat.div_mul_le_self y p
  have mv : 908 * (y:ℚ) ≤ 1000 * (r:ℚ) * ∑ p ∈ s, ((y/p : ℕ):ℚ) := by
    exact_mod_cast mass
  have mv' := mv.trans (mul_le_mul_of_nonneg_left (sum_le_sum fp)
    (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
  rw [← mul_sum] at mv'
  have w : 908 ≤ 1000 * (r:ℚ) * ∑ p ∈ s, 1/(p:ℚ) := by
    apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hy : (0:ℚ) < y)
    rw [mul_assoc (1000 * (r:ℚ)), mul_comm (∑ p ∈ s, 1/(p:ℚ))]
    exact mv'
  have f := mul_le_mul_of_nonneg_right w hh
  calc
    _ ≤ (995/1000 * (999/1000 * (r:ℚ) * H)) * ∑ p ∈ s, 1/(p:ℚ) := by
      linarith only [f,hh]
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro p hp
      rw [← mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_right (val p hp) (Nat.cast_nonneg _)

def prefixWeight (a : Choice u) (p : ℕ) :=
  reciprocal (prefixSet (WideBase.expo (u^600)) (WideBase.ns a.E (u^600)) p)

private theorem lowerRat (lo : 10 ≤ r) : 1000000*(r+1)*908 ≤ 1000*r*999998 := by omega
private theorem upperRat (lo : 60 ≤ r) : 1000000*(r+1)*983 ≤ 1000*r*999998 := by omega

theorem retainedWeight (h : Huge u) (hs : 10000000000 ≤ s) (su : s^(2*s) ≤ u)
    (a : Choice u) (lo : 10 ≤ r) (hi : r ≤ 599) :
    (if 60 ≤ r then (975/1000:ℚ) else 900/1000) * harmonic u ≤
      ∑ p ∈ retained a r, prefixWeight a p / (p:ℚ) := by
  have pos (p : ℕ) (hp : p ∈ retained a r) := (mem_band.mp (mem_filter.mp hp).1).1.pos
  have val (p : ℕ) (hp : p ∈ retained a r) :
      (995/1000:ℚ) * (999/1000 * r * harmonic u) ≤ prefixWeight a p := by
    obtain ⟨_,h1,h2⟩ := mem_band.mp (mem_filter.mp hp).1
    have le := h2.trans (Nat.pow_le_pow_right h.pos (show r+1 ≤ 600 by omega))
    exact (mul_le_mul_of_nonneg_left (harmonic_band h r) (by norm_num : (0:ℚ) ≤ 995/1000)).trans
      (massTen a le h1)
  by_cases hr : 60 ≤ r
  · rw [if_pos hr]
    exact band_transfer (Nat.pow_pos h.pos) (harm_nonneg u) pos
      (reducedWeight h hs su a lo hi 983 (upperRat hr)) val
  · rw [if_neg hr]
    exact lowerTransfer (Nat.pow_pos h.pos) (harm_nonneg u) pos
      (reducedWeight h hs su a lo hi 908 (lowerRat lo)) val

#print axioms retainedWeight
end E1189.Ten
