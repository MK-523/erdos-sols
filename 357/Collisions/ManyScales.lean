import InitialScales

/-! Any set of dyadic prefixes with a small last term forces
collisions. Intervening prefixes are unrestricted. -/
namespace Credit357
open Finset
set_option maxHeartbeats 2400000
variable {S : ℕ → ℕ} {m n K L s : ℕ}

/-- Test the term at each one-based position 2^(j+1)*L. -/
def slow (S : ℕ → ℕ) (K L s : ℕ) :=
  (range s).filter (fun j => gapAt S (2^(j+1)*L-1) ≤ K*(2^(j+1)*L))

private lemma bin_low (g : Increasing S m n) {j : ℕ}
    (fit : 2^(j+1) * L ≤ m) (dv : 2^j ∣ L)
    (small : gapAt S (2^(j+1)*L-1) ≤ K*(2^(j+1)*L)) :
    L*L ≤ ∑ r ∈ range (2^j*L), allowed S (2*K*L*L) (2^j*L+r) := by
    have split : 2^(j+1) * L = 2^j * L + 2^j * L := by
      rw [Nat.pow_succ, Nat.mul_two, Nat.add_mul]
    have hb (i : ℕ) (hi : i < 2^(j+1)*L) :
        0 < gapAt S i ∧ gapAt S i ≤ K*(2^(j+1)*L) := by
      have p := g.pos i (hi.trans_le fit)
      refine ⟨by unfold gapAt; omega,?_⟩
      exact (gap_le g (show i ≤ 2^(j+1)*L-1 by omega)
        ((Nat.sub_lt (Nat.zero_lt_of_lt hi) (by decide : 0 < 1)).trans_le fit)).trans small
    unfold allowed
    calc
      L * L = ∑ _i ∈ range (2^j * L), L / 2^j := by
        rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_id,
          Nat.mul_right_comm, Nat.mul_div_cancel' dv]
      _ ≤ _ := by
        apply sum_le_sum
        intro r hr
        have lt : 2^j * L + r < 2^(j+1) * L := by
          rw [split]
          exact Nat.add_lt_add_left (mem_range.mp hr) _
        obtain ⟨pos, bound⟩ := hb _ lt
        refine le_min ?_ ((Nat.le_div_iff_mul_le pos).mpr ?_)
        · have h := Nat.le_mul_of_pos_left L (Nat.pow_pos (n := j) (show 0 < 2 by decide))
          exact (Nat.div_le_self L (2^j)).trans (h.trans (by omega))
        · refine (Nat.mul_le_mul_left (L / 2^j) bound).trans ?_
          rw [Nat.pow_succ]
          calc
            L / 2^j * (K * (2^j * 2 * L)) =
                2 * K * (L / 2^j * 2^j) * L := by ac_rfl
            _ ≤ 2 * K * L * L := by rw [Nat.div_mul_cancel dv]

lemma many_bins (g : Increasing S m n) (fit : 2^s * L ≤ m) (dv : 2^s ∣ L) :
    (slow S K L s).card*(L*L) ≤
      ∑ i ∈ range (2^s*L), allowed S (2*K*L*L) i := by
  induction s with
  | zero => simp [slow]
  | succ j ih =>
    have split : 2^(j+1) * L = 2^j * L + 2^j * L := by
      rw [Nat.pow_succ, Nat.mul_two, Nat.add_mul]
    have hj := (Nat.pow_dvd_pow 2 (Nat.le_succ j)).trans dv
    have prev := ih (by rw [split] at fit; omega) hj
    rw [split,sum_range_add]
    by_cases test : gapAt S (2^(j+1)*L-1) ≤ K*(2^(j+1)*L)
    · have e : slow S K L (j+1) = insert j (slow S K L j) := by
        simp [slow,range_add_one,filter_insert,test]
      rw [e,card_insert_of_notMem (by simp [slow]),Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add prev (bin_low g fit hj test)
    · have e : slow S K L (j+1) = slow S K L j := by
        simp [slow,range_add_one,filter_insert,test]
      rw [e]
      exact prev.trans (Nat.le_add_right _ _)

theorem count_slow (g : Increasing S m n) (K : ℕ) (fit : 2^s * L ≤ m)
    (dv : 2^s ∣ L) :
    2*((slow S K L s).card*(L*L)) ≤ 2*(2*K*L*L) + (collisions S m).card := by
  have h : (slow S K L s).card*(L*L) ≤ ∑ i ∈ range m, allowed S (2*K*L*L) i :=
    (many_bins g fit dv).trans (sum_le_sum_of_subset (range_mono fit))
  exact (Nat.mul_le_mul_left 2 h).trans (coverage g _)

theorem few_slow (g : Increasing S m n) (K : ℕ) (fit : 2^s * L ≤ m)
    (dv : 2^s ∣ L) (big : m+1 < 4*(L*L)) (few : 2*(collisions S m).card ≤ m+1) :
    (slow S K L s).card ≤ 2*K := by
  have h := count_slow g K fit dv
  by_contra! no
  have u := Nat.mul_le_mul_right (L*L) (show 2*K+1 ≤ (slow S K L s).card from no)
  rw [Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc (2*K) L L] at u
  omega

#print axioms count_slow
#print axioms few_slow
end Credit357
