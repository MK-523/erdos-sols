import SharpTailUnion
import SharpLowerTelescoping

/-! # Repeated large primes and multipliers exceeding the base exponents -/
noncomputable section
namespace E1189.SharpTail
open scoped Classical
open Finset
set_option maxHeartbeats 1500000
variable {P : Finset ℕ} {x A B p q : ℕ}


/-- Includes every prime square above b, and even squares of composite bases. -/
def squares (x b : ℕ) :=
  (Icc 1 x).filter fun n => ∃ p : ℕ, b < p ∧ p^2 ∣ n

theorem card_hits (x p : ℕ) :
    ((Icc 1 x).filter (p ∣ ·)).card = x / p := by
  apply Nat.cast_injective (R:=ℚ)
  have h := multiples x p
  unfold indicator at h
  rw [sum_boole] at h
  exact h

theorem square_loss (x : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    (squares x b).card ≤ x / b := by
  let D := fun p : ℕ => (Icc 1 x).filter (p*p ∣ ·)
  have sub : squares x b ⊆ (Ico (b+1) (x+1)).biUnion D := by
    intro n hn
    obtain ⟨h,p,hp,dv⟩ := mem_filter.mp hn
    obtain ⟨pos,hi⟩ := mem_Icc.mp h
    have le : p ≤ x := (Nat.le_self_pow (by decide : 2 ≠ 0) p).trans
      ((Nat.le_of_dvd pos dv).trans hi)
    exact mem_biUnion.mpr ⟨p,mem_Ico.mpr ⟨hp,Nat.lt_succ_of_le le⟩,
      mem_filter.mpr ⟨h,by simpa only [pow_two] using dv⟩⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  apply le_trans _ (SharpPool.tail_floor hb x)
  exact sum_le_sum fun p _ => (card_hits x (p*p)).le

/-- If every forbidden divisor is at least b, the number lost is bounded
by the number of forbidden divisors times floor(x/b). -/
theorem large_divisors {b : ℕ} (x : ℕ) (hb : 0 < b) (h : ∀ p ∈ P, b ≤ p) :
    (touched x P).card ≤ P.card * (x/b) := by
  have sub : touched x P ⊆ P.biUnion fun p => (Icc 1 x).filter (p ∣ ·) := by
    intro n hn
    obtain ⟨mem,p,hp,dv⟩ := mem_filter.mp hn
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨mem,dv⟩⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum fun p hp => (card_hits x p).le.trans (Nat.div_le_div_left (h p hp) hb)

def overflow (x y : ℕ) (P : Finset ℕ) :=
  (Icc 1 x).filter fun n => ∃ p ∈ P, ∃ e : ℕ, 2*y < p^e ∧ p^e ∣ n

theorem overflow_loss (x y : ℕ) (hy : 0 < y) (prime : ∀ p ∈ P, Nat.Prime p) :
    (overflow x y P).card ≤ P.card * (x/(2*y+1)) := by
  let w := fun p => p^(Nat.log p (2*y)+1)
  have sub : overflow x y P ⊆ touched x (P.image w) := by
    intro n hn
    obtain ⟨mem,p,hp,e,gt,dv⟩ := mem_filter.mp hn
    have lim : Nat.log p (2*y) < e := by
        by_contra! h
        exact gt.not_ge ((Nat.pow_le_pow_right (prime p hp).pos h).trans
          (Nat.pow_log_le_self p (by omega)))
    exact mem_filter.mpr ⟨mem,w p,mem_image_of_mem _ hp,
        dvd_trans (pow_dvd_pow p lim) dv⟩
  apply (card_le_card sub).trans
  apply le_trans _ (Nat.mul_le_mul_right _ (card_image_le (s:=P) (f:=w)))
  apply large_divisors x (by omega)
  intro t ht
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
  exact Nat.lt_pow_succ_log_self (prime p hp).one_lt _

#print axioms square_loss
#print axioms overflow_loss
end E1189.SharpTail
