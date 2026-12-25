import TenCore
noncomputable section
namespace E1189.Ten
open Wide Finset Construct Construct.Data Chain
open scoped Classical
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 5000
set_option linter.unusedSectionVars false
variable {u s k x : ℕ}
variable {p i j : ℕ}
theorem many (h : Huge u) (q : ℕ) (hq : q ≤ u^1193) (pos : 0 < q) :
    100000 ≤ Wide.cap u q := by
  have b := Bigger h (show 1193 < 1200 by decide)
  have t : 200000 ≤ u^1200/q := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  unfold Wide.cap
  omega

theorem sc_pos (h : Huge u) (e : ℕ) (hq : p ≤ u^1193) (pos : 0 < p) :
    10000 ≤ scaled u e p := by
  have := many h p hq pos
  unfold scaled; split <;> omega

theorem sc_le (u i p : ℕ) : scaled u i p ≤ Wide.cap u p := by
  unfold scaled; split <;> omega

theorem sc_mul (u i p : ℕ) : 2*scaled u i p*p ≤ u^1200 :=
  (Nat.mul_le_mul_right p (show 2*scaled u i p ≤ u^1200/p by
    have := sc_le u i p
    unfold Wide.cap at this;omega)).trans (Nat.div_mul_le_self _ _)

theorem sc_pow (lo : u^i < p) (e : ℕ) (eq : i+j = 1200) : 2*scaled u e p ≤ u^j := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < p by omega)
  refine (sc_mul _ _ _).trans ?_
  rw [← eq,add_comm,pow_add]
  exact Nat.mul_le_mul_left _ lo.le

theorem Qsize (h : Huge u) : Fintype.card (Q u) ≤ 2*u^800 := by
  rw [Fintype.card_option,Fintype.card_coe]
  have a := card_le_card (show medium u ⊆ range (u^800+1) from filter_subset _ _)
  rw [card_range] at a
  have := Bigger h (show 0 < 800 by decide)
  rw [pow_zero] at this
  omega

theorem topR_bounds (h : Huge u) (a : Big u) : 1 ≤ topR a ∧ topR a ≤ u^398 ∧
    a.val * topR a ≤ u^1200 := by
  obtain ⟨pr,lo,hi⟩ := prime_range h a
  unfold topR
  have := sc_pos h 900 hi pr.pos
  exact ⟨by omega,(sc_le _ _ _).trans (cap_good h lo hi).2.1,
    by rw [mul_comm];exact (Nat.mul_le_mul_right _ (show scaled u 900 a.val ≤ 2*scaled u 900 a.val by omega)).trans (sc_mul u 900 a.val)⟩

theorem depth_bounds (h : Huge u) (a : Choice u) (b : Q u) :
    2 ≤ depthQ b ∧ depthQ b ≤ u^600 ∧ depthQ b ≤ primeQ a b ∧ primeQ a b ≤ u^800 := by
  cases b with
  | none =>
    have e := a.small (.inr (.inr ()))
    have f := a.large (.inr (.inr ()))
    have g := Nat.pow_le_pow_right h.pos (show 60 ≤ 600 by decide)
    have l := Nat.pow_le_pow_right h.pos (show 600 ≤ 800 by decide)
    simp only [depthQ,primeQ];omega
  | some b =>
    obtain ⟨pr,lo,hi⟩ := q_range b
    have := sc_pos h 700 (hi.trans (Nat.pow_le_pow_right h.pos (show 800 ≤ 1193 by decide))) pr.pos
    have lim := sc_pow (j:=600) lo 700 rfl
    simp only [depthQ,primeQ];omega

def startT (p : Big u) (_b : Q u) := if u^1002 < p.val then 1 else 0
def maxT (p : Big u) : Q u → ℕ
  | none => if u^1002 < p.val then 1+u^790 else 0
  | some b => topT p (some b)

def goodT (t : Big u → Q u → ℕ) :=
  (∀ p b, startT p b ≤ t p b) ∧
  (∀ p b, t p b ≤ match b with
    | none => if u^1002 < p.val then 2+u^790 else 0
    | some b => topT p (some b))

theorem underT (h : Huge u) (p : Big u) (q : Mid u) :
    startT p (some q) ≤ topT p (some q) := by
  have r := prime_range h p
  have := sc_pos h 1100 r.2.2 r.1.pos
  simp only [startT,topT]
  split <;> omega

#print axioms depth_bounds
end E1189.Ten
