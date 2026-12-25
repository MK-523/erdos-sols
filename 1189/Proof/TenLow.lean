import TenBounds
import WideStep
noncomputable section
namespace E1189.Ten
open Wide Finset Construct Construct.Data Chain
open scoped Classical
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 50000
set_option linter.unusedSectionVars false
variable {u s k x : ℕ}

theorem scales (hz : Huge w) (hw : s^(2*s) ≤ w) (hk : Wide.start w ≤ k) :
    ∃ u, Huge u ∧ s^(2*s) ≤ u ∧ Nonempty (Choice u) ∧ u^2390 ≤ k ∧ 39*k ≤ u^2400 ∧
      101*u^2400 ≤ 400*(10*k) := by
  have poss : ∃ z, 39*k ≤ Wide.start z :=
    ⟨39*k, (Nat.le_self_pow (by decide : 20 ≠ 0) _).trans
      (Nat.le_self_pow (by decide : 2400 ≠ 0) _)⟩
  let z := Nat.find poss
  have up : 39*k ≤ Wide.start z := Nat.find_spec poss
  have wt : w < z := by
    by_contra! hw
    have hk' : 0 < k := (Nat.pow_pos (Nat.pow_pos hz.pos)).trans_le hk
    have ht : Wide.start z ≤ Wide.start w := Nat.pow_le_pow_left (Nat.pow_le_pow_left hw _) _
    omega
  have hz' : Huge z := ⟨hz.big.trans wt.le,hz.enough.trans wt.le⟩
  have zp := hz'.big
  have prev : Wide.start (z-1) ≤ 39*k := Nat.le_of_not_ge
    (Nat.find_min poss (show z-1 < z by omega))
  have hit : 101*Wide.start z ≤ 400*(10*k) := by
    have := step_ratio zp
    omega
  have top : Wide.start z ≤ 40*k := by omega
  refine ⟨z^20,hz'.power,(hw.trans wt.le).trans (Nat.le_self_pow (by decide) _),choices hz',?_,up,hit⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 40 by decide)
  have factor : 40 ≤ z^200 := by
    exact (le_trans (by decide : 40 ≤ 10^12) zp).trans (Nat.le_self_pow (by decide) z)
  apply le_trans (Nat.mul_le_mul_right _ factor)
  unfold Wide.start at top
  rw [← pow_mul, ← pow_add]
  rw [← pow_mul] at top
  exact top



variable {a : Choice u} {d : System u}
private theorem gate_le (g : ∀ i, d.g i ≤ u^60) : d.F ≤ u^1020 := by
  have le : Fintype.card d.GRow ≤ Fintype.card d.Gate := Fintype.card_subtype_le _
  rw [d.gates_card,Fintype.card_pi] at le
  apply le.trans
  simp only [Fintype.card_fin]
  calc
    (∏ i, d.g i) ≤ ∏ _ : Fin 17, u^60 := prod_le_prod' (fun i _ => g i)
    _ = u^1020 := by rw [prod_const,card_univ,Fintype.card_fin,← pow_mul]

private theorem cross_le (sz : Fintype.card (Big u) ≤ u^1193) (R : ∀ i, d.R i = 1) :
    d.crossCount ≤ u^2386 := by
  have le : Fintype.card d.Pair ≤ Fintype.card (Big u × Big u) := Fintype.card_subtype_le _
  rw [Fintype.card_prod] at le
  simp only [crossCount,R,sum_const,card_univ,smul_eq_mul,mul_one]
  rw [show 2386 = 1193 + 1193 by decide,pow_add]
  exact le.trans (Nat.mul_le_mul sz sz)



def base (a : Choice u) :=
  Digits.count (WideBase.expo (u^600)) (WideBase.ns a.E (u^600))
def seed (p₀ p : Big u) (_b : Q u) : ℕ := if p = p₀ then 1 else 0

theorem baseSmall (h : Huge u) (a : Choice u) : base a ≤ u^1601 := by
  apply (WideBase.count_small _ _).trans
  rw [← pow_mul]
  have l := Bigger h (show 1200 < 1601 by decide)
  change _ * u^1200 ≤ u^1601
  omega

theorem initSmall (h : Huge u) (a : Choice u) (p₀ : Big u) :
    base a + (form a (fun _ => 1) (seed p₀)).count ≤ u^2390 := by
  let m := form a (fun _ => 1) (seed p₀)
  have hg : m.F ≤ u^1020 := gate_le (fun i => a.small (.inl i))
  have hs : (∑ i, (m.H i - m.J i)) ≤ 17 * u^1195 := by
    have le := sum_le_card_nsmul univ (fun i => m.H i - m.J i) (u^1195)
      (fun i _ => (Nat.sub_le _ _).trans (a.prod i).2)
    simpa only [card_univ, Fintype.card_fin, smul_eq_mul] using le
  have hq : (∑ b, (m.q b - m.r b)) ≤ 2*u^1600 := by
    have le := sum_le_card_nsmul univ (fun i => m.q i - m.r i) (u^800)
      (fun i _ => (Nat.sub_le _ _).trans (depth_bounds h a i).2.2.2)
    rw [card_univ,smul_eq_mul] at le
    refine le.trans ((Nat.mul_le_mul_right _ (Qsize h)).trans ?_)
    rw [mul_assoc,← pow_add]
  have hp : (∑ p, (m.p p - m.R p)) ≤ u^2386 := by
    have le := sum_le_card_nsmul univ (fun i => m.p i - m.R i) (u^1193)
      (fun i _ => (Nat.sub_le _ _).trans (prime_range h i).2.2)
    rw [card_univ,smul_eq_mul] at le
    rw [show 2386 = 1193 + 1193 by decide,pow_add]
    exact le.trans (Nat.mul_le_mul_right _ (size h))
  have ht : (∑ p, ∑ b, (m.r b - 1)*m.t p b) ≤ 2*u^1400 := by
    rw [sum_comm]
    have aux (b : Q u) : (∑ p, (m.r b - 1)*m.t p b) ≤ u^600 := by
      have hh : m.r b ≤ u^600 := (depth_bounds h a b).2.1
      rw [← mul_sum]
      have one : (∑ p, m.t p b) = 1 := by change (∑ p, seed p₀ p b) = 1; simp [seed]
      rw [one,mul_one];omega
    have a2 := sum_le_card_nsmul univ _ _ (fun b _ => aux b)
    rw [card_univ,smul_eq_mul] at a2
    refine a2.trans ((Nat.mul_le_mul_right _ (Qsize h)).trans ?_)
    rw [mul_assoc,← pow_add]
  have hc : m.crossCount ≤ u^2386 := cross_le (size h) (fun _ => rfl)
  have powLe (i : ℕ) (hi : i ≤ 2386) := Nat.pow_le_pow_right h.pos hi
  have b1 := powLe 1020 (by decide)
  have b2 := powLe 1195 (by decide)
  have b3 := powLe 1600 (by decide)
  have b4 := powLe 1601 (by decide)
  have b5 := powLe 1400 (by decide)
  have bs := baseSmall h a
  have l := Bigger h (show 2386 < 2390 by decide)
  change base a + m.count ≤ _
  unfold Construct.Data.count
  omega

#print axioms initSmall
end E1189.Ten
