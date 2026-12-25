import TenAdjust
import TenPairStock

/-! # All but a negligible fraction of the labels lie in the two pair families. -/
noncomputable section
namespace E1189.Ten
open Wide Finset Construct Construct.Data Chain Chain.Digits 
open scoped Classical
set_option exponentiation.threshold 3500
set_option maxHeartbeats 4000000
variable {u z n j : ℕ} {E : Finset ℕ}
variable {k x M : ℕ} {R : Big u → ℕ} {t : Big u → Q u → ℕ} {p₀ : Big u}

variable {d : System u}

abbrev Twin (d : System u) := d.Pair ⊕ (Big u × Mid u)

def pairBlock (d : System u) : Twin d → d.Block
  | .inl w => d.crossBlock w
  | .inr (p,b) => d.mixBlock p (some b)

theorem twins (h : Huge u) (d : System u) : Fintype.card (Twin d) ≤ 3*u^2386 := by
  have a : Fintype.card d.Pair ≤ u^2386 := by
    have l : Fintype.card d.Pair ≤ Fintype.card (Big u × Big u) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    rw [Fintype.card_prod] at l
    exact l.trans ((Nat.mul_le_mul (size h) (size h)).trans_eq (by rw [←pow_add]))
  have b : Fintype.card (Big u × Mid u) ≤ 2*u^2386 := by
    have t : Fintype.card (Mid u) ≤ 2*u^800 := by
      have e := Qsize h
      rw [Fintype.card_option] at e
      omega
    rw [Fintype.card_prod]
    apply (Nat.mul_le_mul (size h) t).trans
    rw [Nat.mul_left_comm,←pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h.pos (by decide))
  rw [Fintype.card_sum]
  omega

private theorem gatesCost (g : ∀ i, d.g i ≤ u^60) : d.F ≤ u^1020 := by
  have le : Fintype.card d.GRow ≤ Fintype.card d.Gate := Fintype.card_subtype_le _
  rw [d.gates_card,Fintype.card_pi] at le
  apply le.trans
  simp only [Fintype.card_fin]
  calc
    (∏ i, d.g i) ≤ ∏ _ : Fin 17, u^60 := prod_le_prod' (fun i _ => g i)
    _ = u^1020 := by rw [prod_const,card_univ,Fintype.card_fin,← pow_mul]


theorem dense_twins (h : Huge u) (a : Choice u) (allow : allowed p₀ t)
    (low : u^2390 ≤ k) (sz : base a+(form a R t).count=k)
    (surplus : (∑ w : Twin (form a R t), (form a R t).blockSize (pairBlock (form a R t) w)) ≤
      M + 10000*Fintype.card (Twin (form a R t))) : 48*k ≤ 100*M := by
  let m := form a R t
  have hg : m.F ≤ u^1020 := gatesCost (fun i => a.small (.inl i))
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

  have term : (∑ p, ∑ b, (m.r b - 1)*m.t p b) ≤ u^2386 +
      ∑ p, ∑ q : Mid u, m.t p (some q) * m.r (some q) := by
    have s : (∑ p, (m.r none - 1) * m.t p none) ≤ u^2386 := by
      have le := sum_le_card_nsmul univ (fun i => (m.r none - 1)*m.t i none) (u^1193)
        (fun i _ => by
          have t₀ := allow.2 i none
          simp only [bump,fill,topT] at t₀
          have bd := Bigger h (show 790 < 1193 by decide)
          have one := Nat.pow_pos (n:=790) h.pos
          change (2-1) * t i none ≤ u^1193
          split at t₀ <;> omega)
      rw [card_univ,smul_eq_mul] at le
      exact le.trans ((Nat.mul_le_mul_right _ (size h)).trans_eq (by rw [←pow_add]))
    simp only [Fintype.sum_option, sum_add_distrib]
    apply Nat.add_le_add s
    apply sum_le_sum
    intro p _
    apply sum_le_sum
    intro q _
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have both : m.crossCount + (∑ p, ∑ q : Mid u, m.t p (some q) * m.r (some q)) ≤
      M + 10000*Fintype.card (Twin m) := by
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type] at surplus
    exact surplus
  have powLe (i : ℕ) (hi : i ≤ 2386) := Nat.pow_le_pow_right h.pos hi
  have b1 := powLe 1020 (by decide)
  have b2 := powLe 1195 (by decide)
  have b3 := powLe 1600 (by decide)
  have b4 := powLe 1601 (by decide)
  have bs := baseSmall h a
  have l := Bigger h (show 2386 < 2390 by decide)
  have nm := twins h m
  change base a + m.count = k at sz
  unfold Construct.Data.count at sz
  omega

#print axioms dense_twins
end E1189.Ten
