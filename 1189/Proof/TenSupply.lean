import TenSupplyPower

/-! # Base smoothness up to the two consumption cutoffs -/
noncomputable section
namespace E1189.Ten
open Wide Finset Construct Construct.Data Chain Chain.Digits FactorialSieve
open scoped Classical
set_option exponentiation.threshold 3500
set_option maxHeartbeats 2000000
variable {u z n j : ℕ} {E : Finset ℕ}

theorem available_loss (_h : Huge u) (big : ∀ p ∈ E,100000 ≤ p)
    (card : E.card ≤ 358) (hz : z ≤ u^800) :
    z ≤ (available (WideBase.expo (u^600)) (WideBase.ns E (u^600)) z).card +
      358 * (z/100000) + (powerLoss u z).card + ∑ p ∈ larger u z, z/p := by
  let A := available (WideBase.expo (u^600)) (WideBase.ns E (u^600)) z
  let B := WideBase.blocked E z
  let C := powerLoss u z
  let D := WideBase.blocked (larger u z) z
  have sub : Icc 1 z ⊆ A ∪ B ∪ C ∪ D := by
    intro v hv
    obtain ⟨pos,sz⟩ := mem_Icc.mp hv
    simp only [mem_union]
    by_cases bad : v ∈ D
    · exact Or.inr bad
    by_cases over : v ∈ C
    · exact Or.inl (Or.inr over)
    by_cases ex : v ∈ B
    · exact Or.inl (Or.inl (Or.inr ex))
    apply Or.inl; apply Or.inl; apply Or.inl
    refine mem_available.mpr ⟨pos,sz,power_success hz pos sz over ?_ ?_⟩
    · intro p hp dv
      by_contra! large
      have mem : p ∈ z.factorial.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp,Nat.dvd_factorial hp.pos
          ((Nat.le_of_dvd pos dv).trans sz),Nat.factorial_ne_zero _⟩
      exact bad (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem,large⟩,multiple_mem pos sz dv⟩)
    · intro p ep dv
      exact ex (mem_biUnion.mpr ⟨p,ep,multiple_mem pos sz dv⟩)
  have cnt : D.card ≤ ∑ p ∈ larger u z,z/p := by
    apply card_biUnion_le.trans
    apply sum_le_sum
    exact fun p _ => card_image_le.trans (card_range _).le
  have le := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le _ _).trans
        (Nat.add_le_add_left (WideBase.blocked_le card big z) _)) le_rfl)) cnt))
  rwa [Nat.card_Icc,Nat.add_sub_cancel] at le

theorem smooth (h : Huge u) (big : ∀ p ∈ E,100000 ≤ p)
    (card : E.card ≤ 358) (hz : z ≤ u^800) :
    65*z ≤ 100*(Digits.available (WideBase.expo (u^600)) (WideBase.ns E (u^600)) z).card := by
  by_cases lo : u^600 ≤ z
  · have := available_loss h big card hz
    have tail := bad_cost h lo hz hz
    have tiny := small_loss h z
    omega
  · have := WideBase.supply card big (le_of_not_ge lo)
    omega

theorem smoothMid (h : Huge u) (big : ∀ p ∈ E,100000 ≤ p)
    (card : E.card ≤ 358) (hz : z ≤ u^700) :
    81*z ≤ 100*(Digits.available (WideBase.expo (u^600)) (WideBase.ns E (u^600)) z).card := by
  by_cases lo : u^600 ≤ z
  · have hi := hz.trans (Nat.pow_le_pow_right h.pos (by decide : 700 ≤ 800))
    have := available_loss h big card hi
    have tail := bad_cost h lo hi hz
    have tiny := small_loss h z
    omega
  · have := WideBase.supply card big (le_of_not_ge lo)
    omega

#print axioms smooth
#print axioms smoothMid
end E1189.Ten
