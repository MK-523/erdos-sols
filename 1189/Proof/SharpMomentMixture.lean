import SharpMomentUnion

/-! # Exceptional probability after arbitrary mixing of selector slots -/
noncomputable section
namespace E1189.SharpMoment
open Finset
open scoped Classical
set_option maxHeartbeats 1700000
variable {Q L P : Type} [DecidableEq Q] [Fintype Q]
variable {D N r : ℕ}
variable {W : Q → Type} [∀ q, Fintype (W q)]
namespace Test
variable (T : Test Q L W)

/-- At most one value can be hit at every tested coordinate. -/
def Pointwise : Prop :=
  ∀ i ∈ T.labels, ∀ q ∈ T.supp i, ∃ t : W q, ∀ v, v ≠ t → T.mark i q v = 0

variable {a : Q → ℚ} {f : ∀ q, W q → ℚ}

omit [Fintype Q] [DecidableEq Q] in
theorem fresh_atoms (hp : T.Pointwise) (hf : ∀ q v, 0 ≤ f q v)
    (cap : ∀ q v, f q v ≤ a q) (norm : ∀ q, ∑ v, f q v = 1) :
    T.Fresh a f ∅ := by
  intro i hi q hq _
  obtain ⟨t,ht⟩ := hp i hi q hq
  rw [sum_eq_single_of_mem t (mem_univ _) (fun v _ ne => by rw [ht v ne,mul_zero]),norm,one_mul]
  exact (mul_le_of_le_one_right (hf q t) (T.le_one i q t)).trans (cap q t)

variable [Fintype P]

/-- The finite threshold x^(-5) follows from U^r ≥ x^6 and the one-step
budget ≤ U, where the exceptional threshold for X is U². -/
theorem slot_tail (tests : P → Test Q L W) (x U : ℚ) (hx : 0 ≤ x) (hu : 0 < U)
    (hc : (Fintype.card P : ℚ) ≤ x) (large : x^6 ≤ U^r)
    (hm : ∀ p, Multiplicity (tests p).labels (tests p).supp N)
    (hw : ∀ p, ∀ i ∈ (tests p).labels, ((tests p).supp i).card ≤ D)
    (hp : ∀ p, (tests p).Pointwise)
    (ha : ∀ q, 0 ≤ a q) (hf : ∀ q v, 0 ≤ f q v)
    (hatom : ∀ q v, f q v ≤ a q) (norm : ∀ q, ∑ v, f q v = 1)
    (small : B a D N r ≤ U) :
    (∑ w ∈ bad tests (U^2), wt f w) * x^5 ≤ 1 := by
  have un := union tests ha hm hw hf
    (fun p => (tests p).fresh_atoms (hp p) hf hatom norm) r (U^2) (sq_nonneg _)
  have m : mass f = 1 := by simp [mass,norm]
  rw [m,one_mul] at un
  have pos := pow_pos hu r
  have hit := un.trans (mul_le_mul hc (pow_le_pow_left₀ (B_nn _ ha D N r) small r)
    (pow_nonneg (B_nn _ ha D N r) r) hx)
  rw [pow_two,mul_pow,← mul_assoc,← pow_two] at hit
  have le := le_of_mul_le_mul_right hit pos
  apply le_of_mul_le_mul_right _ pos
  rw [one_mul,mul_right_comm]
  apply le_trans (mul_le_mul_of_nonneg_right le (pow_nonneg hx 5))
  calc x * x^5 = x^6 := by ring
       _ ≤ U^r := large

/-- A selector mixture preserves the same tail bound, even if the conditional
measures and the caps change from slot to slot. -/
theorem mixture {S : Type} [Fintype S] (tests : P → Test Q L W) (x U : ℚ)
    (hx : 0 ≤ x) (hu : 0 < U) (hc : (Fintype.card P : ℚ) ≤ x) (large : x^6 ≤ U^r)
    (hm : ∀ p, Multiplicity (tests p).labels (tests p).supp N)
    (hw : ∀ p, ∀ i ∈ (tests p).labels, ((tests p).supp i).card ≤ D)
    (hp : ∀ p, (tests p).Pointwise)
    (a : S → Q → ℚ) (f : S → ∀ q, W q → ℚ) (g : S → ℚ)
    (hg : ∀ s, 0 ≤ g s) (gn : ∑ s, g s = 1)
    (ha : ∀ s q, 0 ≤ a s q) (hf : ∀ s q v, 0 ≤ f s q v)
    (hatom : ∀ s q v, f s q v ≤ a s q)
    (norm : ∀ s q, ∑ v, f s q v = 1)
    (small : ∀ s, B (a s) D N r ≤ U) :
    (∑ s, g s * ∑ w ∈ bad tests (U^2), wt (f s) w) * x^5 ≤ 1 := by
  rw [sum_mul,← gn]
  apply sum_le_sum
  intro s _
  rw [mul_assoc]
  exact mul_le_of_le_one_right (hg s)
    (slot_tail tests x U hx hu hc large hm hw hp (ha s) (hf s) (hatom s) (norm s) (small s))

#print axioms slot_tail
#print axioms mixture
end Test
end E1189.SharpMoment
