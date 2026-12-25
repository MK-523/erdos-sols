import TenLow
noncomputable section
namespace E1189.Ten
open Wide Finset Construct Construct.Data Chain
open scoped Classical
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 5000
set_option linter.unusedSectionVars false
variable {u s k x : ℕ}
def active (u : ℕ) := (univ : Finset (Big u)).filter fun p => u^1002 < p.val

theorem act (h : Huge u) : u^1001 ≤ (active u).card := by
  have incl : band u 1002 ⊆ (active u).image (fun p => p.val) := by
    intro p hp
    let b : Big u := ⟨p,contains h (r:=1002) (mem_Ico.mpr (by decide)) hp⟩
    exact mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,(mem_band.mp hp).2.1⟩,rfl⟩
  have c := (card_le_card incl).trans card_image_le
  have m := band_card h (r:=1002) (by decide) (by decide)
  have := Bigger h (show 1001 < 1002 by decide)
  omega

def fill (n : ℕ) (p : Big u) (b : Q u) :=
  topT p b + if p ∈ active u ∧ b = none then n else 0

theorem gain (a : Choice u) (R : Big u → ℕ) (n : ℕ) :
    (form a R (fill n)).count = (form a R topT).count + (active u).card * n := by
  let m := form a R topT
  have e : (∑ p, ∑ b, (depthQ b - 1)*fill n (u:=u) p b) =
      (∑ p, ∑ b, (depthQ b - 1)*topT (u:=u) p b) + (active u).card*n := by
    have line (p : Big u) : (∑ b, (depthQ b - 1)*fill n p b) =
        (∑ b, (depthQ b - 1)*topT p b) + (if p ∈ active u then n else 0) := by
      simp only [fill,mul_add,sum_add_distrib]
      by_cases h : p ∈ active u <;> simp [h,depthQ]
    simp_rw [line]
    rw [sum_add_distrib]
    congr 1
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    rw [show (univ.filter fun a : Big u => a ∈ active u) = active u from by ext; simp only [mem_filter,mem_univ,true_and]]
    rfl
  have eq (t : Big u → Q u → ℕ) : (form a R t).count =
      m.F + (∑ i, (m.H i - m.J i)) + (∑ b, (m.q b - m.r b)) +
      (∑ p, (m.p p - m.R p)) + (∑ p, ∑ b, (depthQ b - 1)*t p b) + m.crossCount := rfl
  rw [eq,eq,e]
  omega

def allowed (p₀ : Big u) (t : Big u → Q u → ℕ) : Prop :=
  (∀ p b, seed p₀ p b ≤ t p b) ∧
  ∀ p b, t p b ≤ bump (fill (1+u^790)) none (active u) p b

theorem low_fill (h : Huge u) {p₀ : Big u} (hi : p₀ ∈ active u) (p : Big u) (b : Q u) :
    seed p₀ p b ≤ fill 1 p b := by
  rw [seed]
  split
  · next hp =>
    subst p
    cases b with
    | none => simp [fill,hi]
    | some q =>
      have h1 := underT h p₀ q
      rw [startT,if_pos (mem_filter.mp hi).2] at h1
      simpa [fill] using h1
  · exact Nat.zero_le _

theorem interpolate (h : Huge u) (a : Choice u) (lowK : u^2390 ≤ k)
    (full : k ≤ (form a topR topT).count) :
    ∃ (R : Big u → ℕ) (t : Big u → Q u → ℕ) (p₀ : Big u),
      (∀ p, 1 ≤ R p) ∧ (∀ p, R p ≤ topR p) ∧ allowed p₀ t ∧
      base a + (form a R t).count = k := by
  have amt := act h
  obtain ⟨p₀,hi⟩ := card_pos.mp ((Nat.pow_pos h.pos).trans_le amt)
  let r : Big u → ℕ := fun _ => 1
  have ru (p : Big u) := (topR_bounds h p).1
  have e : ∃ (R : Big u → ℕ) (t : Big u → Q u → ℕ),
      (∀ p, 1 ≤ R p) ∧ (∀ p, R p ≤ topR p) ∧
      (∀ p b, seed p₀ p b ≤ t p b) ∧ (∀ p b, t p b ≤ fill (1+u^790) p b) ∧
      base a + (form a R t).count ≤ k ∧ k ≤ base a + (form a R (fill (1+u^790))).count := by
    have mon (p : Big u) (b : Q u) : fill 1 p b ≤ fill (1+u^790) p b := by
      unfold fill;split <;> omega
    by_cases lt : k ≤ base a + (form a r (fill 1)).count
    · refine ⟨r,seed p₀,fun _ => le_rfl,ru,fun _ _ => le_rfl,
        fun p b => (low_fill h hi p b).trans (mon p b),(initSmall h a p₀).trans lowK,?_⟩
      rw [gain] at lt ⊢
      rw [Nat.mul_add]
      omega
    have high : k ≤ base a + (form a topR (fill 1)).count := by rw [gain];omega
    obtain ⟨R,lo,up,le,ge⟩ := (form a r (fill 1)).coarseTune (cap:=topR)
      ru (fun p => (topR_bounds h p).2.1) (Nat.le_of_not_ge lt) high
    refine ⟨R,fill 1,lo,up,low_fill h hi,mon,le,?_⟩
    change k ≤ base a + (form a R (fill 1)).count + 2 * (Fintype.card (Big u)*u^398) at ge
    have gap : 2 * (Fintype.card (Big u) * u^398) ≤ (active u).card*u^790 := by
      apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (size h)))
      apply le_trans _ (Nat.mul_le_mul_right _ amt)
      rw [← pow_add,← pow_add]
      have := Bigger h (show 1193+398 < 1001+790 by decide)
      omega
    rw [gain] at ge ⊢
    rw [Nat.mul_add]
    omega
  obtain ⟨R,t,rl,ru,tl,tu,le,ge⟩ := e
  have br : (form a R t).Bracket (fill (1+u^790)) none (active u) (base a) k :=
    ⟨tu,le,ge,fun b => (depth_bounds h a b).1, fun b =>
      (Nat.sub_le _ _).trans ((depth_bounds h a b).2.1.trans
        ((Nat.pow_le_pow_right h.pos (by decide : 600 ≤ 1001)).trans amt)),rfl⟩
  obtain ⟨t',lo,up,sz⟩ := tune br
  exact ⟨R,t',p₀,rl,ru,⟨fun p b => (tl p b).trans (lo p b),up⟩,sz⟩

#print axioms interpolate
end E1189.Ten
