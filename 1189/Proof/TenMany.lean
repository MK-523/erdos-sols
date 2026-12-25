import TenManyCount

/-! # Counting distinct covers by allocating the large pair rows -/
noncomputable section
namespace E1189.Ten
open Wide Finset Construct Construct.Data Chain Chain.Digits 
open scoped Classical
set_option exponentiation.threshold 3500
set_option maxHeartbeats 4000000
variable {u z n j : ℕ} {E : Finset ℕ}
variable {k x M : ℕ} {R : Big u → ℕ} {t : Big u → Q u → ℕ} {p₀ : Big u}

theorem pairBlock_inj (d : System u) : Function.Injective (pairBlock d) := by
  intro v w
  rcases v with z|⟨p,q⟩ <;> rcases w with t|⟨b,c⟩ <;>
    simp [pairBlock,crossBlock,mixBlock]

theorem many_cross_product (d : System u) (w : d.Pair) :
    d.blockProduct (d.crossBlock w) = d.p w.val.1 * d.p w.val.2 := by
  unfold blockProduct Moduli crossBlock
  rw [blockSupp,prod_insert (by simp [bigIx,w.property.1.ne]),prod_singleton]
  rfl

theorem many_mix_product (d : System u) (p : Big u) (b : Q u) :
    d.blockProduct (d.mixBlock p b) = d.p p * d.q b := by
  unfold blockProduct Moduli mixBlock
  rw [blockSupp,prod_insert (by simp [medIx,bigIx]),prod_singleton]
  rfl

private theorem addSlack {n m : ℕ} (le : n ≤ m) :
    n + slack n ≤ m + slack m := by unfold slack; omega

theorem twin_stock (h : Huge u) (a : Choice u) (rhi : ∀ p, R p ≤ topR p)
    (allow : allowed p₀ t) (hx : 101*u^2400 ≤ 400*x) (w : Twin (form a R t)) :
    let d := form a R t
    let r := d.blockProduct (pairBlock d w)
    let n := d.blockSize (pairBlock d w)
    u^1400 ≤ r ∧ n+slack n ≤
      (stockAt (WideBase.expo (u^600)) (WideBase.ns a.E (u^600)) x r).card := by
  dsimp only
  rcases w with z|⟨p,q⟩
  · rw [pairBlock,many_cross_product]
    constructor
    · apply le_trans _ (Nat.mul_le_mul (prime_range h z.val.1).2.1.le
        (prime_range h z.val.2).2.1.le)
      rw [←pow_add]
      exact Nat.pow_le_pow_right h.pos (by decide)
    · exact (addSlack (Nat.mul_le_mul (rhi z.val.1) (rhi z.val.2))).trans
        (crossSlack h a.E_large a.E_card hx z.val.1 z.val.2)
  · rw [pairBlock,many_mix_product]
    have le : t p (some q) ≤ topT p (some q) := by
      simpa [bump,fill] using allow.2 p (some q)
    constructor
    · apply le_trans _ (Nat.mul_le_mul (prime_range h p).2.1.le (q_range q).2.1.le)
      rw [← pow_add]
      exact Nat.pow_le_pow_right h.pos (by decide)
    · exact (addSlack (Nat.mul_le_mul_right (depthQ (some q)) le)).trans
        (mixSlack h a.E_large a.E_card hx p q)

theorem many_twins (h : Huge u) (a : Choice u) (rhi : ∀ p, R p ≤ topR p)
    (allow : allowed p₀ t) (low : u^2390 ≤ k) (sz : base a + (form a R t).count=k)
    (large : ∀ j, 1 < (form a R t).width j)
    (cop : ∀ i j, i ≠ j → ((form a R t).width i).Coprime ((form a R t).width j))
    (hx : 101*u^2400 ≤ 400*x) :
    let d := form a R t
    ∃ T : Finset ℕ, T ⊆ rows d.outsideProduct ∧
      (∀ r ∈ T, 10000 ≤ (labels d.outsideProduct r).card) ∧
      48*k ≤ 100*(∑ r ∈ T, (labels d.outsideProduct r).card) ∧
      (∀ r ∈ T, r ≠ d.H 0) ∧
      (∀ r ∈ T, (labels d.outsideProduct r).card + slack (labels d.outsideProduct r).card ≤
        (stockAt (WideBase.expo (u^600)) (WideBase.ns a.E (u^600)) x r).card) ∧
      (∀ r ∈ T, u^1400 ≤ r) := by
  let d := form a R t
  let f (w : Twin d) := d.blockProduct (pairBlock d w)
  let n (w : Twin d) := d.blockSize (pairBlock d w)
  let S := univ.filter fun w => 10000 ≤ n w
  have inj : Function.Injective f := fun _ _ e => pairBlock_inj d (d.block_inj large cop e)
  have cnt (w : Twin d) : (labels d.outsideProduct (f w)).card = n w :=
    d.fiber_count large cop (pairBlock d w)
  have high : ∀ r ∈ S.image f, u^1400 ≤ r := by
    intro r hr
    obtain ⟨w,_,rfl⟩ := mem_image.mp hr
    exact (twin_stock h a rhi allow hx w).1
  refine ⟨S.image f,?_,?_,?_,?_,?_,high⟩
  · intro r hr
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hr
    have lt : 10000 ≤ n w := (mem_filter.mp hw).2
    exact (d.row_iff large cop _).mpr ⟨pairBlock d w,lt_of_lt_of_le (by decide) lt,rfl⟩
  · intro r hr
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hr
    rw [cnt]
    exact (mem_filter.mp hw).2
  · apply dense_twins h a allow low sz
    rw [sum_image inj.injOn]
    change (∑ w, n w) ≤ (∑ w ∈ S, (labels d.outsideProduct (f w)).card) + 10000*Fintype.card (Twin d)
    simp_rw [cnt]
    have small : (∑ _w : Twin d, (10000:ℕ)) = 10000 * Fintype.card (Twin d) := by
      rw [sum_const,card_univ,smul_eq_mul,Nat.mul_comm]
    rw [←small]
    unfold S
    rw [sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro w _
    split <;> omega
  · intro r hr
    exact ne_of_gt (((a.prod 0).2.trans_lt
      (Nat.pow_lt_pow_right (by have := h.big; omega : 1 < u)
        (by decide : 1195 < 1400))).trans_le (high r hr))
  · intro r hr
    obtain ⟨w,_,rfl⟩ := mem_image.mp hr
    rw [cnt]
    exact (twin_stock h a rhi allow hx w).2

#print axioms many_twins
end E1189.Ten
