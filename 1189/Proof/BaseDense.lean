import WideBase

/-! # The full small-prime base with a sparse set of exclusions -/
namespace E1189.BaseDense
open Finset Chain Chain.Digits Construct.Data Construct.Data.WideBase
set_option maxHeartbeats 1400000
variable {E : Finset ℕ} {a y x n b r : ℕ}

theorem blocked_small (hc : 16*E.card+16 ≤ a) (ha : ∀ p ∈ E, a ≤ p) (z : ℕ) :
    16 * (blocked E z).card ≤ z := by
  have h : (blocked E z).card ≤ E.card * (z/a) := by
    apply card_biUnion_le.trans
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum fun p hp =>
      card_image_le.trans ((card_range _).le.trans (Nat.div_le_div_left (ha p hp) (by omega)))
  exact (Nat.mul_le_mul_left _ h).trans (by
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ (by omega : 16 * E.card ≤ a)).trans (Nat.mul_div_le _ _))

theorem enough (hc : 16*E.card+16 ≤ a) (ha : ∀ p ∈ E, a ≤ p) (hn : n ≤ y) :
    n-1 ≤ (candidates (expo y) (ns E y) n).card := by
  have sub : WideBase.pool n ⊆ candidates (expo y) (ns E y) n ∪ blocked E (2*n) := by
    intro v hv
    obtain ⟨pos,sz,small⟩ := pool_properties hv
    apply mem_union.mpr
    by_cases h : ∀ p ∈ E, ¬ p ∣ v
    · exact Or.inl (mem_available.mpr ⟨pos,sz,dvd_previous hn pos sz h small⟩)
    · push Not at h
      obtain ⟨p,ep,pv⟩ := h
      exact Or.inr (mem_biUnion.mpr ⟨p,ep,multiple_mem pos sz pv⟩)
  have bound := (card_le_card sub).trans
    (card_union_le _ _)
  rw [card_pool] at bound
  have := blocked_small hc ha (2*n)
  omega

theorem foundation (hc : 16*E.card+16 ≤ a) (ha : ∀ p ∈ E, a ≤ p)
    (height : 8*y^2 ≤ x) : Foundation (ns E y) (expo y) (2*y) x where
  order := WideBase.order _ _
  primes _ hn := (mem_ns.mp hn).1
  expo := by
    intro p hp
    obtain ⟨pr,sz,_⟩ := mem_ns.mp hp
    exact Nat.log_pos pr.one_lt (by omega)
  bound := by
    intro p hp
    obtain ⟨pr,sz,_⟩ := mem_ns.mp hp
    exact Nat.pow_log_le_self _ (by have := pr.pos;omega)
  height := by rw [mul_pow,←mul_assoc];exact height
  enough _ hn := enough hc ha (mem_ns.mp hn).2.1

theorem base_budget (E : Finset ℕ) (y : ℕ) :
    Digits.count (expo y) (ns E y) ≤ 2*y^2 :=
  count_small E y

theorem digit_coprime (hn : n ∈ ns E y) (hp : b.Prime) (h : y < b ∨ b ∈ E) :
    n.Coprime b := by
  obtain ⟨pr,sz,ne⟩ := mem_ns.mp hn
  apply (Nat.coprime_primes pr hp).mpr
  rintro rfl
  exact h.elim sz.not_gt ne

/-- Top powers reserved in a single selector row. -/
def pinned (E : Finset ℕ) (y : ℕ) :=
  (ns E y).toFinset.image (fun p => p^expo y p)

theorem pinned_size (E : Finset ℕ) (y : ℕ) : (pinned E y).card ≤ y :=
  card_image_le.trans ((List.toFinset_card_le _).trans (length_le E y))

theorem pinned_stock (hr : 0 < r) (sz : 2*y*r ≤ x) :
    pinned E y ⊆ stockAt (expo y) (ns E y) x r := by
  intro n hn
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
  have mem := List.mem_toFinset.mp hp
  obtain ⟨pr,le,_⟩ := mem_ns.mp mem
  refine mem_available.mpr ⟨Nat.pow_pos pr.pos,?_,top_dvd _ mem⟩
  exact (Nat.pow_log_le_self _ (by have := pr.pos;omega)).trans
    ((Nat.le_div_iff_mul_le hr).mpr sz)

theorem pinned_contains (hn : n ∈ ns E y) : n^expo y n ∈ pinned E y :=
  mem_image_of_mem _ (List.mem_toFinset.mpr hn)

#print axioms foundation
#print axioms pinned_stock
end E1189.BaseDense
