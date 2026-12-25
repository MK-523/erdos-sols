import DensePositions

/-! # Two negligible components of the initial size -/
noncomputable section
namespace E1189.Dense
open Finset SharpTail
open scoped Classical
set_option maxHeartbeats 2100000
variable {t b x u : ℕ} {s : Scale t} {P P₀ E : Finset ℕ}

theorem tuple_cost (h : s.At b x) :
    (tuples s b).card ≤ b^(2*s.r-s.β) := by
  let g := fun P : Finset ℕ => ∏ p ∈ P,p
  have prime (P) (hp : P ∈ tuples s b) : ∀ p ∈ P, Nat.Prime p :=
    fun p mem => band_prime ((mem_filter.mp hp).2.primes p mem)
  have inj : Set.InjOn g ↑(tuples s b) := fun P hp Q hq e =>
    BaseDense.prime_product_inj (prime P hp) (prime Q hq) e
  have sub : (tuples s b).image g ⊆ Icc 1 (b^(2*s.r-s.β)) := by
    intro n hn
    obtain ⟨P,hp,rfl⟩ := mem_image.mp hn
    have bp := (mem_filter.mp hp).2
    have lim := bp.allowed.high
    have high := (support_bounds h.base P (prime P hp) bp.separate).2
    exact mem_Icc.mpr ⟨prod_pos fun p mem => (prime P hp p mem).pos,
      high.trans (Nat.pow_le_pow_right h.pos (by omega))⟩
  rw [←card_image_of_injOn inj]
  simpa using card_le_card sub

theorem grid_cost (h : s.At b x) (hp : P ∈ tuples s b) :
    grid s b P ≤ b^(s.β-1) := by
  have bp := (mem_filter.mp hp).2
  have l : P.card ≤ s.D := (card_image_of_injOn bp.separate).ge.trans bp.allowed.size
  have top := s.gridRoom
  have := s.depth
  rw [show 8*s.D*s.τ = 8*(s.τ*s.D) by ring] at top
  have := Nat.mul_le_mul_left s.τ ((Nat.sub_le P.card 1).trans l)
  rw [grid,←pow_mul]
  exact Nat.pow_le_pow_right h.pos (by omega)

theorem positions_cost (h : s.At b x) : t*positions s b ≤ x := by
  have lim : positions s b ≤ ∑ _P ∈ tuples s b,b^(s.β-1) :=
    sum_le_sum fun _ hp => grid_cost h hp
  rw [sum_const,smul_eq_mul] at lim
  apply (Nat.mul_le_mul h.tol (lim.trans (Nat.mul_le_mul_right _ (tuple_cost h)))).trans
  rw [←pow_add,←pow_succ']
  apply le_trans _ h.left
  exact Nat.pow_le_pow_right h.pos (by have := s.bounds;omega)

variable (m : Partition s b x)

theorem initial_cost (h : s.At b x) (f : Aux.Fine s.r s.c t (K₀ s) b u)
    (ha : P₀ ∈ anchor s b) :
    t * SharpFill.value (rows m) (copies m) (minimum m P₀) ≤ x := by
  let a := fun j : m.ι => (P₀,({j} : Finset m.ι))
  let F := m.I.image a
  have sub : F ⊆ rows m := by
    intro w hw
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
    exact mem_product.mpr ⟨(mem_filter.mp ha).1,mem_filter.mpr
      ⟨mem_powerset.mpr (singleton_subset_iff.mpr hj), singleton_nonempty j⟩⟩
  have eq : SharpFill.value (rows m) (copies m) (minimum m P₀) =
      ∑ w ∈ F,minimum m P₀ w * copies m w := by
    symm
    apply sum_subset sub
    rintro ⟨P,J⟩ mem out
    have ne : ¬ (P=P₀ ∧ J.card = 1) := by
      rintro ⟨rfl,hj⟩
      obtain ⟨j,rfl⟩ := card_eq_one.mp hj
      have inc := mem_powerset.mp (mem_filter.mp (mem_product.mp mem).2).1
      exact out (mem_image_of_mem a (inc (mem_singleton_self _)))
    simp only [minimum,if_neg ne,zero_mul]
  have lim : (∑ w ∈ F,minimum m P₀ w * copies m w) ≤ ∑ _w ∈ F,b^s.c := by
    apply sum_le_sum
    intro w hw
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
    have kp : 0 < K₀ s := by have := s.tol;unfold K₀;positivity
    have p := ((Nat.le_mul_of_pos_left _ kp).trans (m.price j hj)).trans (m.top j hj)
    simpa [a,minimum,copies,mult] using p
  rw [sum_const,smul_eq_mul] at lim
  rw [eq]
  have size : F.card ≤ b := card_image_le.trans ((groups_small m f).trans f.to_base)
  apply (Nat.mul_le_mul h.tol (lim.trans (Nat.mul_le_mul_right _ size))).trans
  rw [←pow_succ',←pow_succ']
  exact (Nat.pow_le_pow_right h.pos (by have := s.bounds;omega)).trans h.left

#print axioms positions_cost
#print axioms initial_cost
end E1189.Dense
