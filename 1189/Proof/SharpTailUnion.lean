import SharpTailCount

/-! # First-moment losses for excluded divisors and group collisions

A collision may use the same prime twice. Thus bounding marked products
by the square of each group's reciprocal mass also excludes repeated primes.
-/
namespace E1189.SharpTail
open Finset
set_option maxHeartbeats 1500000
variable {P : Finset ℕ} {x A B p q : ℕ}

def touched (x : ℕ) (P : Finset ℕ) := (Icc 1 x).filter fun n => ∃ p ∈ P, p ∣ n

theorem union_cost {ι : Type} (X : Finset ℕ) (I : Finset ι) (D : ι → Finset ℕ)
    (cost : ι → ℚ) (all : ∀ n ∈ X, ∃ i ∈ I, n ∈ D i)
    (pay : ∀ i ∈ I, ((D i).card : ℚ) ≤ cost i) :
    (X.card : ℚ) ≤ ∑ i ∈ I, cost i := by
  have sub : X ⊆ I.biUnion D := fun n hn => mem_biUnion.mpr (all n hn)
  apply le_trans _ (sum_le_sum pay)
  exact_mod_cast (card_le_card sub).trans card_biUnion_le

theorem one_cost (x : ℕ) (hp : 0 < p) :
    (((Icc 1 x).filter (p ∣ ·)).card : ℚ) ≤ (x:ℚ) * (1/p) := by
  have h := multiples x p
  unfold indicator at h
  rw [sum_boole] at h
  rw [h,← mul_div_assoc,mul_one]
  exact floor_upper x hp

theorem first_cost (x : ℕ) (pos : ∀ p ∈ P, 0 < p) :
    ((touched x P).card : ℚ) ≤ x * mu P := by
  rw [mu,mul_sum]
  apply union_cost _ _ (fun p => (Icc 1 x).filter (p ∣ ·))
  · intro n hn
    obtain ⟨mem,p,hp,dv⟩ := mem_filter.mp hn
    exact ⟨p,hp,mem_filter.mpr ⟨mem,dv⟩⟩
  · exact fun p hp => one_cost x (pos p hp)

def products (P : Finset ℕ) := (P ×ˢ P).image (fun pq => pq.1 * pq.2)

theorem collision (x : ℕ) (pos : ∀ p ∈ P, 0 < p) :
    ((touched x (products P)).card : ℚ) ≤ x * (mu P)^2 := by
  calc
    _ ≤ ∑ pq ∈ P ×ˢ P, (x:ℚ) * (1 / ((pq.1 * pq.2 : ℕ) : ℚ)) := by
      apply union_cost _ _ (fun pq => (Icc 1 x).filter ((pq.1 * pq.2) ∣ ·))
      · intro n hn
        obtain ⟨mem,u,hu,dv⟩ := mem_filter.mp hn
        obtain ⟨pq,hpq,rfl⟩ := mem_image.mp hu
        exact ⟨pq,hpq,mem_filter.mpr ⟨mem,dv⟩⟩
      · intro pq h
        exact one_cost x (Nat.mul_pos (pos _ (mem_product.mp h).1) (pos _ (mem_product.mp h).2))
    _ = x * (mu P)^2 := by
      rw [← mul_sum]
      congr 1
      rw [sum_product,pow_two,mu,sum_mul]
      apply sum_congr rfl
      intro p _
      rw [mul_sum]
      apply sum_congr rfl
      intro q _
      rw [div_mul_div_comm,one_mul,Nat.cast_mul]

variable {ι : Type}

def collisions (x : ℕ) (I : Finset ι) (G : ι → Finset ℕ) :=
  I.biUnion fun i => touched x (products (G i))

theorem collisions_bound (x : ℕ) (I : Finset ι) (G : ι → Finset ℕ)
    (pos : ∀ i ∈ I, ∀ p ∈ G i, 0 < p) :
    ((collisions x I G).card : ℚ) ≤ x * ∑ i ∈ I, (mu (G i))^2 := by
  rw [mul_sum]
  exact union_cost _ _ (fun i => touched x (products (G i))) _
    (fun _ h => mem_biUnion.mp h) (fun i hi => collision x (pos i hi))

theorem collisions_scaled (x : ℕ) (I : Finset ι) (G : ι → Finset ℕ)
    (pos : ∀ i ∈ I, ∀ p ∈ G i, 0 < p)
    (dis : Set.PairwiseDisjoint (↑I : Set ι) G)
    {m : ℚ} (h : ∀ i ∈ I, mu (G i) ≤ m) :
    ((collisions x I G).card : ℚ) ≤ x * (m * mu (I.biUnion G)) := by
  apply (collisions_bound x I G pos).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold mu
  rw [sum_biUnion dis,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (h i hi) (mu_nn _)

#print axioms collision
#print axioms collisions_scaled
end E1189.SharpTail
