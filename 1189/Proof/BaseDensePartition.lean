import BaseDenseDyadic
import SharpSmallMeanUpper

/-! # Medium groups with linear loss and logarithmically many bins -/
namespace E1189.SharpTail
open Finset
set_option maxHeartbeats 1500000
variable {P : Finset ℕ} {b d c K t x m n p q : ℕ} {i : ℕ × ℕ}

namespace Dyadic

theorem small_mass (ne : P.Nonempty) (hk : 0 < K) (hp : ∀ p ∈ P, K*P.card ≤ p) :
    mu P ≤ (1:ℚ) / K := by
  have kn : (0:ℚ) < K := Nat.cast_pos.mpr hk
  have cn : (0:ℚ) < P.card := Nat.cast_pos.mpr (card_pos.mpr ne)
  apply (le_div_iff₀ kn).mpr
  rw [mu,sum_mul]
  calc
    _ ≤ ∑ _p ∈ P, (1:ℚ) / P.card := by
      apply sum_le_sum
      intro p h
      have pos := (Nat.mul_pos hk (card_pos.mpr ne)).trans_le (hp p h)
      rw [div_mul_eq_mul_div,one_mul]
      apply (div_le_div_iff₀ (Nat.cast_pos.mpr pos) cn).mpr
      rw [one_mul]
      exact_mod_cast hp p h
    _ = 1 := by rw [sum_const,nsmul_eq_mul,mul_one_div,div_self cn.ne']

theorem total_mass (hd : 2 ≤ d) (hc : d ≤ c) (hb : d ≤ b) :
    mu (band (b^d) (b^c)) ≤ (c:ℚ)+4 := by
  have h := mass_upper hd hb (c-d)
  rw [Nat.add_sub_of_le hc] at h
  apply h.trans
  have de : (1:ℚ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  apply le_trans (div_le_self (by positivity) de)
  exact add_le_add_left (Nat.cast_le.mpr (Nat.sub_le c d)) _

theorem charge (hd : 2 ≤ d) (hc : d ≤ c) (ht : 2 ≤ t)
    (hk : t*(c+4) ≤ K) (hb : 4*K ≤ b) (x : ℕ) :
    let P := band (b^d) (b^c)
    t * (collisions x (P.image (key K)) (slice P K)).card ≤ x := by
  intro P
  have hck := (Nat.le_mul_of_pos_left (c+4) (show 0 < t by omega)).trans hk
  have kn : 0 < K := by omega
  have low : ∀ p ∈ P, 2*K ≤ p := by
    intro p hp
    have h := (mem_Ioc.mp (mem_filter.mp hp).1).1
    have k := Nat.le_self_pow (show d ≠ 0 by omega) b
    omega
  have pos : ∀ p ∈ P, 0 < p := fun _ h => (band_prime h).pos
  have col := collisions_scaled x (P.image (key K)) (slice P K)
    (fun _ _ _ hp => pos _ (mem_filter.mp hp).1)
    (disjoint _ _) (fun _ hi => small_mass (present hi) kn fun _ hp => price hi low pos hp)
  rw [exact_union] at col
  have cost : (t:ℚ) * ((1:ℚ)/K * mu P) ≤ 1 := by
    rw [one_div,←mul_assoc,←div_eq_mul_inv,div_mul_eq_mul_div]
    apply (div_le_iff₀ (Nat.cast_pos.mpr kn)).mpr
    rw [one_mul]
    apply (mul_le_mul_of_nonneg_left (total_mass hd hc (by omega)) (Nat.cast_nonneg _)).trans
    exact_mod_cast hk
  have z := mul_le_mul_of_nonneg_left col (Nat.cast_nonneg t)
  rw [mul_left_comm] at z
  have a := z.trans (mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg x))
  rw [mul_one] at a
  exact_mod_cast a

end Dyadic

open E1189.SharpTail.Dyadic

theorem medium_exists (hd : 2 ≤ d) (hc : d ≤ c) (ht : 2 ≤ t)
    (hk : t*(c+4) ≤ K) (hb : 4*K ≤ b) : Nonempty (Medium b d c K t x) := by
  let P := band (b^d) (b^c)
  have hck := (Nat.le_mul_of_pos_left (c+4) (show 0 < t by omega)).trans hk
  have kn : 0 < K := by omega
  have low : ∀ p ∈ P, 2*K ≤ p := by
    intro p hp
    have h := (mem_Ioc.mp (mem_filter.mp hp).1).1
    have k := Nat.le_self_pow (show d ≠ 0 by omega) b
    omega
  have high : ∀ p ∈ P, p ≤ b^c := fun _ h => (mem_Ioc.mp (mem_filter.mp h).1).2
  have pos : ∀ p ∈ P, 0 < p := fun _ h => (band_prime h).pos
  exact ⟨{
    ι := ℕ × ℕ
    I := P.image (key K)
    G := slice P K
    group := key K
    U := top P K
    count := Dyadic.count kn high
    exact_band := exact_union _ _
    dis := Dyadic.disjoint _ _
    inhabited := fun _ hi => present hi
    member := fun _ h => ⟨mem_image_of_mem _ h,mem_filter.mpr ⟨h,rfl⟩⟩
    fits := fun _ hi _ h => fit hi pos h
    top := fun _ hi => high _ (mem_filter.mp (contains_top hi)).1
    price := fun _ hi => price hi low pos (contains_top hi)
    loss := charge hd hc ht hk hb x }⟩

#print axioms medium_exists
end E1189.SharpTail
