import BaseDenseReserve
import JointGate

/-! # Explicit widths and reciprocal sum for the large-prime coordinates -/
namespace E1189.Dense.Numeric
open Finset SharpTail Aux
set_option maxHeartbeats 2400000
variable {t b x K p q a m n A : ℕ} {s : Scale t} {P : Finset ℕ}

variable {I : Type} [Fintype I]

theorem lo_price (h : s.At b x) (hb : threshold s K ≤ b) (hp : b^s.c ≤ p) :
    (1:ℚ) / lo s p ≤ (2*reserve s:ℚ) * (1/p) := by
  have pos : 0 < lo s p := (Nat.pow_pos h.pos).trans_le (lo_lower hb hp)
  have ppos := (Nat.pow_pos h.pos).trans_le hp
  rw [←mul_div_assoc,mul_one]
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr pos) (Nat.cast_pos.mpr ppos)).mpr
  rw [one_mul]
  have cap : p ≤ 2*reserve s*lo s p := by
    have v : p < reserve s * (lo s p+1) := Nat.lt_mul_div_succ _ (reserve_pos s)
    apply v.le.trans
    rw [Nat.mul_comm 2, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  exact_mod_cast cap

theorem price_total (h : s.At b x) (hb : threshold s K ≤ b) (p : I → ℕ)
    (inj : Function.Injective p) (mem : ∀ i, p i ∈ band (b^s.c) (b^s.r)) :
    (∑ i, (1:ℚ)/lo s (p i)) ≤ 2*reserve s*((s.r:ℚ)+4) := by
  have := s.bounds
  have cap := h.big
  have sum : (∑ i, (1:ℚ)/p i) ≤ (s.r:ℚ)+4 := by
    apply le_trans _ (SharpTail.Dyadic.total_mass (d:=s.c) (c:=s.r) (b:=b)
      (by omega) (by omega) (by omega))
    rw [mu]
    have sub : univ.image p ⊆ band (b^s.c) (b^s.r) := by
      intro q hq
      obtain ⟨i,_,rfl⟩ := mem_image.mp hq
      exact mem i
    have z := sum_le_sum_of_subset_of_nonneg (f:=fun q : ℕ => (1:ℚ)/q)
      sub (fun _ _ _ => by positivity)
    rw [sum_image inj.injOn] at z
    exact z
  apply le_trans _ (mul_le_mul_of_nonneg_left sum (by positivity : (0:ℚ) ≤ 2*reserve s))
  rw [mul_sum]
  exact sum_le_sum fun i _ => lo_price h hb (mem_Ioc.mp (mem_filter.mp (mem i)).1).1.le

theorem room (h : s.At b x) (hb : threshold s K ≤ b) (hm : m ≤ s.r)
    (p : I → ℕ) (inj : Function.Injective p)
    (mem : ∀ i, p i ∈ band (b^s.c) (b^s.r)) :
    Joint.Book.Room I s.D (b^s.β) m (fun i => lo s (p i)) := by
  have info := scale_info s
  have sz (i : I) := lo_lower hb (mem_Ioc.mp (mem_filter.mp (mem i)).1).1.le
  have large (i : I) : 0 < lo s (p i) := (Nat.pow_pos h.pos).trans_le (sz i)
  refine ⟨info.1,large,fun i => ?_⟩
  have budget : 1 + ((m:ℚ) + ∑ j, (1:ℚ)/lo s (p j)) ≤ b := by
    apply le_trans (add_le_add_right
      (add_le_add (Nat.cast_le.mpr hm) (price_total h hb p inj mem)) 1)
    rw [←add_assoc]
    exact_mod_cast (room_bound hb).1
  have total : ((b^s.β)^2 * b^s.D) * (4*s.D) ≤ lo s (p i) := by
    apply (Nat.mul_le_mul_left _ (room_bound hb).2).trans
    rw [←pow_mul,←pow_add,←pow_succ]
    exact (Nat.pow_le_pow_right h.pos (by omega)).trans (sz i)
  have rp : (0:ℚ) < lo s (p i) := Nat.cast_pos.mpr (large i)
  have dp : (0:ℚ) < s.D := Nat.cast_pos.mpr info.1
  have nn : (0:ℚ) ≤ 1 + ((m:ℚ) + ∑ j, (1:ℚ)/lo s (p j)) :=
    add_nonneg zero_le_one (add_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => by positivity))
  rw [one_div,inv_mul_eq_div]
  apply (div_le_div_iff₀ rp (by positivity : (0:ℚ) < 4*s.D)).mpr
  rw [one_mul]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nn budget s.D)
      (Nat.cast_nonneg ((b^s.β)^2))) (by positivity : (0:ℚ) ≤ 4*s.D)).trans
  exact_mod_cast total

#print axioms room
end E1189.Dense.Numeric
