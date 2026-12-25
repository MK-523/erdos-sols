import BaseDensePlanSize

/-! # Uniform overhead of all fixed rows -/
noncomputable section
namespace E1189.Dense.Concrete
open Finset SharpTail Joint
open scoped Classical
set_option maxHeartbeats 2200000

variable {t b x : ℕ} {s : Scale t} {m : Partition s b x}

namespace Wiring

theorem pay_sum {Y : Type} (h : s.At b x) (U : Finset Y) (f : Y → ℕ) {e k : ℕ}
    (count : U.card ≤ b^e) (cap : ∀ y ∈ U, f y ≤ b^k) (ex : e+k+1 ≤ 2*s.r) :
    t*(∑ y ∈ U, f y) ≤ x := by
  have limit : (∑ y ∈ U, f y) ≤ b^(e+k) := by
    rw [pow_add]
    apply (sum_le_card_nsmul _ _ _ cap).trans
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ count
  apply (Nat.mul_le_mul h.tol limit).trans
  rw [←pow_succ']
  exact (Nat.pow_le_pow_right h.pos ex).trans h.left

variable (v : Wiring m) (h : s.At b x)
include h

theorem pay_gate : t*(∏ i, (v.gate i-1)) ≤ x := by
  have := s.bounds
  have g : (∏ i, (v.gate i-1)) ≤ b :=
    (prod_le_prod' (fun i _ => Nat.sub_le (v.gate i) 1)).trans v.gate_bound
  apply (Nat.mul_le_mul h.tol g).trans
  rw [←pow_two]
  exact (Nat.pow_le_pow_right h.pos (by omega : 2 ≤ 2*s.r)).trans h.left

theorem pay_left : t*(∑ i : Fin (count s), (v.H (.inl i) - N s b i.val)) ≤ x := by
  have := s.bounds
  have := h.big
  apply pay_sum h _ _ (e:=1) (k:=s.r-s.c+1)
  · rw [card_univ,Fintype.card_fin,pow_one]
    exact (count_le _).trans (by omega)
  · exact fun _ _ => (Nat.sub_le _ _).trans (v.selector_upper _)
  · omega

theorem pay_right : t*(∑ j : J m, (v.H (.inr j) - Fintype.card (Q m j))) ≤ x := by
  have := s.bounds
  apply pay_sum h _ _ (e:=s.c) (k:=s.r-s.c+1)
  · rw [card_univ]
    apply le_trans _ (medium_size m)
    rw [Fintype.card_sigma]
    calc
      _ = ∑ _j : J m, 1 := by simp
      _ ≤ _ := sum_le_sum fun j _ => Data.qp m j
  · exact fun _ _ => (Nat.sub_le _ _).trans (v.selector_upper _)
  · omega

theorem pay_big : t*(∑ i : I s b, (p s b i - b^s.τ)) ≤ x := by
  have := s.bounds
  apply pay_sum h _ _ (e:=s.r-s.c) (k:=s.r-s.c)
  · rw [card_univ]
    exact large_size h
  · exact fun i _ => (Nat.sub_le _ _).trans (mem_Ioc.mp (mem_filter.mp (p_range h.base i)).1).2
  · omega

theorem pay_medium (M : Partition s b x) : t*(∑ i : Sigma (Q M), (q M i - 1)) ≤ x := by
  have := s.bounds
  apply pay_sum h _ _ (e:=s.c) (k:=s.c)
  · rw [card_univ]
    exact medium_size _
  · exact fun i _ => (Nat.sub_le _ _).trans (mem_Ioc.mp (mem_filter.mp (q_mem M i)).1).2
  · omega

theorem pay_extras (F : Finset (Finset ℕ)) : t*v.extras F ≤ x := by
  have := s.bounds
  have := Numeric.scale_info s
  have := h.big
  have le := Extra.stock_total (origin v) F (N s b) (b^s.τ)
  rw [v.points] at le
  apply (Nat.mul_le_mul_left _ le).trans
  rw [mul_sum]
  apply pay_sum h _ _ (e:=1) (k:=1+s.τ+(s.r-s.c))
  · rw [card_range,pow_one]
    exact (count_le _).trans (by omega)
  · intro j hj
    rw [pow_add,pow_add,pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ v.gate_bound)
      (group_large h ⟨j,mem_range.mp hj⟩)
  · omega

theorem overhead_bound (F : Finset (Finset ℕ)) : t*v.overhead F ≤ 7*x := by
  have := h.base_negligible v.E
  have := pay_gate v h
  have := pay_left v h
  have := pay_right v h
  have := pay_big h
  have := pay_medium h m
  have := pay_extras v h F
  simp only [overhead,fixed,Nat.mul_add]
  omega

#print axioms overhead_bound
end Wiring
end E1189.Dense.Concrete
