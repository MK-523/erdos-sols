import BaseDenseCoordinates

/-! # Arithmetic and stock consequences of the simultaneous assignment -/
namespace E1189.Dense.Aux
open Finset Chain Chain.Digits Construct.Data Construct.Data.WideBase BaseDense SharpTail
set_option maxHeartbeats 2100000
variable {r c t b x u K : ℕ} {s : Scale t}


theorem for_groups (m : Medium b s.d s.c K t x) (hb : cutoff s.r s.c t K ≤ b) :
    Nonempty (Coordinates s b K ↥(indices s) (↥(indices s) ⊕ ↥m.I)) := by
  have h : Fintype.card ↥(indices s) ≤ s.r := by
    rw [Fintype.card_coe, indices, Nat.card_Ico];omega
  apply coordinates hb h
  rw [Fintype.card_sum,Fintype.card_coe (s:=m.I)]
  exact Nat.add_le_add h m.count

namespace Coordinates
variable {I J : Type} [Fintype I] [Fintype J] (v : Coordinates s b K I J)

theorem cop {i j : Index s.r s.c I J} (ne : i ≠ j) : (v.prime i).Coprime (v.prime j) :=
  (Nat.coprime_primes (v.all_prime i) (v.all_prime j)).mpr (v.prime.injective.ne ne)

theorem gate_selector (j : J) : v.G.Coprime (v.H j) := by
  exact Nat.coprime_prod_left_iff.mpr fun i _ =>
    Nat.coprime_prod_right_iff.mpr fun a _ =>
      v.cop (i:=.inl i) (j:=.inr (j,a)) (by simp)

theorem selectors_apart {i j : J} (ne : i ≠ j) : (v.H i).Coprime (v.H j) := by
  exact Nat.coprime_prod_left_iff.mpr fun a _ =>
    Nat.coprime_prod_right_iff.mpr fun z _ =>
      v.cop (i:=.inr (i,a)) (j:=.inr (j,z)) (by simp [ne])

theorem apart_base {n : ℕ} (hn : n ∈ ns v.E (b^s.d)) (i : Index s.r s.c I J) :
    n.Coprime (v.prime i) :=
  digit_coprime hn (v.all_prime i) (Or.inr (v.mem_E i))

theorem apart_large {p : ℕ} (hp : Nat.Prime p) (lo : b^s.d < p)
    (i : Index s.r s.c I J) : p.Coprime (v.prime i) := by
  have := s.bounds
  have small := v.most _ (v.mem_E i)
  have := Nat.le_self_pow (by omega : s.d ≠ 0) b
  exact (Nat.coprime_primes hp (v.all_prime i)).mpr (by omega)

theorem sparse : 16*v.E.card+16 ≤ v.u^3 := by
  have big := v.fine.big
  have ge : 32 ≤ v.u^2 := big.trans (Nat.le_self_pow (by decide) _)
  have cost := Nat.mul_le_mul_right (v.u^2) big
  rw [←pow_succ',show 2+1=3 from rfl] at cost
  have := v.size
  omega

theorem base (h : s.At b x) :
    Foundation (ns v.E (b^s.d)) (expo (b^s.d)) (2*b^s.d) x := by
  have := s.bounds
  apply BaseDense.foundation v.sparse v.least
  have big := v.fine.big.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) v.u).trans v.fine.to_base)
  rw [←pow_mul]
  apply (Nat.mul_le_mul_right _ (show 8 ≤ b by omega)).trans
  rw [←pow_succ']
  exact (Nat.pow_le_pow_right h.pos (by omega : s.d*2+1 ≤ 2*s.r)).trans h.left

theorem loss (x : ℕ) : Budget t x (touched x v.E) := by
  apply aux_loss (Nat.pow_pos v.u_pos) _ v.least
  rw [pow_succ']
  exact Nat.mul_le_mul v.fine.tol v.size

theorem large_selector (j : J) : b^s.d ≤ v.H j / 2 := by
  have := s.bounds
  have pos := (Nat.pow_pos v.u_pos).trans_le v.fine.left
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  rw [Nat.mul_comm]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (by omega : s.d ≤ s.r-s.c))).trans
    (v.selector_lower j)

theorem pinned_room (j : J) {N : ℕ} (lim : N ≤ b^(s.r-s.c)) :
    (pinned v.E (b^s.d)).card ≤ v.H j - N := by
  have := v.large_selector j
  have := v.selector_lower j
  have := pinned_size v.E (b^s.d)
  omega

theorem pinned_fit (j : J) (h : s.At b x) :
    pinned v.E (b^s.d) ⊆ stockAt (expo (b^s.d)) (ns v.E (b^s.d)) x (v.H j) := by
  have pos := (Nat.mul_pos (by decide : 0 < 2) (Nat.pow_pos h.pos)).trans_le (v.selector_lower j)
  exact h.top_stock pos ((v.selector_scale j).trans
    (Nat.pow_le_pow_right h.pos (Nat.sub_le _ _)))

#print axioms for_groups
#print axioms base
#print axioms loss
#print axioms pinned_room
#print axioms pinned_fit
end Coordinates
end E1189.Dense.Aux
