import Ratios

/-! Adjacent odd integers congruent to 1 modulo 2d give comparison
lengths. Their ratio class is the integer quotient by the difference. -/
namespace Credit357
open Finset
set_option maxHeartbeats 2600000
variable {S : ℕ → ℕ} {m n i j d Q k q p : ℕ}

def oddLen (d Q : ℕ) := 2*d*Q+1

lemma odd_next (d Q : ℕ) : oddLen d (Q+1) = oddLen d Q + 2*d := by
  unfold oddLen
  rw [Nat.mul_succ]
  omega

lemma odd_pos (d Q : ℕ) : 0 < oddLen d Q := Nat.succ_pos _

lemma odd_order (dp : 0 < d) (Q : ℕ) : oddLen d Q < oddLen d (Q+1) := by
  rw [odd_next]
  omega

lemma odd_upper (d : ℕ) (hp : 1 ≤ Q) :
    oddLen d (Q+1) ≤ 3 * oddLen d Q := by
  have w := Nat.mul_le_mul_left (2*d) hp
  rw [odd_next]
  unfold oddLen
  omega

def cellMultiplier (S : ℕ → ℕ) (m d Q k : ℕ) :=
  (ratioClass S m Q).filter (fun x => spread x / (2*d) = 2*k+1)

lemma quotient_len (dp : 0 < d) {z : ℕ} (zp : 0 < z) (Q : ℕ) :
    (oddLen d Q * z) / (2*d*z) = Q := by
  have pos : 0 < 2*d*z := Nat.mul_pos (by omega) zp
  have lt : z < 2*d*z := by
    have := Nat.mul_le_mul_right z (show 2 ≤ 2*d by omega)
    omega
  have e : oddLen d Q*z = Q*(2*d*z) + z := by
    unfold oddLen
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (2*d) Q,Nat.mul_assoc Q]
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul pos, Nat.succ_mul Q]
    omega
  · rw [Nat.le_div_iff_mul_le pos]
    omega

lemma cell_member (g : Increasing S m n) (dp : 0 < d)
    (eqp : p = oddLen d (Q+1)) (eqq : q = oddLen d Q)
    (im : i+p*(2*k+1) ≤ m) (jm : j+q*(2*k+1) ≤ m)
    (eq : S (i+p*(2*k+1))-S i = S (j+q*(2*k+1))-S j) :
    (i,i+p*(2*k+1),j,j+q*(2*k+1)) ∈ cellMultiplier S m d Q k := by
  have qp : 0 < q := by rw [eqq]; exact odd_pos _ _
  have vp := Nat.mul_pos qp (show 0 < 2*k+1 by omega)
  have pq : p = q+2*d := by rw [eqp,eqq,odd_next]
  have len := Nat.mul_lt_mul_of_pos_right (show q < p by omega) (show 0 < 2*k+1 by omega)
  have e : spread (i,i+p*(2*k+1),j,j+q*(2*k+1)) = 2*d*(2*k+1) := by
    simp only [spread,Nat.add_sub_cancel_left,pq,Nat.add_mul q (2*d)]
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,?_⟩,?_⟩
  · exact mem_pairs.mpr ⟨by omega,by omega,longer_first g vp len im jm eq,jm,eq⟩
  · rw [ratioIndex,e]
    change (j+q*(2*k+1)-j)/(2*d*(2*k+1)) = Q
    rw [Nat.add_sub_cancel_left,eqq]
    exact quotient_len dp (by omega) Q
  · rw [e,Nat.mul_div_cancel_left _ (by omega)]

theorem cell_multipliers_le (S : ℕ → ℕ) (m d q h : ℕ) :
    ∑ k ∈ range h, (cellMultiplier S m d q k).card ≤ (ratioClass S m q).card := by
  have dis : (range h : Set ℕ).PairwiseDisjoint (cellMultiplier S m d q) := by
    intro x _ y _ ne
    apply disjoint_left.mpr
    intro z hx hy
    have e : 2*x+1 = 2*y+1 := (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
    omega
  rw [← card_biUnion dis]
  apply card_le_card
  intro t ht
  obtain ⟨k,_,mem⟩ := mem_biUnion.mp ht
  exact (mem_filter.mp mem).1

#print axioms cell_member
#print axioms cell_multipliers_le
end Credit357
