import PowerSplit
import Pins
import Sharp

namespace E552.Reg
open E552.Unrestricted

private theorem sqpred (k : Nat) (pos : 0 < k) :
    k^2+1 = (k-1)^2+2*k := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  simp only [Nat.succ_sub_one,Nat.succ_eq_add_one,Nat.pow_two,Nat.mul_add,Nat.add_mul,
    Nat.one_mul,Nat.mul_one]
  omega

/-- Arbitrarily long simultaneous exclusions for graphs without any labels. -/
theorem host_block (h : UnboundedSaving) (a J L : Nat) :
    ∃ k, L ≤ k ∧ a ≤ k ∧ ∀ j, j ≤ J → ¬ Host ((k+j)^2) (k+j-a) := by
  obtain ⟨r,hr,_,block⟩ := unrestricted_iff_blocks.mp h (a+4) (J+1)
    (L+3*(a+4)+2*J+8) (by omega)
  refine ⟨r+1,by omega,by omega,?_⟩
  intro j hj witness
  let k := r+1+j
  let d := r-(a+4)
  have f := block ((k-1)^2)
    (Nat.pow_le_pow_left (show r ≤ k-1 by unfold k; omega) 2)
    (Nat.pow_le_pow_left (show k-1 ≤ r+(J+1) by unfold k; omega) 2)
  have kk : k^2+1 = (k-1)^2+2*k := sqpred k (by unfold k; omega)
  have dd : d+2*2 ≤ k-a := by unfold d k; omega
  obtain ⟨G,s,u,lo⟩ := witness
  have host : Host (k^2) (d+2*2) :=
    ⟨G,s,u,fun x hx => Nat.le_trans dd (lo _ hx)⟩
  have bounds : (k-1)^2+d ≤ k^2 ∧ k^2 ≤ (k-1)^2+d+2*d := by
    unfold k d at *
    omega
  have sub := shrinkMany (t:=2) (d:=d) (m:=k^2-((k-1)^2+d)) host (by omega) (by omega)
  rw [Nat.sub_sub_self bounds.1] at sub
  exact forces_iff.mp f ((host_iff _ _).mp sub)

/-- Regular square tests can be required across a full block starting
at a prescribed congruence class, separately at every loss. -/
def CongruenceTests : Prop :=
  ∀ a J L m z : Nat, z < m →
    ∃ k : Nat, L ≤ k ∧ 2*a+1 ≤ k ∧ k % m = z ∧
      ∀ j : Nat, j ≤ J → ¬ RegularHost ((k+j)^2) (k+j-(2*a+1))

theorem residue_in_range {m z : Nat} (hz : z<m) (r : Nat) :
    ∃ k, r ≤ k ∧ k ≤ r+2*m ∧ k%m=z := by
  let k := z + m*(r/m+1)
  have e : k%m=z := by
    rw [show k = z + m*(r/m+1) from rfl,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hz]
  have := Nat.mod_add_div r m
  have := Nat.mod_lt r (by omega : 0<m)
  refine ⟨k,?_,?_,e⟩ <;> unfold k <;> rw [Nat.mul_succ] <;> omega

theorem prescribed_block (h : UnboundedSaving) (a J L m z : Nat) (hz : z<m) :
    ∃ k : Nat, L ≤ k ∧ 2*a+1 ≤ k ∧ k % m = z ∧
      ∀ j : Nat, j ≤ J → ¬ RegularHost ((k+j)^2) (k+j-(2*a+1)) := by
  obtain ⟨r,hr,ar,no⟩ := host_block h (2*a+1) (J+2*m) L
  obtain ⟨k,rk,kr,e⟩ := residue_in_range hz r
  refine ⟨k,by omega,by omega,e,?_⟩
  rintro j hj ⟨G,s,u,eq⟩
  have t := no (k+j-r) (by omega)
  rw [show r+(k+j-r) = k+j by omega] at t
  exact t ⟨G,s,u,fun x hx => Nat.le_of_eq (eq x hx).symm⟩

theorem iff_progression (M Z J : Nat → Nat) (lt : ∀ a, Z a < M a) :
    UnboundedSaving ↔ ∀ a L : Nat, ∃ k : Nat,
      L ≤ k ∧ 2*a+1 ≤ k ∧ k % M a = Z a ∧
      ∀ j : Nat, j ≤ J a → ¬ RegularHost ((k+j)^2) (k+j-(2*a+1)) := by
  refine ⟨fun h a L => prescribed_block h a (J a) L (M a) (Z a) (lt a),?_⟩
  intro h
  apply odd_equivalence.mpr
  intro a L
  obtain ⟨k,kl,ka,_,no⟩ := h a L
  exact ⟨k,kl,ka,no 0 (Nat.zero_le _)⟩

theorem iff_congruences : UnboundedSaving ↔ CongruenceTests := by
  refine ⟨prescribed_block,?_⟩
  intro h
  apply odd_equivalence.mpr
  intro a L
  obtain ⟨k,kl,ka,_,no⟩ := h a 0 L 1 0 (by decide)
  exact ⟨k,kl,ka,no 0 (Nat.zero_le _)⟩

#print axioms host_block
#print axioms iff_progression
#print axioms iff_congruences
/-- The square of the factorial. -/
def stride : Nat → Nat
  | 0 => 1
  | n+1 => stride n * (n+1)^2

theorem stride_positive (n : Nat) : 0 < stride n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos ih (Nat.pow_pos (Nat.succ_pos _))

theorem stride_div {b n : Nat} (pos : 0 < b) (le : b ≤ n) : b^2 ∣ stride n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [stride]
    by_cases h : b = n+1
    · rw [h]; exact Nat.dvd_mul_left _ _
    · exact Nat.dvd_mul_right_of_dvd (ih (by omega)) _

/-- A whole block and its two margins avoid every prime power. -/
theorem factorial_window {w J k : Nat}
    (rem : k % stride (2*w+J+2) = w+2) (big : w+2 < k) :
    ∀ x : Nat, k-w ≤ x → x ≤ k+J+w → ¬ Gap.IsPrimePower x := by
  intro x low high
  let b := x-(k-(w+2))
  have hb : 2 ≤ b := by unfold b; omega
  have bx : b < x := by unfold b; omega
  have bn : b ≤ 2*w+J+2 := by unfold b; omega
  apply Gap.split_bad hb bx
  have h := Nat.mod_add_div k (stride (2*w+J+2))
  rw [rem] at h
  rw [show x-b = stride (2*w+J+2)*(k/stride (2*w+J+2)) by unfold b; omega]
  exact Nat.dvd_mul_right_of_dvd (stride_div (by omega) bn) _

theorem stride_size (w J : Nat) : w+2 < stride (2*w+J+2) := by
  let n := 2*w+J+2
  have h := Nat.le_of_dvd (stride_positive n)
    (stride_div (b:=n) (by unfold n; omega) (Nat.le_refl _))
  rw [Nat.pow_two] at h
  have := Nat.mul_le_mul_left n (show 2 ≤ n by unfold n; omega)
  rw [Nat.mul_two] at this
  unfold n at *
  omega

theorem iff_prime_free_blocks (W J : Nat → Nat) :
    UnboundedSaving ↔ ∀ a L : Nat, ∃ k : Nat, L ≤ k ∧ 2*a+1 ≤ k ∧
      k % stride (2*W a+J a+2) = W a+2 ∧
      (∀ x : Nat, k-W a ≤ x → x ≤ k+J a+W a → ¬ Gap.IsPrimePower x) ∧
      ∀ j : Nat, j ≤ J a → ¬ RegularHost ((k+j)^2) (k+j-(2*a+1)) := by
  constructor
  · intro h a L
    obtain ⟨k,hk,ka,rem,bad⟩ :=
      prescribed_block h a (J a) (L+W a+3) _ _ (stride_size (W a) (J a))
    exact ⟨k,by omega,ka,rem,factorial_window rem (by omega),bad⟩
  · intro h
    apply odd_equivalence.mpr
    intro a L
    obtain ⟨k,kl,ka,_,_,bad⟩ := h a L
    exact ⟨k,kl,ka,bad 0 (Nat.zero_le _)⟩

#print axioms factorial_window
#print axioms iff_prime_free_blocks
end E552.Reg
