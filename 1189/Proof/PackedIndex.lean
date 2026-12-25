import PackedBlocks
import PackedTuple
namespace E1189.Packed
open Finset
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {N b s i j w k t x y r : ℕ}

variable {B L R a q d z : ℕ}
theorem row_div (hb : 0 < b) (hi : i < b) (j : ℕ) :
    (j*b+i) / b = j := by
  rw [Nat.add_comm,Nat.add_mul_div_right _ _ hb,Nat.div_eq_of_lt hi,zero_add]

theorem row_dig (h : i < k) (d z : ℕ) :
    digit B (z * B^k + d) i = digit B d i := by
  have pow : B^k = B^i * (B * B^(k-(i+1))) := by
    rw [←pow_succ',←pow_add]
    congr 1
    omega
  by_cases e : B = 0
  · simp [digit,e,show k ≠ 0 by omega]
  have pos : 0 < B^i := Nat.pow_pos (Nat.pos_of_ne_zero e)
  have eq : z * B^k = B^i * (B * (B^(k-(i+1)) * z)) := by
    rw [pow,Nat.mul_comm z,Nat.mul_assoc,Nat.mul_assoc]
  rw [digit,eq,Nat.add_comm,Nat.add_mul_div_left _ _ pos,Nat.add_mul_mod_self_left]
  rfl

theorem edge_quo (hs : 0 < s) (j : ℕ) (hb : 0 < b) :
    edge (b*s) j = edge s (edge b j) := by
  unfold edge
  have e : b*s = (b-1)*s+s := by rw [←Nat.succ_mul,show (b-1).succ = b by omega]
  rw [Nat.add_mul,←Nat.mul_assoc]
  omega

def addr (L R z d a x q : ℕ) := (((z*L+d)*L+a)*R+x)*R+q

theorem addr_lt (hz : z < B) (hd : d < L) (ha : a < L) (hx : x < R) (hq : q < R) :
    addr L R z d a x q < B*L*L*R*R :=
  inner_lt (inner_lt (inner_lt (inner_lt hz hd) ha) hx) hq

theorem addr_fields (z d : ℕ) (ha : a < L) (hx : x < R) (hq : q < R) :
    let t := addr L R z d a x q
    t / (R*(R*L)) = z*L+d ∧ t/(R*R) = (z*L+d)*L+a ∧ t/R%R=x ∧ t%R=q := by
  have rp : 0 < R := by omega
  have lp : 0 < L := by omega
  simp only [addr,← Nat.div_div_eq_div_mul,row_div rp hq,row_div rp hx,row_div lp ha,
    Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hq,Nat.mod_eq_of_lt hx,and_self]

#print axioms addr_fields
end E1189.Packed
