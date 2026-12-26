import Std

namespace Lengths475

def K (t : Nat) := 8*t+8
def H (t : Nat) := 16*t*(K t+3)+4*K t+20
def D (t : Nat) := 128*t*H t^2
def h (t : Nat) := 4096*D t^2
def nBound (t : Nat) := (H t+1)*(h t^2+H t)+H t

theorem monotoneMul {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a*c ≤ b*d :=
  Nat.mul_le_mul h1 h2

theorem tableSwap (d l : Nat) (hd : 1 ≤ d) (hh : 4096*d^2 ≤ l) :
    l ≤ 8*(l/4 - 6*d - 1) ∧ 768*d^2 < l := by
  have h1 := Nat.mul_le_mul_left d hd
  rw [Nat.mul_one, ← Nat.pow_two] at h1
  omega

theorem prefixCount (t : Nat) : 4*(t+1) < K t - 1 ∧
    1 + 2*(t+1) < ((K t - 1) + 1)/2 := by
  unfold K
  omega

theorem reserve (t : Nat) :
    (K t+1)*(t+1) < H t ∧ 2*K t + 2 + 4*t*(K t+2) < H t ∧
    2*K t + 2 + 14*t ≤ H t ∧ 4*K t+4 < H t := by
  unfold H
  rw [Nat.mul_add, Nat.mul_comm (K t+1) t, Nat.mul_one]
  simp only [Nat.mul_add, Nat.mul_one, Nat.mul_assoc, Nat.mul_two]
  omega

theorem crowded (p q n t : Nat) (sum : p+q=n) (less : q ≤ H t*p+H t)
    (many : nBound t ≤ n) : h t^2 + H t ≤ p := by
  have hp : p+q ≤ (H t+1)*p + H t := by rw [Nat.add_mul, Nat.one_mul]; omega
  unfold nBound at many
  have aux : (H t+1)*(h t^2+H t) ≤ (H t+1)*p := by omega
  exact Nat.le_of_mul_le_mul_left aux (by omega)

theorem sizes (t u : Nat) (ht : 1 ≤ t) (hu : 1 ≤ u) :
    4*t*(3*u+2)^2 ≤ 128*t*u^2 ∧
    2+2*(2*t*(2*u+3))+t*(3*u+1) ≤ 128*t*u^2 ∧
    2*t*(2*u+3)*(2+t*(3*u+1))+2 ≤ 4096*(128*t*u^2)^2 := by
  let b := t*u^2
  have h1 : t ≤ b := Nat.le_mul_of_pos_right _ (by exact Nat.pow_pos hu)
  have h2 : t*u ≤ b := by
    apply Nat.mul_le_mul_left
    rw [Nat.pow_two]
    exact Nat.le_mul_of_pos_right _ hu
  have he : t*(3*u+1) ≤ 4*b := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
    omega
  have hf : 2*t*(2*u+3) ≤ 10*b := by
    rw [Nat.mul_assoc, Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm t 3]
    omega
  have hb : 1 ≤ b := by omega
  have hq : 1 ≤ b*b := by exact Nat.mul_pos hb hb
  have hi : (3*u+2)^2 ≤ 25*u^2 := by
    rw [Nat.pow_two, Nat.pow_two]
    have a := monotoneMul (show 3*u+2 ≤ 5*u by omega) (show 3*u+2 ≤ 5*u by omega)
    rw [Nat.mul_assoc, Nat.mul_left_comm u 5, ← Nat.mul_assoc 5 5] at a
    exact a
  have h3 := Nat.mul_le_mul_left (4*t) hi
  rw [Nat.mul_assoc 4 t (25*_ ), Nat.mul_left_comm t 25, ← Nat.mul_assoc 4 25] at h3
  have hm := monotoneMul hf (show 2+t*(3*u+1) ≤ 6*b by omega)
  rw [Nat.mul_assoc 10, Nat.mul_left_comm b 6, ← Nat.mul_assoc 10 6] at hm
  simp only [Nat.mul_assoc 128 t (u^2)]
  have hp : (128*b)^2 = 16384*(b*b) := by
    rw [Nat.pow_two, Nat.mul_assoc 128 b, Nat.mul_left_comm b 128, ← Nat.mul_assoc 128 128]
  rw [hp]
  omega

end Lengths475
#print axioms Lengths475.tableSwap
#print axioms Lengths475.prefixCount
#print axioms Lengths475.reserve
#print axioms Lengths475.crowded
#print axioms Lengths475.sizes

