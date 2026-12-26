import Std

namespace Lengths475

def K (t : Nat) := 8*t+8
def H (t : Nat) := 32*(t+1)
def D (t : Nat) := 128*t*H t
def h (t : Nat) := 4096*D t^2
def nBound (t : Nat) := 2*H t+H t^2+3*H t*h t^2+1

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
    2*K t + 2 + 6*(t+1) < H t ∧ 2*K t + 2 + 14*t ≤ H t := by
  unfold H K
  omega

theorem crowded (p q n t : Nat) (sum : p+q=n)
    (hp : p ≤ H t + H t*h t^2)
    (hq : q ≤ H t + H t*(H t+2*h t^2))
    (many : nBound t ≤ n) : False := by
  unfold nBound at many
  rw [Nat.mul_add, Nat.mul_left_comm (H t) 2] at hq
  rw [Nat.pow_two (H t), Nat.mul_assoc 3] at many
  omega

theorem sizes (t u : Nat) (ht : 1 ≤ t) (hu : 1 ≤ u) :
    16*t*(3*u+2) ≤ 128*t*u ∧
    2+2*(2*t*(2*u+3))+t*(3*u+1) ≤ 128*t*u ∧
    2*t*(2*u+3)*(2+t*(3*u+1))+2 ≤ 4096*(128*t*u)^2 := by
  let b := t*u
  have h1 : t ≤ b := Nat.le_mul_of_pos_right _ hu
  have h2 : t*u ≤ b := Nat.le_refl _
  have he : t*(3*u+1) ≤ 4*b := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
    omega
  have hf : 2*t*(2*u+3) ≤ 10*b := by
    rw [Nat.mul_assoc, Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm t 3]
    omega
  have hb : 1 ≤ b := by omega
  have hq : 1 ≤ b*b := by exact Nat.mul_pos hb hb
  have h3 : 16*t*(3*u+2) ≤ 80*b := by
    rw [Nat.mul_assoc, Nat.mul_add, Nat.mul_left_comm t 3, Nat.mul_two]
    omega
  have hm := monotoneMul hf (show 2+t*(3*u+1) ≤ 6*b by omega)
  rw [Nat.mul_assoc 10, Nat.mul_left_comm b 6, ← Nat.mul_assoc 10 6] at hm
  simp only [Nat.mul_assoc 128 t u]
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

