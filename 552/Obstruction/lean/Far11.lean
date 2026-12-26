import Quant11
import Net11Equiv

namespace E552.Robust
open E552.Defect E552.Network E552.Reg E552.Unrestricted
variable {k c B a p t : Nat} {G H : Rows}

private theorem choose_t (cp : 1≤c) (big : 418*c^2≤k) (room : c+1≤2*a) :
    ∃ t, 3*c^2+4*c+(2*c+2)*t<k ∧ k ≤ 8*((t+1)*a) := by
  let t := k/(4*(c+1))
  have lo : t*(4*(c+1)) ≤ k := Nat.div_mul_le_self _ _
  have hi : k < (t+1)*(4*(c+1)) := by
    rw [Nat.add_mul,Nat.one_mul]
    exact Nat.lt_div_mul_add (by omega)
  have cc := Nat.mul_le_mul_right c cp
  rw [Nat.one_mul,←Nat.pow_two] at cc
  rw [show 4*(c+1)=2*(2*c+2) by omega,Nat.mul_comm t,Nat.mul_assoc] at lo
  have le := Nat.mul_le_mul_left (t+1) (show 4*(c+1)≤8*a by omega)
  rw [Nat.mul_left_comm (t+1) 8] at le
  exact ⟨t,by omega,by omega⟩

private theorem uniform {f a : Nat} (cp : 1≤c) (big : 418*c^2≤k)
    (space : k≤8*a)
    (dist : (k^2-4*c^2*k)*a ≤ (k-c+2*(k+2*(c+1)))*f) :
    k^2 ≤ 64*f := by
  have cc := Nat.mul_le_mul_right c cp
  rw [Nat.one_mul,←Nat.pow_two] at cc
  have le := Nat.mul_le_mul_right k (show 2*(4*c^2) ≤ k by omega)
  rw [Nat.mul_assoc 2,←Nat.pow_two k] at le
  have u := Nat.mul_le_mul (show k^2 ≤ 2*(k^2-4*c^2*k) by omega) space
  rw [Nat.mul_mul_mul_comm 2 _ 8] at u
  have v := Nat.mul_le_mul_right f (show k-c+2*(k+2*(c+1)) ≤ 4*k by omega)
  rw [Nat.mul_assoc 4] at v
  apply Nat.le_of_mul_le_mul_right _ (show 0<k by omega)
  rw [Nat.mul_assoc 64,Nat.mul_comm f k]
  omega

/-- A high minimum degree target must omit a positive fraction of N
ordered edges of this particular graph. No regularity of H is required. -/
theorem far (s : Simple (k^2) G) (ug : UniqueCommon (k^2) G)
    (deg : ∀ i, i<k^2 → (G i).length=k-c)
    (cl : Frame.Classes (k^2) (k-c) (2*(c-B)) G)
    (big : 418*c^2 ≤ k) (gap : 4*B+2*p+3≤c)
    (h : Simple (k^2) H) (uh : UniqueCommon (k^2) H)
    (low : ∀ i, i<k^2 → k-p ≤ (H i).length) :
    k^2 ≤ 64*edits (k^2) G H := by
  have cc := Nat.mul_le_mul_right c (show 1≤c by omega)
  rw [Nat.one_mul,←Nat.pow_two] at cc
  obtain ⟨t,wide,space⟩ := choose_t (a:=c-p-(2*B+1)) (by omega) big (by omega)
  have up (i) (hi : i<k^2) : k-c+(c-p) ≤ (H i).length := by
    have := low i hi
    omega
  exact uniform (by omega) big space (frame_distance s h ug uh deg cl (by omega) big wide up)

end E552.Robust
#print axioms E552.Robust.far
