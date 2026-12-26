import Net11Count
import Net11Equiv

namespace E552.Frame
open E552.Defect E552.PosSpec E552.Unrestricted

variable {N d x k c B r : Nat} {G W : Rows} {L : List Nat}

private theorem total_upper (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (reg : ∀ x, x<k^2 → (G x).length=k-c) (ck : c≤k) :
    Total (k^2) G ≤ (2*c+1)*k^3 := by
  have h : (2*c+1)*k^3 = S (V (k^2)) (fun _ => (2*c+1)*k) := by
    rw [S_const,List.length_range, Nat.pow_succ k 2,Nat.mul_left_comm]
  rw [h]
  apply S_le
  intro v hv
  have eq := regular_D s u reg (List.mem_range.mp hv)
  rw [← Int.natCast_mul] at eq
  have low := Thin.small_loss ck rfl
  omega

private theorem cubic (ck : c≤k) (dk : d=k-c) :
    k^3 ≤ d*((d+1)*d)+3*c*k^2 := by
  have d1 : d ≤ k := by omega
  have sum : k=d+c := by omega
  have sq : k*k ≤ d*d+2*c*k := by
    calc
      k*k = (d+c)*k := by rw [← sum]
      _ = k*d+c*k := by rw [Nat.add_mul,Nat.mul_comm d k]
      _ ≤ (d+c)*d+c*k := by rw [← sum]; exact Nat.le_refl _
      _ = d*d+c*d+c*k := by rw [Nat.add_mul]
      _ ≤ _ := by
        have b := Nat.mul_le_mul_left c d1
        rw [Nat.mul_assoc 2 c k]
        omega
  have a := Nat.mul_le_mul_right k sq
  rw [Nat.add_mul,Nat.mul_assoc (2*c) k k,Nat.mul_assoc 2 c (k*k)] at a
  have extra := Nat.mul_le_mul_right c (Nat.mul_le_mul d1 d1)
  rw [Nat.mul_comm (k*k) c] at extra
  have split : d*d*k = d*d*d+d*d*c := by rw [← Nat.mul_add,← sum]
  have up : d*d*d ≤ d*((d+1)*d) := by
    rw [Nat.mul_assoc d d d]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  rw [Nat.pow_succ k 2,Nat.pow_two,Nat.mul_assoc 3 c (k*k)]
  omega

private theorem slack (bc : B≤c) (ck : c≤k) (dk : d=k-c)
    (part : r=2*(c-B)) :
    (2*c+1)*k^3 ≤ r*d*((d+1)*d)+(2*B+1)*k^3+6*c^2*k^2 := by
  have dc := cubic ck dk
  have b := Nat.mul_le_mul_left r dc
  rw [Nat.mul_add r,← Nat.mul_assoc r d] at b
  have v := Nat.mul_le_mul_right (3*c*k^2) (show r ≤ 2*c by omega)
  have v' : 2*c*(3*c*k^2) = 6*c^2*k^2 := by
    rw [← Nat.mul_assoc (2*c) (3*c),Nat.mul_mul_mul_comm 2 c 3 c,Nat.pow_two c]
  rw [v'] at v
  rw [show 2*c+1 = r + (2*B+1) by omega,Nat.add_mul]
  omega

theorem packing (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (reg : ∀ x, x<k^2 → (G x).length=k-c) (cl : Classes (k^2) (k-c) (2*(c-B)) G)
    (bc : B≤c) (ck : c≤k) :
    ∃ (L : List Nat) (W : Rows), L.length=2*(c-B)*(k-c) ∧ ValidLines (k^2) (k-c) G L W ∧
      2*(c-B)*(k-c)*((k-c+1)*(k-c)) ≤ covered (k^2) G L W ∧
      uncovered (k^2) G L W ≤ (2*B+1)*k^3+6*c^2*k^2 := by
  obtain ⟨A,Y,sz,v,low⟩ := class_count cl
  refine ⟨A,Y,sz,v,low,?_⟩
  have hi := Nat.le_trans (total_upper s u reg ck) (slack bc ck rfl rfl)
  have eq := partition (k^2) G A Y
  omega

/-- A packing leaving a uniformly bounded average number of missing
ordered pairs per vertex after dividing by k. The bound uses B alone. -/
theorem bounded_residual (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (reg : ∀ x, x<k^2 → (G x).length=k-c) (cl : Classes (k^2) (k-c) (2*(c-B)) G)
    (bc : B<c) (big : 418*c^2≤k) :
    ∃ (L : List Nat) (W : Rows), L.length=2*(c-B)*(k-c) ∧ ValidLines (k^2) (k-c) G L W ∧
      69*uncovered (k^2) G L W ≤ (69*(2*B+1)+1)*k^3 := by
  have sq := Nat.mul_le_mul_left c (show 1≤c by omega)
  rw [Nat.mul_one,← Nat.pow_two] at sq
  obtain ⟨A,Y,sz,v,_,h⟩ := packing s u reg cl (Nat.le_of_lt bc) (by omega)
  refine ⟨A,Y,sz,v,?_⟩
  have cap : 69*(6*c^2*k^2) ≤ k^3 := by
    rw [← Nat.mul_assoc 69,← Nat.mul_assoc 69,Nat.pow_succ k 2,Nat.mul_comm (k^2) k]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul,Nat.mul_assoc 69 (2*B+1)]
  exact Nat.le_trans (Nat.mul_le_mul_left _ h) (by
    rw [Nat.mul_add]
    exact Nat.add_le_add_left cap _)

#print axioms exact_count
#print axioms class_count
#print axioms packing
#print axioms bounded_residual
end E552.Frame
