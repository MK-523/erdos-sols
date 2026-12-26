import PosSpecThin
import PosSpecSign

namespace E552.PosSpec
open E552.Defect
variable {n d M : Nat} {G : Rows} {f : Nat → Int}

def center (n : Nat) (f : Nat → Int) (x : Nat) := (n : Int)*f x + (-Z (V n) f)

theorem centered (n : Nat) (f : Nat → Int) : Z (V n) (center n f) = 0 := by
  unfold center
  rw [zadd,zmul,zconst,List.length_range,Int.mul_neg,Int.add_right_neg]

theorem center_norm (n : Nat) (f : Nat → Int) :
    norm n (center n f) = (n : Int)*((n : Int)*norm n f - Z (V n) f*Z (V n) f) := by
  let z := Z (V n) f
  calc
    _ = Z (V n) (fun x => (n : Int)*(n : Int)*(f x*f x) + (-2*(n : Int)*z)*f x + z*z) := by
      refine zeq fun x _ => ?_
      unfold center z
      grind only
    _ = _ := by
      rw [zadd,zadd,zmul,zmul,zconst,List.length_range]
      unfold z norm
      grind only

theorem center_form (s : Simple n G) {r : Int} (deg : ∀ x, x<n → ((G x).length : Int)=r)
    (f g : Nat → Int) :
    Z (V n) (fun x => center n f x * A G (center n g) x) =
    (n : Int)*((n : Int)*Z (V n) (fun x => f x * A G g x) - r*Z (V n) f*Z (V n) g) := by
  let a := Z (V n) f
  let b := Z (V n) g
  have e : Z (V n) (A G g) = r*b := by
    have h := adjoint s g (fun _ => 1)
    simp only [Int.mul_one] at h
    rw [h,Int.mul_comm r]
    unfold b
    rw [← zmulR]
    refine zeq fun x hx => ?_
    rw [A,zconst,Int.mul_one,deg x (List.mem_range.mp hx)]
  calc
    _ = Z (V n) (fun x => (n : Int)*(n : Int)*(f x*A G g x) + (-r*n*b)*f x +
          (-a*n)*A G g x + r*a*b) := by
      refine zeq fun x hx => ?_
      unfold A center a b
      rw [zadd,zmul,zconst,deg x (List.mem_range.mp hx)]
      grind only
    _ = _ := by
      rw [zadd,zadd,zadd,zmul,zmul,zmul,e,zconst,List.length_range]
      unfold a b
      grind only

private theorem cut_math {n r M q z : Int} (hn : 0<n) (hr : 0≤r) (hm : 0≤M)
    (h : ((n*(n*(2*q-r*n)-r*z*z)).natAbs : Int) ≤ M*(n*(n*n-z*z))) :
    (r-M)*n ≤ 2*q ∧
    (r-M)*n*n+(r+M)*z*z ≤ 2*q*n ∧ 2*q*n ≤ (r+M)*n*n+(r-M)*z*z := by
  rw [Int.mul_left_comm M] at h
  have lo : -(M*(n*n-z*z)) ≤ n*(2*q-r*n)-r*z*z := by
    apply Int.le_of_mul_le_mul_left _ hn
    rw [Int.mul_neg]
    omega
  have hi : n*(2*q-r*n)-r*z*z ≤ M*(n*n-z*z) := by
    apply Int.le_of_mul_le_mul_left _ hn
    omega
  have lower : (r-M)*n*n+(r+M)*z*z ≤ 2*q*n := by grind only
  refine ⟨?_,lower,?_⟩
  · have e := Int.mul_nonneg (Int.add_nonneg hr hm) (square_nonnegative z)
    rw [← Int.mul_assoc] at e
    apply Int.le_of_mul_le_mul_right _ hn
    omega
  · grind only

/-- Sharp bounds on ordered monochromatic defect edges in every signing,
    including the contribution from the imbalance z of the two color classes. -/
theorem flat_cut (s : Simple n G) (u : UniqueCommon n G)
    (deg : ∀ x, x<n → (G x).length = d) (flat : Flat n M G) (hn : 0<n)
    (sign : Signing n f) :
    let δ : Int := (n : Int)-d*d+(d-1)
    let z := Z (V n) f
    (δ-M)*n ≤ 2*(mono n G f : Int) ∧
    (δ-M)*n*n+(δ+M)*z*z ≤ 2*(mono n G f : Int)*n ∧
    2*(mono n G f : Int)*n ≤ (δ+M)*n*n+(δ-M)*z*z := by
  let δ := (n : Int)-d*d+(d-1)
  have reg (x) (hx : x<n) : ((D n G x).length : Int) = δ := regular_D s u deg hx
  have pos : 0≤δ := by rw [← reg 0 hn]; omega
  have id : Z (V n) (fun x => f x * A (D n G) f x) = 2*(mono n G f : Int)-δ*n := by
    have e := energy s u deg f
    rw [sign_energy s u deg sign,unit_norm sign] at e
    unfold δ
    grind only
  have h := flat (center n f) (centered n f)
  rw [center_form (simple_D n G) reg,center_norm,unit_norm sign,id] at h
  exact cut_math (by omega) pos (by omega) h

#print axioms flat_cut
end E552.PosSpec
