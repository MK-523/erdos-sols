import Spec11Base
namespace E552.Cut11
open E552.Defect E552.PosSpec
set_option maxHeartbeats 1400000
variable {n d : Nat} {G : Rows} {f : Nat → Int} {r : Int}

theorem norm_mag (n : Nat) (v : Nat → Int) : norm n (mag v)=norm n v := magnorm _
theorem form_eq (n : Nat) (G : Rows) (r : Int) (v : Nat → Int) :
    form n G r v =
    Z (V n) (fun x => v x * defect n G v x) + r*norm n v := by
  unfold form norm plus
  rw [← zmul,← zadd]
  exact zeq fun x _ => by rw [Int.mul_add,Int.mul_left_comm (v x) r]

theorem compare (s : Simple n G) (u : UniqueCommon n G) (deg : eqdeg n d G)
    (sz : size n d r) (v : Nat → Int) :
    ((n : Int)-d*d)*((n : Int)*norm n v - Z (V n) v*Z (V n) v) ≤
      (n : Int)*(r*norm n v - Z (V n) (fun x => v x * defect n G v x)) := by
  have c := cauchy n (A G v)
  rw [mass s deg] at c
  have e := energy s u deg v
  unfold size at sz
  change norm n (A G v)+Z (V n) (fun x => v x*defect n G v x) = _ at e
  rw [show Z (V n) (fun x => v x*defect n G v x) =
     ((d : Int)-1)*norm n v+ Z (V n) v*Z (V n) v-norm n (A G v) by omega, sz]
  grind only

theorem variance (s : Simple n G) (u : UniqueCommon n G) (deg : eqdeg n d G)
    (sz : size n d r) (v : Nat → Int) :
    ((n : Int)-d*d)*((n : Int)*norm n v - Z (V n) (mag v)*Z (V n) (mag v)) ≤
      (n : Int)*form n G r v := by
  have b := compare s u deg sz (mag v)
  rw [norm_mag] at b
  refine Int.le_trans b (Int.mul_le_mul_of_nonneg_left ?_ (by omega))
  rw [form_eq]
  have pos : 0 ≤ Z (V n) (fun x => v x*defect n G v x)
      + Z (V n) (fun x => mag v x*defect n G (mag v) x) := by
    rw [← zadd]
    refine zn _ fun x _ => ?_
    unfold defect A
    rw [← zmul,← zmul,← zadd]
    refine zn _ fun y _ => ?_
    have e : -(v x*v y) ≤ ab (-(v x*v y)) := Int.le_natAbs
    unfold ab at e
    rw [Int.natAbs_neg,Int.natAbs_mul,Int.natCast_mul] at e
    unfold mag
    omega
  omega

theorem form_ub (s : Simple n G) (u : UniqueCommon n G) (deg : eqdeg n d G)
    (sz : size n d r) (h : Signing n f) (hd : 2≤d) (big : 4≤(n : Int)-d*d)
    (hh : 2*((d : Int)-1) ≤ (n : Int)-d*d)
    (low : (mono n G f : Int) < n) :
    form n G r (A G f) ≤ 6*r*(mono n G f : Int) := by
  have hr : 0 ≤ r := by unfold size at sz; omega
  let S := Z (V n) f
  have e : form n G r (A G f) = 2 * Z (V n) (fun x => A G (A G f) x*charge n G f x) := by
    rw [adjoint s (A G f) (charge n G f),← zmul]
    refine zeq fun x hx => ?_
    rw [through s u deg sz h (List.mem_range.mp hx),Int.mul_left_comm]
  let K := r+(d-1)
  have a : Z (V n) (fun x => A G (A G f) x * charge n G f x) ≤
      K*(mono n G f : Int) + S*(r*S) := by
    have t : Z (V n) (charge n G f) = r*S := by
      have zs : Z (V n) (plus n G r f) = 2*Z (V n) (charge n G f) := by
        rw [← zmul]
        exact zeq fun _ h' => sign_plus s u deg sz h (List.mem_range.mp h')
      unfold plus at zs
      rw [zadd,zmul,dmass s u deg sz] at zs
      unfold S
      omega
    rw [← t,← cnt_sum,← zmul,← zmul,← zadd]
    refine zle fun x hx => ?_
    have xb := List.mem_range.mp hx
    have i := gram s u deg f xb
    have j := sign_plus s u deg sz h xb
    change A G (A G f) x + defect n G f x = ((d : Int)-1)*f x + S at i
    unfold plus charge at j
    unfold charge K
    have eq : A G (A G f) x = ((d : Int)-1)*f x+S-(2*(count n G f x*f x) - r*f x) := by omega
    rw [eq]
    have q := square_nonnegative (count n G f x)
    rcases h _ xb with v|v <;> rw [v] <;> grind only
  have l := small_imbalance (d:=(d : Int)) (N:=(n : Int)) (by omega)
    big
    (imbalance s u deg h) low
  have t := Int.mul_le_mul_of_nonneg_left l hr
  have b := Int.mul_le_mul_of_nonneg_right (show K≤2*r by unfold K; unfold size at sz; omega)
    (show 0≤ (mono n G f : Int) by omega)
  rw [Int.mul_left_comm S r] at a
  unfold S at a
  rw [e,Int.mul_assoc 6]
  rw [Int.mul_assoc 2 r] at b
  omega

end E552.Cut11
