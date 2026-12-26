import Spec11Invert
namespace E552.Cut11
open E552.Defect E552.PosSpec
set_option maxHeartbeats 1400000
variable {n d : Nat} {G : Rows} {f : Nat → Int} {r : Int}


theorem err_identity (h : Signing n f) (G : Rows) (m : Int) :
    norm n (A G f) = norm n (err G f m) +
      2*m*Z (V n) (fun x => f x*err G f m x) + m*m*n := by
  unfold norm
  have num : m*m*n = Z (V n) (fun _ => m*m) := by
    rw [zconst,List.length_range,Int.mul_comm]
  rw [num,← zmul,← zadd,← zadd]
  refine zeq fun x hx => ?_
  unfold err
  rcases h _ (List.mem_range.mp hx) with e|e <;> rw [e] <;> grind only

theorem least_gap (s : Simple n G) (u : UniqueCommon n G) (deg : eqdeg n d G)
    (h : Signing n f) {m : Int} (im : Z (V n) f*Z (V n) f ≤ (mono n G f : Int))
    (rr : norm n (err G f m) ≤ 440*(mono n G f : Int))
    (gap : (n : Int)-d*d+2*(d-1) ≠ m*m) :
    (n : Int) ≤ 2*ab m*Z (V n) (mag (err G f m)) + 443*(mono n G f : Int) := by
  let z := err G f m
  let B := Z (V n) fun x => f x*z x
  let K := (n : Int) - d*d + 2*(d-1)
  have e : K*n + Z (V n) f*Z (V n) f - 2*(mono n G f : Int) =
      norm n z + 2*m*B + m*m*n := (sign_energy s u deg h).symm.trans (err_identity h G m)
  have mf : ab B ≤ Z (V n) (mag z) := by
    refine Int.le_trans (mag_z _ _) (Int.le_of_eq (zeq ?_))
    intro x hx
    change ab (f x*z x) = ab (z x)
    unfold ab
    rcases h _ (List.mem_range.mp hx) with t|t <;> rw [t] <;> omega
  have mt := Int.mul_le_mul_of_nonneg_left mf (show 0≤ab m by unfold ab; omega)
  rw [show ab m * ab B = ab (m*B) by
    unfold ab; rw [Int.natAbs_mul,Int.natCast_mul]] at mt
  rw [Int.mul_assoc 2 m] at e
  rw [Int.mul_assoc 2 (ab m)]
  have nn := norm_nn n z
  have non := square_nonnegative (Z (V n) f)
  change norm n z ≤ _ at rr
  change (n : Int) ≤ 2*(ab m*Z (V n) (mag z)) + _
  have large : K+1 ≤ m*m ∨ m*m+1 ≤ K := by unfold K; omega
  unfold ab at *
  rcases large with left|right
  · have x := Int.mul_le_mul_of_nonneg_right left (show 0≤(n : Int) by omega)
    rw [Int.add_mul,Int.one_mul] at x
    omega
  · have x := Int.mul_le_mul_of_nonneg_right right (show 0≤(n : Int) by omega)
    rw [Int.add_mul,Int.one_mul] at x
    omega

theorem combine_gap {N r q L Y a : Int}
    (hn : 0<N) (hr : 0<r) (hs : N≤r*r) (hq : 0≤q)
    (ha : 0≤a) (ms : a*a≤6*r)
    (lo : N ≤ 2*a*L+443*q)
    (hi : r*r*L ≤ 64*(q*q)+16*r*a*q+8*Y)
    (yb : N*Y ≤ 400000*(r*r)*(q*q)) :
    N*N ≤ 6400128*a*(q*q)+635*N*q := by
  have c := Int.mul_le_mul_of_nonneg_left lo (Int.mul_nonneg (square_nonnegative r) (Int.le_of_lt hn))
  have d := Int.mul_le_mul_of_nonneg_left hi (Int.mul_nonneg ha (Int.le_of_lt hn))
  have e := Int.mul_le_mul_of_nonneg_left yb ha
  have g := Int.mul_le_mul_of_nonneg_right ms
    (Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hr) (Int.le_of_lt hn)) hq)
  have t := Int.mul_le_mul_of_nonneg_right hs (Int.mul_nonneg ha (square_nonnegative q))
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos hr hr)
  grind only

theorem fourth {N r q a : Int} (hr : 0<r) (hq : 0≤q)
    (low : 1300*q<N) (ms : a*a≤6*r)
    (big : N*N ≤ 6400128*a*(q*q)+635*N*q) :
    (N*N)*(N*N) ≤ 2000000000000000*r*((q*q)*(q*q)) := by
  have x := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt low) (show 0≤N by omega)
  rw [Int.mul_left_comm] at x
  have nn := Int.mul_nonneg (by omega : 0≤N) hq
  have h : N*N ≤ 12800256*a*(q*q) := by
    rw [Int.mul_assoc 12800256]
    rw [Int.mul_assoc 6400128,Int.mul_assoc 635] at big
    omega
  have e := sq_le (square_nonnegative N) h
  have b := Int.mul_le_mul_of_nonneg_right ms (square_nonnegative (q*q))
  have t := Int.mul_nonneg (Int.le_of_lt hr) (square_nonnegative (q*q))
  grind only

end E552.Cut11
