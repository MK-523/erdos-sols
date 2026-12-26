import Spec11Smooth
namespace E552.Cut11
open E552.Defect E552.PosSpec
set_option maxHeartbeats 1400000
variable {n d : Nat} {G : Rows} {f : Nat → Int} {r : Int}

theorem l1_le_l2 (n : Nat) (z : Nat → Int) : Z (V n) (mag z) ≤ norm n z := by
  refine zle fun x _ => ?_
  unfold mag
  rw [← Int.natAbs_mul_self,Int.natCast_mul]
  by_cases h : (z x).natAbs=0
  · rw [h]; decide
  have b := Int.mul_le_mul_of_nonneg_left (show 1≤(ab (z x)) by unfold ab; omega)
    (show 0 ≤ ab (z x) by unfold ab; omega)
  rw [Int.mul_one] at b
  exact b

theorem good_square (n : Nat) (G : Rows) (r H : Int) (y : Nat → Int) :
    2*H*form n G r y ≤ H*H*norm n y + norm n (plus n G r y) := by
  unfold form norm
  rw [← zmul,← zmul,← zadd]
  refine zle fun x _ => ?_
  have q := square_nonnegative (H*y x-plus n G r y x)
  grind only

private theorem inversion {H r N q Y M F E : Int}
    (hn : 0<N) (_hr : 0<r) (hh : 0<H) (hs : N≤H*H)
    (lo : H*(N*Y-M*M) ≤ N*F)
    (hi : 2*H*F ≤ H*H*Y + E)
    (m0 : 0≤M) (mq : M≤r*(440*q)) (eq : E ≤ 72*(r*r)*(q*q)) :
    N*Y ≤ 400000*(r*r)*(q*q) := by
  have mm := sq_le m0 mq
  have a := Int.mul_le_mul_of_nonneg_left lo (Int.le_of_lt hh)
  have b := Int.mul_le_mul_of_nonneg_left hi (Int.le_of_lt hn)
  have c := Int.mul_le_mul_of_nonneg_left mm (square_nonnegative H)
  have e := Int.mul_le_mul_of_nonneg_left eq (Int.le_of_lt hn)
  have rr := Int.mul_nonneg (square_nonnegative r) (square_nonnegative q)
  have g := Int.mul_le_mul_of_nonneg_right hs rr
  have t := Int.mul_nonneg (Int.le_of_lt hn) rr
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos hh hh)
  grind only

theorem dz_bound (s : Simple n G) (u : UniqueCommon n G) (deg : eqdeg n d G)
    (sz : size n d r) (h : Signing n f) (hd : (d : Int)-1≤r)
    (hr : 0 < r) (hn : 0<(n : Int)) (hh : 0 < (n : Int)-d*d)
    (hs : (n : Int) ≤ ((n : Int)-d*d)*((n : Int)-d*d))
    {m : Int} (ms : m*m≤6*r) (rr : norm n (err G f m) ≤ 440*(mono n G f : Int)) :
    (n : Int)*norm n (defect n G (err G f m)) ≤
      400000*(r*r)*((mono n G f : Int)*mono n G f) := by
  let z := err G f m
  have e := Int.le_trans (dmag s u deg sz z) (Int.mul_le_mul_of_nonneg_left
    (Int.le_trans (l1_le_l2 n z) rr) (Int.le_of_lt hr))
  exact inversion hn hr hh hs (variance s u deg sz (defect n G z))
    (good_square _ _ _ _ _) (zn _ fun _ _ => mag_nn _ _) e (smooth s u deg sz h hd hr ms)

end E552.Cut11
