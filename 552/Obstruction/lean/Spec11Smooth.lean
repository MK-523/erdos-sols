import Spec11Variance
namespace E552.Cut11
open E552.Defect E552.PosSpec
set_option maxHeartbeats 1400000
variable {n d : Nat} {G : Rows} {f : Nat → Int} {r : Int}

theorem quad_lower (s : Simple n G) (u : UniqueCommon n G) (deg : eqdeg n d G)
    (sz : size n d r) (v : Nat → Int) :
    -(r*norm n v) ≤ Z (V n) (fun x => v x * defect n G v x) := by
  have h : 0 ≤ Z (V n) (fun x => Z (D n G x) (fun y =>
      v x*v x+v y*v y+2*(v x*v y))) := by
    refine zn _ fun x _ => zn _ fun y _ => ?_
    have e := square_nonnegative (v x+v y)
    grind only
  have e : Z (V n) (fun x => Z (D n G x) (fun _ => v x*v x)) = r*norm n v := by
    unfold norm
    rw [← zmul]
    refine zeq fun x hx => ?_
    rw [zconst,regular_D s u deg (List.mem_range.mp hx),← sz]
  simp only [zadd,zmul] at h
  simp only [zmul] at e
  rw [e] at h
  change 0 ≤ r*norm n v + Z (V n) (defect n G (fun i => v i*v i)) + _ at h
  rw [dmass s u deg sz] at h
  change 0 ≤ r*norm n v + r*norm n v + 2*Z (V n) (fun x => v x*defect n G v x) at h
  omega

theorem amp (s : Simple n G) (u : UniqueCommon n G) (deg : eqdeg n d G)
    (sz : size n d r) (hd : (d : Int)-1≤r) (v : Nat → Int) :
    norm n (A G v) ≤ 2*r*norm n v + Z (V n) v*Z (V n) v := by
  have l := quad_lower s u deg sz v
  have a := energy s u deg v
  have c := Int.mul_le_mul_of_nonneg_right hd (norm_nn n v)
  rw [Int.mul_assoc 2]
  unfold defect at l
  omega

theorem dmax (n : Nat) (G : Rows) (z : Nat → Int) (x : Nat) :
    mag (defect n G z) x ≤ Z (V n) (mag z) := by
  refine Int.le_trans (mag_z (D n G x) z) ?_
  have nd : (D n G x).Nodup := List.filter_sublist.nodup List.nodup_range
  have vd : D n G x ⊆ V n := fun y hy => List.mem_range.mpr (mem_D.mp hy).1
  rw [zsub nd List.nodup_range vd]
  refine zle fun i _ => ?_
  split
  · exact Int.le_refl _
  · exact mag_nn z i

theorem dmax2 (s : Simple n G) (u : UniqueCommon n G) (deg : eqdeg n d G)
    (sz : size n d r) (z : Nat → Int) :
    norm n (defect n G z) ≤ r*(Z (V n) (mag z)*Z (V n) (mag z)) := by
  have a : norm n (mag (defect n G z)) ≤
      Z (V n) (fun x => mag (defect n G z) x*Z (V n) (mag z)) :=
    zle fun x _ => Int.mul_le_mul_of_nonneg_left (dmax n G z x) (mag_nn _ _)
  rw [norm_mag,zmulR] at a
  rw [← Int.mul_assoc]
  exact Int.le_trans a (Int.mul_le_mul_of_nonneg_right (dmag s u deg sz z)
    (zn _ fun _ _ => mag_nn _ _))

theorem chmag (h : Signing n f) (G : Rows) :
    Z (V n) (mag (charge n G f)) = (mono n G f : Int) := by
  rw [← cnt_sum]
  refine zeq fun x hx => ?_
  have e := cnt_nn n G f x (List.mem_range.mp hx)
  unfold mag charge
  rcases h _ (List.mem_range.mp hx) with t|t <;> rw [t] <;> omega

theorem dcomm (s : Simple n G) (u : UniqueCommon n G) (deg : eqdeg n d G)
    (sz : size n d r) (h : Signing n f) (m : Int) {x : Nat} (hx : x<n) :
    plus n G r (defect n G (err G f m)) x =
      2*A G (defect n G (charge n G f)) x +
        ((-2)*m)*defect n G (charge n G f) x := by
  rw [commute s u deg _ hx]
  unfold plus defect A
  rw [← zmul,← zadd,← zmul,← zmul,← zadd]
  exact zeq fun _ hy => qcomm s u deg sz h m (mem_D.mp hy).1

theorem smooth (s : Simple n G) (u : UniqueCommon n G) (deg : eqdeg n d G)
    (sz : size n d r) (h : Signing n f) (hd : (d : Int)-1≤r)
    (hr : 0 < r) {m : Int} (ms : m*m≤6*r) :
    norm n (plus n G r (defect n G (err G f m))) ≤
      72*(r*r)*((mono n G f : Int)*mono n G f) := by
  let W := defect n G (charge n G f)
  have b := dmax2 s u deg sz (charge n G f)
  rw [chmag h] at b
  have w : Z (V n) W * Z (V n) W ≤ (r*r)*((mono n G f : Int)*mono n G f) := by
    have a := dmag s u deg sz (charge n G f)
    rw [chmag h] at a
    have e := sq_le (show 0 ≤ ab (Z (V n) W) by unfold ab; omega)
      (Int.le_trans (mag_z _ W) a)
    rw [ab_sq,show r*(mono n G f : Int)*(r*(mono n G f : Int)) =
      r*r*((mono n G f : Int)*mono n G f) by ac_rfl] at e
    exact e
  have step : norm n (plus n G r (defect n G (err G f m))) ≤
      8*norm n (A G W) + (8*(m*m))*norm n W := by
    unfold norm
    rw [← zmul,← zmul,← zadd]
    refine zle fun x hx => ?_
    rw [dcomm s u deg sz h m (List.mem_range.mp hx)]
    have pos := square_nonnegative (A G W x + m*W x)
    unfold W at *
    grind only
  change norm n W ≤ _ at b
  have c := Int.mul_le_mul_of_nonneg_left b (Int.le_of_lt hr)
  have d' := Int.mul_le_mul_of_nonneg_right ms (norm_nn n W)
  have g := amp s u deg sz hd W
  grind only

end E552.Cut11
