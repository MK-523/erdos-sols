import Spec11Round
import Spec11Invert
namespace E552.Cut11
open E552.Defect E552.PosSpec
set_option maxHeartbeats 1400000
variable {n d : Nat} {G : Rows} {f : Nat → Int} {r : Int}


private theorem charge_point {r u v w p b a : Int} (hr : 0<r)
    (hu : 0≤u) (hv : 2*v≤r*u) (vc : v≤u*u)
    (hw : w=0 ∨ 2≤w) (ha : 0≤a) (hp : 0≤p)
    (lo : r*w ≤ 2*u + 2*a*p + b) :
    r*r*w ≤ 64*(u*u-v) + (16*r*a)*p + 8*(b*b) := by
  have z := square_nonnegative b
  have e := Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hr) ha) hp
  rcases hw with h|h
  · grind only
  have mw := Int.mul_le_mul_of_nonneg_left h (square_nonnegative r)
  have bound := Int.mul_le_mul_of_nonneg_left lo (Int.le_of_lt hr)
  have mix : 8*r*u ≤ 32*(u*u-v)+6*r*r := by
    by_cases big : 3*r≤4*u
    · have a := Int.mul_nonneg hu (show 0≤4*u-3*r by omega)
      have c := square_nonnegative r
      grind only
    · have b' := Int.mul_le_mul_of_nonneg_left (show 4*u≤3*r by omega) (Int.le_of_lt hr)
      grind only
  have last := square_nonnegative (2*b-r)
  grind only

private theorem row_cauchy (L : List Nat) (v : Nat → Int)
    (hn : ∀ y ∈ L, 0≤v y) :
    Z L (fun i => v i*v i) ≤ Z L v * Z L v := by
  induction L with
  | nil => simp [Z]
  | cons a L ih =>
    have ha := hn a List.mem_cons_self
    have p := fun y hy => hn y (List.mem_cons_of_mem a hy)
    have b := Int.mul_nonneg ha (zn L p)
    have e := ih p
    rw [zcons,zcons]
    grind only

theorem even_err (s : Simple n G) (deg : eqdeg n d G) (h : Signing n f)
    {m : Int} (mp : m%2=(d : Int)%2) {x : Nat} (hx : x<n) :
    mag (err G f m) x=0 ∨ 2 ≤ mag (err G f m) x := by
  have e := par_A s deg h hx
  unfold mag err
  rcases h _ hx with t|t <;> rw [t] <;> omega

theorem init_point (s : Simple n G) (u : UniqueCommon n G) (deg : eqdeg n d G)
    (sz : size n d r) (h : Signing n f)
    (m : Int) {x : Nat} (hx : x<n) :
    r*mag (err G f m) x ≤
      2*A G (count n G f) x + 2*ab m*count n G f x +
        mag (defect n G (err G f m)) x := by
  have a : ab (A G (charge n G f) x) ≤ A G (count n G f) x := by
    refine Int.le_trans (mag_z (G x) (charge n G f)) (Int.le_of_eq (zeq ?_))
    intro y hy
    have b := cnt_nn n G f y (s.bound _ hx _ hy)
    unfold mag charge
    rcases h _ (s.bound _ hx _ hy) with e|e <;> rw [e] <;> omega
  have b := qcomm s u deg sz h m hx
  have p := cnt_nn n G f x hx
  have e : ab (m*charge n G f x) = ab m*count n G f x := by
    unfold charge ab
    rw [Int.natAbs_mul,Int.natCast_mul]
    have eq : ((count n G f x * f x).natAbs : Int) = count n G f x := by
      rcases h _ hx with t|t <;> rw [t] <;> omega
    rw [eq]
  unfold plus at b
  rw [Int.mul_assoc (-2)] at b
  rw [Int.mul_assoc 2 (ab m),← e]
  unfold mag ab at *
  by_cases j : 0≤err G f m x
  · rw [Int.natAbs_of_nonneg j]
    omega
  · have eq : ((err G f m x).natAbs : Int) = -err G f m x := by omega
    rw [eq,Int.mul_neg]
    omega

theorem local_mass (s : Simple n G) (u : UniqueCommon n G) (deg : eqdeg n d G)
    (sz : size n d r) (h : Signing n f) (hr : 0<r)
    (loc : ∀ x, x<n → 2*count n G f x ≤ r) {m : Int}
    (mp : m%2=(d : Int)%2) :
    r*r*Z (V n) (mag (err G f m)) ≤ 64*((mono n G f : Int)*mono n G f) +
      (16*r*ab m)*(mono n G f : Int) + 8*norm n (defect n G (err G f m)) := by
  let p := count n G f
  let e := fun x => p x*p x
  let z := err G f m
  let y := defect n G z
  have pn : nonneg n p := cnt_nn _ _ _
  have cost : r*r*Z (V n) (mag z) +
      64*Z (V n) (A G e) ≤
      64*norm n (A G p) + (16*r*ab m)*Z (V n) p + 8*norm n (mag y) := by
    unfold norm
    rw [← zmul,← zmul,← zadd,← zmul,← zmul,← zmul,← zadd,← zadd]
    refine zle fun x hx => ?_
    have xb := List.mem_range.mp hx
    have hn : ∀ t ∈ G x, 0 ≤ p t := fun _ ht => pn _ (s.bound _ xb _ ht)
    have e₁ : 2*A G e x ≤ r*A G p x := by
      unfold A
      rw [← zmul,← zmul]
      refine zle fun i hi => ?_
      unfold e
      rw [← Int.mul_assoc]
      exact Int.mul_le_mul_of_nonneg_right (loc i (s.bound _ xb _ hi)) (hn _ hi)
    have aux := charge_point hr (zn (G x) hn) e₁ (row_cauchy (G x) p hn)
      (even_err s deg h mp xb) (show 0 ≤ ab m by unfold ab; omega)
      (pn x xb) (init_point s u deg sz h m xb)
    change r*r*mag z x ≤ 64*(A G p x*A G p x-A G e x) +
      16*r*ab m*p x+8*(mag y x*mag y x) at aux
    rw [Int.mul_sub] at aux
    omega
  have nn : 0 ≤ Z (V n) (fun x => p x*defect n G p x) :=
    zn _ fun x hx => Int.mul_nonneg (pn _ (List.mem_range.mp hx))
      (zn _ fun _ hi => pn _ (mem_D.mp hi).1)
  have pos := norm_nn n p
  have pair := energy s u deg p
  rw [mass s deg,norm_mag] at cost
  change _ + 64*((d : Int)*norm n p) ≤ _ at cost
  have eq : Z (V n) p = (mono n G f : Int) := cnt_sum _ _ _
  rw [eq] at cost pair
  rw [Int.sub_mul,Int.one_mul] at pair
  unfold defect at nn
  change r*r*Z (V n) (mag z) ≤ _ + 8*norm n y
  omega
end E552.Cut11
