import Spec11Switch
namespace E552.Cut11
open E552.Defect E552.PosSpec
set_option maxHeartbeats 1400000
variable {n d : Nat} {G : Rows} {f : Nat → Int} {r : Int}

private theorem signed_variance {N r H Va Vs W q F E : Int}
    (hn : 0 < N) (hr : 0 < r) (hl : r≤2*H) (hq : 0 ≤ q)
    (av : H*Va ≤ N*F)
    (sg : H*Vs ≤ N*(F+2*W))
    (wc : N*W ≤ 4*r*Va + 2*E*q)
    (fm : F≤6*r*q)
    (en : E≤2*r*N) :
    Vs ≤ 220*N*q := by
  have hH : 0 < H := by omega
  have bf : N*F ≤ 12*H*N*q := by
    have b := Int.mul_le_mul_of_nonneg_left fm (Int.le_of_lt hn)
    have c := Int.mul_le_mul_of_nonneg_right hl (Int.mul_nonneg (Int.le_of_lt hn) hq)
    grind only
  have va : Va ≤ 12*N*q := by
    apply Int.le_of_mul_le_mul_left _ hH
    rw [show H*(12*N*q) = 12*H*N*q by ac_rfl]
    omega
  have a := Int.mul_le_mul_of_nonneg_left va (Int.le_of_lt hr)
  have b := Int.mul_le_mul_of_nonneg_right en hq
  have c := Int.mul_le_mul_of_nonneg_right hl (Int.mul_nonneg (Int.le_of_lt hn) hq)
  apply Int.le_of_mul_le_mul_left _ hH
  grind only

private theorem even_sign (h : Signing n f) {L : List Nat} (bd : Valid n L) :
    (Z L f)%2 = (L.length : Int)%2 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have e := ih (fun z hz => bd z (List.mem_cons_of_mem _ hz))
    rw [zcons,List.length_cons,Int.natCast_succ]
    rcases h a (bd a List.mem_cons_self) with b|b <;> rw [b] <;> omega

theorem par_A (s : Simple n G) (deg : eqdeg n d G)
    (h : Signing n f) {x : Nat} (hx : x<n) : (A G f x)%2 = (d : Int)%2 := by
  have e := even_sign h (s.bound _ hx)
  rw [deg _ hx] at e
  exact e

private theorem row (hn : 0 < (n : Int)) (v : Nat → Int) {Q : Int}
    (upper : 2*dev n v ≤ (n : Int)*Q) :
    ∃ x, x<n ∧ Z (V n) (fun y => (v x-v y)*(v x-v y)) ≤ Q := by
  apply Classical.byContradiction
  intro no
  have b : Z (V n) (fun _ => Q+1) ≤
      Z (V n) (fun x => Z (V n) (fun y => (v x-v y)*(v x-v y))) := by
    refine zle fun x hx => ?_
    exact Int.add_one_le_of_lt (Int.lt_of_not_ge (fun h => no ⟨x,List.mem_range.mp hx,h⟩))
  rw [zconst,List.length_range,Int.mul_add,Int.mul_one,dev_sum] at b
  omega

theorem rounding (s : Simple n G) (u : UniqueCommon n G) (deg : eqdeg n d G)
    (sz : size n d r) (h : Signing n f) (hd : 2≤d)
    (hh : 2*((d : Int)-1) ≤ (n : Int)-d*d) (big : 4≤(n : Int)-d*d)
    (low : 500*(mono n G f : Int) < n) :
    ∃ m : Int, m%2=(d : Int)%2 ∧ m*m ≤ 6*r ∧
      norm n (err G f m) ≤ 440*(mono n G f : Int) := by
  have hr : 0 < r := by unfold size at sz; omega
  have hn : 0 < (n : Int) := by omega
  have hq : 0 ≤ (mono n G f : Int) := by omega
  have small := small_imbalance (d:=(d : Int)) (N:=(n : Int))
    (by omega) big (imbalance s u deg h) (by omega)
  have en : norm n (A G f) ≤ 2*r*n := by
    rw [sign_energy s u deg h]
    have b := Int.mul_le_mul_of_nonneg_right
      (show (n : Int)-d*d+2*(d-1)≤2*r by unfold size at sz; omega) (Int.le_of_lt hn)
    omega
  have a := variance s u deg sz (A G f)
  rw [← norm_mag n (A G f)] at a
  have b := signed_variance hn hr (show r≤2*((n : Int)-d*d) by unfold size at sz; omega)
    hq a (switching s u deg sz h (A G f)) (weighted_count s u deg sz f (A G f))
    (form_ub s u deg sz h hd big hh (by omega)) en
  obtain ⟨x,hx,le⟩ := row hn (fun y => f y * A G f y) (Q:=440*(mono n G f : Int))
    (by rw [Int.mul_left_comm (n : Int) 440]; rw [Int.mul_assoc (220 : Int)] at b; omega)
  let m := f x * A G f x
  have em : m%2=(d : Int)%2 := by
    have e := par_A s deg h hx
    unfold m
    rcases h _ hx with z|z <;> rw [z] <;> omega
  have rr : norm n (err G f m) ≤ 440*(mono n G f : Int) := by
    refine Int.le_trans (Int.le_of_eq ?_) le
    refine zeq fun y hy => ?_
    change err G f m y * err G f m y = (m - f y*A G f y)*(m - f y*A G f y)
    unfold err
    rcases h _ (List.mem_range.mp hy) with z|z <;> rw [z] <;> grind only
  refine ⟨m,em,?_,rr⟩
  have e : Z (V n) (fun _ => m*m) ≤
      Z (V n) (fun y => 2*(err G f m y * err G f m y) + 2*(A G f y*A G f y)) := by
    refine zle fun y hy => ?_
    have a := square_nonnegative (A G f y + err G f m y)
    unfold err at a ⊢
    rcases h _ (List.mem_range.mp hy) with z|z <;> rw [z] at a ⊢ <;> grind only
  rw [zconst,List.length_range,zadd,zmul,zmul] at e
  change (n : Int)*(m*m) ≤ 2*norm n (err G f m) + 2*norm n (A G f) at e
  apply Int.le_of_mul_le_mul_left _ hn
  have hi := Int.mul_le_mul_of_nonneg_right (show 1≤r by omega) (Int.le_of_lt hn)
  grind only

end E552.Cut11
