import Spec11Variance
namespace E552.Cut11
open E552.Defect E552.PosSpec
set_option maxHeartbeats 1400000
variable {n d : Nat} {G : Rows} {f : Nat → Int} {r : Int}

def dev (n : Nat) (v : Nat → Int) :=
  (n : Int)*norm n v - Z (V n) v*Z (V n) v

theorem dev_sum (n : Nat) (v : Nat → Int) :
    Z (V n) (fun x => Z (V n) (fun y => (v x-v y)*(v x-v y))) = 2*dev n v := by
  have e : Z (V n) (fun x => Z (V n) (fun y => (v x-v y)*(v x-v y))) =
      Z (V n) (fun x => Z (V n) (fun y =>
        v x*v x+ v y*v y + (-2)*(v x*v y))) :=
    zeq fun x _ => zeq fun y _ => by grind only
  rw [e]
  have eq : ((V n).length : Int) = n := by simp [V]
  simp only [zadd,zconst,eq,zmul,zmulR]
  unfold dev norm
  grind only

theorem mono_pair (_s : Simple n G) (v : Nat → Int) (f : Nat → Int) :
    Z (V n) (fun x => Z (D n G x) (fun y => if f x=f y then v y*v y else 0)) =
    Z (V n) (fun x => count n G f x * (v x*v x)) := by
  have Dg := simple_D n G
  let F := fun x y => if y ∈ D n G x then (if f x=f y then v y*v y else 0) else 0
  calc
    _ = Z (V n) (fun x => Z (V n) (F x)) :=
      zeq fun _ hx => zrow Dg (List.mem_range.mp hx) _
    _ = Z (V n) (fun y => Z (V n) (fun x => F x y)) := zswap _ _ F
    _ = _ := by
      refine zeq fun y hy => ?_
      unfold count
      rw [← zmulR,zrow Dg (List.mem_range.mp hy)]
      refine zeq fun x hx => ?_
      have eq : y ∈ D n G x ↔ x ∈ D n G y :=
        ⟨Dg.symm x (List.mem_range.mp hx) y, Dg.symm y (List.mem_range.mp hy) x⟩
      by_cases e : f x=f y
      · simp [F,eq,e]
      · simp [F,eq,e,Ne.symm e]

theorem switching (s : Simple n G) (u : UniqueCommon n G) (deg : eqdeg n d G)
    (sz : size n d r) (h : Signing n f) (v : Nat → Int) :
    ((n : Int) -d*d)*dev n (fun x => f x*v x) ≤
      (n : Int)*(form n G r v + 2 * Z (V n) (fun x => count n G f x*(v x*v x))) := by
  let j := fun x => f x*v x
  have eq : norm n j=norm n v := by
    refine zeq fun x hx => ?_
    unfold j
    rcases h _ (List.mem_range.mp hx) with p|p <;> rw [p] <;> grind only
  have w : -(Z (V n) (fun x => j x * defect n G j x)
      + Z (V n) (fun x => v x*defect n G v x)) ≤
      2 * Z (V n) (fun x => count n G f x*(v x*v x)) := by
    rw [Int.two_mul,← mono_pair s v f]
    conv => rhs; lhs; rw [mono_pair s v f]
    rw [← zadd,← zadd,← Int.neg_one_mul,← zmul]
    refine zle fun x hx => ?_
    unfold count defect A
    rw [← zmul,← zmul,← zadd,← zmulR,← zadd,← zmul]
    refine zle fun y hy => ?_
    unfold j
    have q := square_nonnegative (v x+v y)
    rcases h _ (List.mem_range.mp hx) with a|a <;>
      rcases h _ (mem_D.mp hy).1 with b|b <;>
        rw [a,b] <;> simp <;> grind only
  refine Int.le_trans (compare s u deg sz j) (Int.mul_le_mul_of_nonneg_left ?_ (by omega))
  rw [eq,form_eq]
  omega

theorem weighted_count (s : Simple n G) (u : UniqueCommon n G) (deg : eqdeg n d G)
    (sz : size n d r) (f v : Nat → Int) :
    (n : Int) * Z (V n) (fun x => count n G f x*(v x*v x)) ≤
      4*r*dev n (mag v) + 2*norm n v*(mono n G f : Int) := by
  let w := mag v
  have e : Z (V n) (fun x => Z (V n) (fun _ => count n G f x*(v x*v x))) ≤
      Z (V n) (fun x => Z (V n) (fun y => 2*r*((w x-w y)*(w x-w y)) +
        2*count n G f x*(v y*v y))) := by
    refine zle fun x hx => zle fun y _ => ?_
    have h₁ := Int.mul_nonneg (cnt_nn n G f x (List.mem_range.mp hx))
      (square_nonnegative (w x-2*w y))
    have h₂ := Int.mul_le_mul_of_nonneg_right (cnt_ub s u deg sz f (List.mem_range.mp hx))
      (square_nonnegative (w x-w y))
    have ex : w x*w x=v x*v x := ab_sq _
    have ey : w y*w y=v y*v y := ab_sq _
    rw [← ex,← ey]
    grind only
  have eq : ((V n).length : Int) = n := by simp [V]
  simp only [zconst,eq,zadd,zmul,zmulR] at e
  rw [dev_sum,cnt_sum] at e
  unfold norm w at *
  grind only

end E552.Cut11
