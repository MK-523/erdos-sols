import PosSpecCore

namespace E552.PosSpec
open E552.Defect

variable {n d : Nat} {G : Rows} {f : Nat → Int}

theorem imbalance (s : Simple n G) (u : UniqueCommon n G)
    (deg : ∀ x, x<n → (G x).length = d) (h : Signing n f) :
    ((n : Int) - d*d + (d-1))*((Z (V n) f).natAbs : Int) ≤ (mono n G f : Int) := by
  let δ := (n : Int) - d*d + (d-1)
  have bound (a : Int) (ha : a=1 ∨ a = -1) :
      a * (δ*Z (V n) f) ≤ (mono n G f : Int) := by
    have yd : Z (V n) (A (D n G) f) = δ*Z (V n) f := by
      have e := adjoint (simple_D n G) f (fun _ => 1)
      simp only [Int.mul_one] at e
      rw [e,← zmul]
      refine zeq fun x hx => ?_
      rw [A,zconst,Int.mul_one,regular_D s u deg (List.mem_range.mp hx),Int.mul_comm]
    have xd : Z (V n) (fun x => Z (D n G x) (fun _ => f x)) = δ*Z (V n) f := by
      rw [← zmul]
      refine zeq fun x hx => ?_
      rw [zconst,regular_D s u deg (List.mem_range.mp hx)]
    have b : a * (Z (V n) (fun x => Z (D n G x) (fun _ => f x)) +
        Z (V n) (A (D n G) f)) ≤ 2*(mono n G f : Int) := by
      rw [mono_sum,← zadd,← zmul,← zmul]
      refine zle fun x hx => ?_
      rw [A,← zadd,← zmul,← zmul]
      refine zle fun y hy => ?_
      rcases h x (List.mem_range.mp hx) with ex|ex <;>
        rcases h y (mem_D.mp hy).1 with ey|ey <;>
        rcases ha with e|e <;> rw [e,ex,ey] <;> decide
    rw [xd,yd,Int.mul_add] at b
    omega
  by_cases e : 0 ≤ Z (V n) f
  · rw [Int.natAbs_of_nonneg e]
    simpa only [Int.one_mul] using bound 1 (.inl rfl)
  · have ne : 0 ≤ -Z (V n) f := by omega
    have eq := Int.natAbs_of_nonneg ne
    rw [Int.natAbs_neg] at eq
    rw [eq,Int.mul_neg]
    simpa only [Int.neg_mul,Int.one_mul] using bound (-1) (.inr rfl)

theorem cauchy (n : Nat) (f : Nat → Int) :
    Z (V n) f * Z (V n) f ≤ (n : Int) * norm n f := by
  let L := V n
  have e : Z L (fun x => Z L (fun y => 2*(f x*f y))) ≤
      Z L (fun x => Z L (fun y => f x*f x + f y*f y)) := by
    refine zle fun x _ => zle fun y _ => ?_
    have h := square_nonnegative (f x-f y)
    rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm (f y) (f x)] at h
    omega
  have l : (L.length : Int) = n := by rw [show L.length=n from List.length_range]
  simp only [zadd,zconst,l] at e
  rw [zmul L (n : Int)] at e
  simp only [zmul,zmulR] at e
  unfold norm
  simp only [L] at e
  omega

def mag (z : Nat → Int) := fun x => ((z x).natAbs : Int)

theorem magnorm (z : Nat → Int) : norm n (mag z) = norm n z := by
  refine zeq fun x _ => ?_
  unfold mag
  rw [← Int.natCast_mul,Int.natAbs_mul_self]

theorem mag_bound (s : Simple n G) (u : UniqueCommon n G)
    (deg : ∀ x, x<n → (G x).length = d) (z : Nat → Int) :
    norm n (A G z) + norm n (A G (mag z)) ≤
    2*((d : Int)-1)*norm n z + Z (V n) z*Z (V n) z + Z (V n) (mag z)*Z (V n) (mag z) := by
  have e := energy s u deg z
  have a := energy s u deg (mag z)
  rw [magnorm] at a
  have nonneg : 0 ≤ Z (V n) (fun x => z x * A (D n G) z x) +
      Z (V n) (fun x => mag z x * A (D n G) (mag z) x) := by
    have nz (L : List Nat) : Z L (fun _ => 0) = 0 := by rw [zconst,Int.mul_zero]
    rw [← zadd,← nz (V n)]
    refine zle fun x _ => ?_
    rw [A,A,← zmul,← zmul,← zadd,← nz (D n G x)]
    refine zle fun y _ => ?_
    have h : -(z x*z y) ≤ (-(z x*z y)).natAbs := Int.le_natAbs
    rw [Int.natAbs_neg,Int.natAbs_mul,Int.natCast_mul] at h
    unfold mag
    omega
  rw [Int.mul_assoc 2]
  omega

theorem residual (s : Simple n G) (deg : ∀ x, x<n → (G x).length = d)
    (h : Signing n f) (K : Int) :
    ((d : Int)*d-K)*((d : Int)*d-K)*(Z (V n) f*Z (V n) f) ≤
      (n : Int)*(norm n (A G (A G f)) - 2*K*norm n (A G f) + K*K*n) := by
  let q := A G (A G f)
  let r := fun x => q x + (-K)*f x
  have e : Z (V n) r = ((d : Int)*d-K)*Z (V n) f := by
    unfold r q
    rw [zadd,zmul,mass s deg,mass s deg]
    grind only
  have ne : norm n r = norm n q - 2*K*norm n (A G f) + K*K*n := by
    have expand : norm n r = Z (V n) (fun x =>
        q x*q x + (-2*K)*(f x*q x) + (K*K)*(f x*f x)) := by
      refine zeq fun x _ => ?_
      unfold r
      grind only
    rw [expand,zadd,zadd,zmul,zmul]
    change norm n q + _ + K*K*norm n f = _
    have pair : Z (V n) (fun x => f x*q x) = norm n (A G f) :=
      (adjoint s f (A G f)).symm
    rw [unit_norm h,pair]
    grind only
  have c := cauchy n r
  rw [e,ne] at c
  rw [show ((d : Int)*d-K)*((d : Int)*d-K)*(Z (V n) f*Z (V n) f) =
    (((d : Int)*d-K)*Z (V n) f)*(((d : Int)*d-K)*Z (V n) f) by ac_rfl]
  exact c

private theorem zparity (h : Signing n f) {L : List Nat} (bd : Valid n L) :
    (Z L f)%2 = (L.length : Int)%2 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have e := ih (fun z hz => bd z (List.mem_cons_of_mem _ hz))
    rw [zcons,List.length_cons,Int.natCast_succ]
    rcases h a (bd a List.mem_cons_self) with eq|eq <;> rw [eq] <;> omega

theorem parity_gap (s : Simple n G) (deg : ∀ x, x<n → (G x).length = d)
    (h : Signing n f) {r : Int} (par : r%2 ≠ (d : Int)%2) :
    2*r*Z (V n) (mag (A G f)) + (n : Int) ≤ norm n (A G f) + (n : Int)*(r*r) := by
  have e : Z (V n) (fun x => 2*r*mag (A G f) x + 1) ≤
      Z (V n) (fun x => mag (A G f) x*mag (A G f) x + r*r) := by
    refine zle fun x hx => ?_
    have xb := List.mem_range.mp hx
    have p := zparity h (s.bound x xb)
    rw [deg _ xb] at p
    have ne : r - mag (A G f) x ≠ 0 := by
      unfold mag A
      omega
    have nz : (r - mag (A G f) x) * (r - mag (A G f) x) ≠ 0 := fun he => ne ((Int.mul_eq_zero.mp he).elim id id)
    have h1 := square_nonnegative (r - mag (A G f) x)
    have one : 1 ≤ (r - mag (A G f) x) * (r - mag (A G f) x) := by omega
    rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm (mag (A G f) x) r] at one
    rw [Int.mul_assoc]
    omega
  rw [zadd,zadd,zmul,zconst,zconst,List.length_range,Int.mul_one] at e
  rw [← magnorm (A G f)]
  exact e
end E552.PosSpec
