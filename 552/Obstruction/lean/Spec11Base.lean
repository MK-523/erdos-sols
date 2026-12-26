import PosSpecAll
namespace E552.Cut11
open E552.Defect E552.PosSpec
set_option maxHeartbeats 1400000
variable {n d : Nat} {G : Rows} {f : Nat → Int} {r : Int}

abbrev mass1 (n : Nat) (f : Nat → Int) := Z (V n) f
abbrev ab (u : Int) := (u.natAbs : Int)
abbrev nonneg (n : Nat) (p : Nat → Int) := ∀ x, x<n → 0≤p x
abbrev eqdeg (n d : Nat) (G : Rows) := ∀ x, x<n → (G x).length=d
abbrev size (n d : Nat) (r : Int) := r=(n : Int)-d*d+(d-1)
abbrev defect (n : Nat) (G : Rows) := A (D n G)
def count (n : Nat) (G : Rows) (f : Nat → Int) (x : Nat) :=
  Z (D n G x) fun y => if f x=f y then 1 else 0
def charge (n : Nat) (G : Rows) (f : Nat → Int) (x : Nat) :=
  count n G f x * f x
def plus (n : Nat) (G : Rows) (r : Int) (z : Nat → Int) (x : Nat) :=
  defect n G z x + r*z x
def form (n : Nat) (G : Rows) (r : Int) (z : Nat → Int) :=
  Z (V n) fun x => z x * plus n G r z x
def err (G : Rows) (f : Nat → Int) (m : Int) (x : Nat) :=
  A G f x + (-m)*f x

theorem zn (L : List Nat) {p : Nat → Int} (h : ∀ x ∈ L, 0 ≤ p x) : 0 ≤ Z L p := by
  have h0 : Z L (fun _ => 0) = 0 := by rw [zconst,Int.mul_zero]
  exact Int.le_trans (Int.le_of_eq h0.symm) (zle h)

theorem mag_nn (z : Nat → Int) (x : Nat) : 0≤mag z x := by unfold mag; omega

theorem mag_z (L : List Nat) (z : Nat → Int) : ab (Z L z) ≤ Z L (mag z) := by
  have e : Z L z ≤ Z L (mag z) := zle fun x _ => Int.le_natAbs
  have e' : Z L (fun x => (-1)*z x) ≤ Z L (mag z) := by
    refine zle fun x _ => ?_
    unfold mag
    omega
  rw [zmul] at e'
  unfold ab
  omega

theorem norm_nn (n : Nat) (z : Nat → Int) : 0 ≤ norm n z :=
  zn _ fun _ _ => square_nonnegative _

theorem sq_le {x y : Int} (a : 0 ≤ x) (b : x≤y) : x*x ≤ y*y :=
  Int.mul_le_mul b b a (Int.le_trans a b)

theorem ab_sq (x : Int) : ab x*ab x=x*x := by
  unfold ab
  rw [← Int.natCast_mul,Int.natAbs_mul_self]

theorem cnt_nn (n : Nat) (G : Rows) (f : Nat → Int) :
    nonneg n (count n G f) := fun _ _ => zn _ fun _ _ => by split <;> decide

theorem cnt_sum (n : Nat) (G : Rows) (f : Nat → Int) :
    Z (V n) (count n G f) = (mono n G f : Int) := (mono_sum n G f).symm

theorem cnt_ub (s : Simple n G) (u : UniqueCommon n G) (deg : eqdeg n d G)
    (sz : size n d r) (f : Nat → Int) {x : Nat} (hx : x<n) :
    count n G f x ≤ r := by
  have e : count n G f x ≤ Z (D n G x) (fun _ => 1) :=
    zle fun _ _ => by split <;> decide
  rw [zconst,Int.mul_one,regular_D s u deg hx,← sz] at e
  exact e

theorem dmass (s : Simple n G) (u : UniqueCommon n G) (deg : eqdeg n d G)
    (sz : size n d r) (z : Nat → Int) :
    Z (V n) (defect n G z) = r*Z (V n) z := by
  have e := adjoint (simple_D n G) z (fun _ => 1)
  simp only [Int.mul_one] at e
  rw [e,← zmul]
  exact zeq fun x hx => by
    rw [A,zconst,regular_D s u deg (List.mem_range.mp hx),← sz,Int.mul_one,Int.mul_comm]

theorem dmag (s : Simple n G) (u : UniqueCommon n G) (deg : eqdeg n d G)
    (sz : size n d r) (z : Nat → Int) :
    Z (V n) (mag (defect n G z)) ≤ r*Z (V n) (mag z) := by
  rw [← dmass s u deg sz]
  exact zle fun x _ => mag_z _ _

theorem sign_plus (s : Simple n G) (u : UniqueCommon n G) (deg : eqdeg n d G)
    (sz : size n d r) (h : Signing n f) {x : Nat} (hx : x<n) :
    plus n G r f x = 2 * charge n G f x := by
  have e : r*f x = Z (D n G x) (fun _ => f x) := by
    rw [zconst,regular_D s u deg hx,← sz]
  unfold plus defect A charge count
  rw [e,← zadd,← zmulR,← zmul]
  refine zeq fun y hy => ?_
  rcases h x hx with p|p <;> rcases h y (mem_D.mp hy).1 with q|q <;> rw [p,q] <;> decide

theorem commute (s : Simple n G) (u : UniqueCommon n G) (deg : eqdeg n d G)
    (z : Nat → Int) {x : Nat} (hx : x<n) :
    A G (defect n G z) x = defect n G (A G z) x := by
  have e : A G (A G (A G z)) x + A G (defect n G z) x =
      ((d : Int)-1)*(A G z x) + d*Z (V n) z := by
    change Z (G x) _ + Z (G x) _ = _ * Z (G x) _ + _
    rw [← zadd,← zmul,← deg x hx,← zconst,← zadd]
    refine zeq fun y hy => ?_
    rw [deg x hx]
    exact gram s u deg z (s.bound _ hx _ hy)
  have b := gram s u deg (A G z) hx
  rw [mass s deg] at b
  exact Int.add_left_cancel (e.trans b.symm)

theorem through (s : Simple n G) (u : UniqueCommon n G) (deg : eqdeg n d G)
    (sz : size n d r) (h : Signing n f) {x : Nat} (hx : x<n) :
    plus n G r (A G f) x = 2*A G (charge n G f) x := by
  unfold plus
  rw [← commute s u deg f hx]
  change Z (G x) _ + _ * Z (G x) _ = _ * Z (G x) _
  rw [← zmul,← zadd,← zmul]
  exact zeq fun y hy => sign_plus s u deg sz h (s.bound _ hx _ hy)

theorem qcomm (s : Simple n G) (u : UniqueCommon n G) (deg : eqdeg n d G)
    (sz : size n d r) (h : Signing n f) (m : Int) {x : Nat} (hx : x<n) :
    plus n G r (err G f m) x =
      2*A G (charge n G f) x + ((-2)*m)*charge n G f x := by
  have a := through s u deg sz h hx
  have b := sign_plus s u deg sz h hx
  unfold err
  unfold plus defect A at a b ⊢
  rw [zadd,zmul]
  grind only

end E552.Cut11
