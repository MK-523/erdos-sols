import PosSpecSign
import PresSplit

namespace E552.PosSpec
open E552.Defect

variable {n d g p k : Nat} {G H : Rows}

private theorem list_cauchy (L : List Nat) (f : Nat → Int) :
    Z L f * Z L f ≤ (L.length : Int) * Z L (fun x => f x * f x) := by
  have e : Z L (fun x => Z L (fun y => 2*(f x*f y))) ≤
      Z L (fun x => Z L (fun y => f x*f x + f y*f y)) := by
    refine zle fun x _ => zle fun y _ => ?_
    have h := square_nonnegative (f x-f y)
    rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm (f y) (f x)] at h
    omega
  simp only [zadd,zconst] at e
  rw [zmul L (L.length : Int)] at e
  simp only [zmul,zmulR] at e
  omega

private theorem trivial_bound (s : Simple n G) (deg : ∀ x, x<n → (G x).length = g)
    (f : Nat → Int) : norm n (A G f) ≤ (g : Int)*g*norm n f := by
  calc
    _ ≤ Z (V n) (fun x => (g : Int)*A G (fun y => f y*f y) x) := by
      refine zle fun x hx => ?_
      have h := list_cauchy (G x) f
      rw [deg x (List.mem_range.mp hx)] at h
      exact h
    _ = _ := by rw [zmul,mass s deg,Int.mul_assoc]; rfl

private theorem quadratic_lower (s : Simple n G) {r : Int}
    (deg : ∀ x, x<n → ((G x).length : Int) = r) (f : Nat → Int) :
    0 ≤ Z (V n) (fun x => f x * A G f x) + r * norm n f := by
  let b := fun x => f x * f x
  let F := fun x y => b x + b y + 2*(f x*f y)
  have nonneg : 0 ≤ Z (V n) (fun x => Z (G x) (F x)) := by
    have e (L : List Nat) : Z L (fun _ => 0) = 0 := by rw [zconst,Int.mul_zero]
    rw [← e (V n)]
    refine zle fun x _ => ?_
    rw [← e (G x)]
    refine zle fun y _ => ?_
    unfold F b
    have h := square_nonnegative (f x+f y)
    rw [Int.add_mul,Int.mul_add,Int.mul_add,Int.mul_comm (f y) (f x)] at h
    omega
  have right : Z (V n) (fun x => Z (G x) b) = r * norm n f := by
    have e := adjoint s b (fun _ => 1)
    simp only [Int.mul_one] at e
    change Z (V n) (A G b) = _
    rw [e,Int.mul_comm r]
    change _ = Z (V n) b * r
    rw [← zmulR]
    refine zeq fun x hx => ?_
    rw [A,zconst,Int.mul_one,deg x (List.mem_range.mp hx)]
  have left : Z (V n) (fun x => Z (G x) (fun _ => b x)) = r * norm n f := by
    unfold norm
    rw [← zmul]
    refine zeq fun x hx => ?_
    rw [zconst,deg x (List.mem_range.mp hx)]
  have last : Z (V n) (fun x => Z (G x) (fun y => 2*(f x*f y))) =
      2*Z (V n) (fun x => f x*A G f x) := by
    rw [← zmul]
    refine zeq fun x _ => ?_
    rw [zmul,zmul]
    rfl
  unfold F at nonneg
  simp only [zadd] at nonneg
  rw [left,right,last] at nonneg
  omega

theorem spectral_upper (s : Simple n G) (u : UniqueCommon n G)
    (deg : ∀ x, x<n → (G x).length = g) (f : Nat → Int) :
    norm n (A G f) ≤ ((n : Int)-g*g+2*(g-1))*norm n f + Z (V n) f*Z (V n) f := by
  have lower := quadratic_lower (simple_D n G) (fun _ hx => regular_D s u deg hx) f
  have eq := energy s u deg f
  rw [show (n : Int)-g*g+2*(g-1) =
    ((n : Int)-g*g+(g-1))+(g-1) by omega,Int.add_mul]
  omega

theorem norm_nonneg (n : Nat) (f : Nat → Int) : 0 ≤ norm n f := by
  have e : Z (V n) (fun _ => 0) = 0 := by rw [zconst,Int.mul_zero]
  rw [← e]
  exact zle fun x _ => square_nonnegative (f x)

private theorem splitA (s : Simple n G) (t : Simple n H)
    (sub : ∀ x, x<n → H x ⊆ G x) (f : Nat → Int) {x} (hx : x<n) :
    A G f x = A H f x + A (Pres.Minus G H) f x := by
  unfold A
  have sm := (Pres.minus s t sub).1
  rw [zrow s hx,zrow t hx,zrow sm hx,← zadd]
  refine zeq fun y _ => ?_
  by_cases h : y ∈ H x
  · simp [Pres.minus_mem,h,sub x hx h]
  · simp [Pres.minus_mem,h]

private theorem young (s : Simple n G) (t : Simple n H)
    (sub : ∀ x, x<n → H x ⊆ G x) (f : Nat → Int) (a : Int) :
    a * norm n (A H f) + norm n (fun x => A G f x + a*A (Pres.Minus G H) f x) =
    (a+1)*(norm n (A G f) + a*norm n (A (Pres.Minus G H) f)) := by
  unfold norm
  rw [← zmul,← zadd,← zmul _ a,← zadd,← zmul]
  refine zeq fun x hx => ?_
  simp only [splitA s t sub f (List.mem_range.mp hx)]
  grind only

private theorem residual_lower (s : Simple n G) (deg : ∀ x, x<n → (G x).length = g)
    (t : Simple n H) (reg : ∀ x, x<n → (H x).length = p)
    (hn : 0 < n) {a : Int} (large : (n : Int) ≤ (g+a*p)*(g+a*p))
    (f : Nat → Int) :
    Z (V n) f*Z (V n) f ≤ norm n (fun x => A G f x + a*A H f x) := by
  have c := cauchy n (fun x => A G f x + a*A H f x)
  rw [zadd,zmul,mass s deg,mass t reg] at c
  apply Int.le_of_mul_le_mul_left _ (show 0 < (n : Int) by omega)
  refine Int.le_trans (Int.mul_le_mul_of_nonneg_right large (square_nonnegative (Z (V n) f))) ?_
  rw [show ((g : Int)+a*p)*(g+a*p)*(Z (V n) f*Z (V n) f) =
    ((g : Int)*Z (V n) f + a*(p*Z (V n) f))*((g : Int)*Z (V n) f + a*(p*Z (V n) f))
      by grind only]
  exact c

/-- A weighted quadratic estimate for every regular spanning subgraph H.
    Optimizing the free integer a approximates the square of the sum of
    the two spectral bounds, without adjoining real square roots. -/
theorem thin_norm (s : Simple n G) (u : UniqueCommon n G)
    (deg : ∀ x, x<n → (G x).length = g) (t : Simple n H)
    (sub : ∀ x, x<n → H x ⊆ G x) (reg : ∀ x, x<n → (H x).length = d)
    (loss : g=d+p) (hn : 0<n) {a : Int} (ha : 0 ≤ a)
    (large : (n : Int) ≤ (g+a*p)*(g+a*p)) (f : Nat → Int) :
    a * norm n (A H f) ≤
      (a+1)*((n : Int)-g*g+2*(g-1)+a*p*p)*norm n f + a*(Z (V n) f*Z (V n) f) := by
  obtain ⟨sm,me⟩ := Pres.minus s t sub
  have pm (x) (hx : x<n) : (Pres.Minus G H x).length=p := by
    have eq := me x hx
    rw [deg x hx,reg x hx,loss] at eq
    omega
  have e := young s t sub f a
  have r := residual_lower s deg sm pm hn large f
  have bound := Int.mul_le_mul_of_nonneg_left
    (Int.add_le_add (spectral_upper s u deg f)
      (Int.mul_le_mul_of_nonneg_left (trivial_bound sm pm f) ha))
        (show 0 ≤ a+1 by omega)
  rw [← e] at bound
  have eq :
      (a+1)*((((n : Int)-g*g+2*(g-1))*norm n f + Z (V n) f*Z (V n) f) +
        a*((p : Int)*p*norm n f)) =
      (a+1)*((n : Int)-g*g+2*(g-1)+a*p*p)*norm n f + a*(Z (V n) f*Z (V n) f) +
        Z (V n) f*Z (V n) f := by grind only
  rw [eq] at bound
  omega

private theorem coeff {k C p g d : Int}
    (hc : 1 ≤ C) (hp : 1 ≤ p) (hg : k = g+(C-1)) (hd : g=d+p)
    (large : 16*C*p ≤ k) :
    (4*C+1)*(k*k-g*g+2*(g-1) + 4*C*p*p) ≤
    4*C*(k*k-d*d+2*(d-1)-p*k) := by
  have nc : 0 ≤ C := by omega
  have np : 0 ≤ p := by omega
  have cp := Int.mul_nonneg nc np
  have nk : 0 ≤ k := by
    rw [Int.mul_assoc] at large
    omega
  have a := Int.mul_nonneg (Int.mul_nonneg nc nk) (show 0 ≤ p-1 by omega)
  have b := Int.mul_nonneg cp (show 0 ≤ k-16*C*p by omega)
  have e := Int.mul_nonneg (Int.mul_nonneg nc cp) (show 0 ≤ p-1 by omega)
  have f := Int.mul_nonneg (Int.mul_nonneg cp np) (show 0 ≤ C-1 by omega)
  have h := square_nonnegative C
  have id :
      4*C*(k*k-d*d+2*(d-1)-p*k) - (4*C+1)*(k*k-g*g+2*(g-1) + 4*C*p*p) =
        2*(C*k*(p-1)) + 2*(C*p*(k-16*C*p)) + 8*(C*(C*p)*(p-1)) +
          8*(C*p*p*(C-1)) + C*C + 1 := by
    rw [hg,hd]
    grind only
  omega

theorem thin_square {c : Nat} (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ x, x<k^2 → (G x).length = g) (t : Simple (k^2) H)
    (sub : ∀ x, x<k^2 → H x ⊆ G x) (reg : ∀ x, x<k^2 → (H x).length = d)
    (base : k=g+c) (loss : g=d+p) (hp : 1 ≤ p) (large : 16*(c+1)*p ≤ k)
    (f : Nat → Int) :
    let N := ((k^2 : Nat) : Int)
    norm (k^2) (A H f) ≤ (N-d*d+2*(d-1)-p*k)*norm (k^2) f +
      Z (V (k^2)) f*Z (V (k^2)) f := by
  let C := (c : Int)+1
  have hn : 0 < k^2 := Nat.pow_pos (by omega)
  have hc : 1 ≤ C := by unfold C; omega
  have a : 0 < 4*C := by omega
  have hd : (g : Int) = d+p := by omega
  have hg : (k : Int) = g+(C-1) := by unfold C; omega
  have big : 16*C*p ≤ (k : Int) := by
    have h : ((16*(c+1)*p : Nat) : Int) ≤ k := by omega
    simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_one] at h
    exact h
  have up : (k : Int) ≤ g+4*C*p := by
    have e := Int.mul_le_mul_of_nonneg_left (show 1 ≤ (p : Int) by omega) (Int.le_of_lt a)
    rw [Int.mul_one] at e
    omega
  have eq : ((k^2 : Nat) : Int) = (k : Int)*k := by rw [Nat.pow_two,Int.natCast_mul]
  have sq : ((k^2 : Nat) : Int) ≤ (g+4*C*p)*(g+4*C*p) := by
    rw [eq]
    exact Int.mul_le_mul up up (by omega) (by omega)
  have ht := thin_norm s u deg t sub reg loss hn (Int.le_of_lt a) sq f
  have he := coeff hc (by omega : 1 ≤ (p : Int)) hg hd big
  have bound := Int.mul_le_mul_of_nonneg_right he (norm_nonneg (k^2) f)
  rw [← eq] at bound
  apply Int.le_of_mul_le_mul_left _ a
  apply Int.le_trans ht
  rw [Int.mul_add (4*C) _ (Z _ _ * Z _ _),← Int.mul_assoc (4*C)]
  rw [← Int.mul_assoc (4*C) _ (norm (k^2) f)]
  exact Int.add_le_add_right bound _

/-- An upper bound on the absolute quadratic form of the defect graph
    for each integer vector orthogonal to the constants. -/
def Flat (N coeff : Nat) (H : Rows) : Prop :=
  ∀ f : Nat → Int, Z (V N) f = 0 →
    ((Z (V N) (fun x => f x * A (D N H) f x)).natAbs : Int) ≤ (coeff : Int)*norm N f

private theorem inherited (u : UniqueCommon n G) (sub : ∀ x, x<n → H x ⊆ G x) :
    UniqueCommon n H := by
  intro x hx y hy ne a ax ay b bx by'
  exact u x hx y hy ne a (sub x hx ax) (sub y hy ay) b (sub x hx bx) (sub y hy by')

/-- Simultaneous two-sided control for all sufficiently thinned hosts.
    The coefficient depends on the starting degree loss a, even if the
    final loss c is much larger. -/
theorem thin_flat {k a c : Nat} {G H : Rows}
    (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ x, x<k^2 → (G x).length=k-a) (t : Simple (k^2) H)
    (sub : ∀ x, x<k^2 → H x ⊆ G x) (reg : ∀ x, x<k^2 → (H x).length=k-c)
    (loss : 4*a+1000 ≤ c) (large : c^2 ≤ k) :
    Flat (k^2) ((4*a+7)*k) H := by
  intro f zero
  let g := k-a
  let d := k-c
  let p := c-a
  let n := k^2
  let M := (4*a+7)*k
  have ck : c ≤ k := by
    have e := Nat.mul_le_mul_left c (show 1 ≤ c by omega)
    rw [Nat.mul_one] at e
    rw [Nat.pow_two] at large
    omega
  have pk : p*p ≤ k := by
    rw [Nat.pow_two] at large
    exact Nat.le_trans (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)) large
  have up : (k : Int) ≤ (g : Int)+1*p := by unfold g p; omega
  have nk : (n : Int) = (k : Int)*k := by unfold n; rw [Nat.pow_two,Int.natCast_mul]
  have sq : (n : Int) ≤ ((g : Int)+1*p)*(g+1*p) := by
    rw [nk]
    exact Int.mul_le_mul up up (by omega) (by omega)
  have diff : g = d+p := by unfold d p g; omega
  have pos : 0 < n := Nat.pow_pos (by omega)
  have h := thin_norm (g:=g) (d:=d) s u deg t sub reg diff pos (by decide : (0 : Int) ≤ 1) sq f
  rw [zero,Int.zero_mul,Int.mul_zero,Int.add_zero,Int.one_mul,Int.one_mul] at h
  have m : (M : Int) = (4*(a : Int)+7)*k := by
    unfold M
    rw [Int.natCast_mul,Int.natCast_add,Int.natCast_mul]
    rfl
  have estimate : (1+1)*((n : Int)-g*g+2*(g-1)+(p : Int)*p) ≤ (M : Int) := by
    have b : (p : Int)*p ≤ k := by rw [← Int.natCast_mul]; omega
    have eg : (k : Int) = (g : Int)+a := by unfold g; omega
    have e : (n : Int)-g*g+2*(g-1) =
        2*((a : Int)+1)*k - ((a : Int)+1)*(a+1)-1 := by
      rw [nk,eg]
      grind only
    rw [e,m]
    have v := square_nonnegative ((a : Int)+1)
    have r : (4*(a : Int)+7)*k = 4*((a : Int)+1)*k + 3*k := by grind only
    rw [r,Int.mul_assoc 2,Int.mul_assoc 4]
    omega
  have ne := norm_nonneg n f
  have bound := Int.le_trans h (Int.mul_le_mul_of_nonneg_right estimate ne)
  have z := energy t (inherited u sub) reg f
  rw [zero,Int.zero_mul,Int.add_zero] at z
  have d1 : 0 ≤ (d : Int)-1 := by
    have e := Nat.mul_le_mul_left c (show 2 ≤ c by omega)
    rw [Nat.pow_two] at large
    unfold d
    omega
  have d2 : (d : Int)-1 ≤ (M : Int) := by
    have e := Nat.mul_le_mul_right k (show 1 ≤ 4*a+7 by omega)
    rw [Nat.one_mul] at e
    unfold M d
    omega
  have nneg := Int.mul_nonneg d1 ne
  have dtop := Int.mul_le_mul_of_nonneg_right d2 ne
  have ht := norm_nonneg (k^2) (A H f)
  unfold d n M at *
  omega

#print axioms thin_norm
#print axioms thin_square
#print axioms thin_flat
end E552.PosSpec
