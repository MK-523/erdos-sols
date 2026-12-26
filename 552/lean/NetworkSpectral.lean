import Network
import PosSpecThin

namespace E552.Network
open E552.Defect E552.PosSpec

variable {N n x g d p : Nat} {G H : Rows}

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

private theorem product {P : Rows} (sub : ∀ i, i<n → P i ⊆ G i) (s : Simple n G) {x : Nat} (hx : x < n) (f : Nat → Int) :
    A P (A G f) x = Z (V n) (fun y => (hits G (P x) y : Int) * f y) := by
  let F := fun z y => if z ∈ G y then f y else 0
  calc
    _ = Z (P x) (fun z => Z (V n) (F z)) := by
      refine zeq fun z hz => ?_
      unfold A
      have zb := s.bound x hx z (sub x hx hz)
      rw [zrow s zb]
      refine zeq fun y hy => ?_
      have e : y ∈ G z ↔ z ∈ G y :=
        ⟨s.symm z zb y, s.symm y (List.mem_range.mp hy) z⟩
      simp only [F,e]
    _ = Z (V n) (fun y => Z (P x) (fun z => F z y)) := zswap _ _ _
    _ = _ := by
      refine zeq fun y _ => ?_
      rw [hits_eq,← zcast,← zmulR]
      refine zeq fun z _ => ?_
      by_cases h : z ∈ G y <;> simp [F,h]

/-- The adjacency operator of the directed network is the product of
    the deleted-edge operator and the host operator, minus p times I. -/
theorem product_identity (s : Simple N G) (u : UniqueCommon N G)
    (xb : x<N) (deleted : (Pres.Minus G H x).length=p) (f : Nat → Int) :
    A (Pres.Minus G H) (A G f) x = A (L N G H) f x + (p : Int)*f x := by
  let P := Pres.Minus G H
  have sub (v) (_ : v<N) : P v ⊆ G v := fun _ h => (Pres.minus_mem.mp h).1
  have nd : (P x).Nodup := List.filter_sublist.nodup (s.nodup x xb)
  have nl := nodup_L N G H x
  have inc : L N G H x ⊆ V N := List.filter_sublist.subset
  have sx : [x] ⊆ V N := by simp [V,xb]
  have sing := zsub (by simp : [x].Nodup) List.nodup_range sx (fun _ => (p : Int)*f x)
  rw [zconst,List.length_singleton,Int.natCast_one,Int.one_mul] at sing
  rw [product sub s xb,sing]
  change _ = Z (L N G H x) f + _
  rw [zsub nl List.nodup_range inc,← zadd]
  refine zeq fun z hz => ?_
  have zb := List.mem_range.mp hz
  by_cases ne : x=z
  · subst z
    have diag : hits G (P x) x = p := by
      unfold hits
      rw [List.filter_eq_self.mpr (fun _ h => decide_eq_true (sub _ xb h)),deleted]
    simp [diag,mem_L]
  · have one : hits G (P x) z ≤ 1 := by
      have e : ((P x).filter fun i => decide (i ∈ G z)) ⊆
          ((G x).filter fun i => decide (i ∈ G z)) := by
        intro i hi
        exact List.mem_filter.mpr ⟨sub _ xb (List.mem_filter.mp hi).1,(List.mem_filter.mp hi).2⟩
      exact Nat.le_trans ((List.filter_sublist.nodup nd).length_le_of_subset e)
        (common_le_one s u xb zb ne)
    have iff' : z ∈ L N G H x ↔ 0 < hits G (P x) z := by
      simp [mem_L,zb,ne,hit_pos,P]
    by_cases e : 0 < hits G (P x) z
    · simp [if_pos (iff'.mpr e),Ne.symm ne,show hits G (P x) z=1 by omega]
    · simp [if_neg (mt iff'.mp e),Ne.symm ne,show hits G (P x) z=0 by omega]

private theorem polar (t u v w : Int) (e : u = v+w) :
    t*(v*v) ≤ (t+1)*(u*u + t*(w*w)) := by
  have r := square_nonnegative (u+t*w)
  have id : (t+1)*(u*u+t*(w*w)) = t*(v*v)+(u+t*w)*(u+t*w) := by
    rw [e]
    grind only
  omega

/-- Weighted singular value bound. Choosing t close to the square root of
    the host bound recovers the triangle inequality up to integer rounding. -/
theorem spectral_weighted (s : Simple N G) (u : UniqueCommon N G)
    (deg : ∀ x, x<N → (G x).length=g) (sh : Simple N H)
    (sub : ∀ x, x<N → H x ⊆ G x) (reg : ∀ x, x<N → (H x).length=d)
    (loss : g=d+p) (f : Nat → Int) (zero : Z (V N) f = 0) {t : Int} (ht : 0 ≤ t) :
    t * norm N (A (L N G H) f) ≤
      (t+1)*(p : Int)*p*((N : Int)-g*g+2*(g-1)+t)*norm N f := by
  obtain ⟨sp,lp⟩ := Pres.minus s sh sub
  have deleted (x) (hx : x<N) : (Pres.Minus G H x).length=p := by
    have e := lp x hx
    rw [deg x hx,reg x hx] at e
    omega
  let P := Pres.Minus G H
  let K := (N : Int)-g*g+2*(g-1)
  let q := (p : Int)*p
  have first : t * norm N (A (L N G H) f) ≤
      (t+1)*(norm N (A P (A G f)) + t*(q*norm N f)) := by
    unfold norm
    rw [← zmul,← zmul _ q,← zmul _ t,← zadd,← zmul]
    refine zle fun x hx => ?_
    have e := product_identity s u (List.mem_range.mp hx) (deleted x (List.mem_range.mp hx)) f
    have ep : q*(f x*f x) = (p*f x)*(p*f x) := by unfold q; grind only
    rw [ep]
    exact polar _ _ _ _ e
  have base := spectral_upper s u deg f
  rw [zero,Int.zero_mul,Int.add_zero] at base
  have bp : norm N (A P (A G f)) ≤ q*(K*norm N f) :=
    Int.le_trans (trivial_bound sp deleted (A G f))
      (Int.mul_le_mul_of_nonneg_left base (square_nonnegative p))
  have step := Int.mul_le_mul_of_nonneg_left (Int.add_le_add_right bp (t*(q*norm N f)))
    (show 0 ≤ t+1 by omega)
  refine Int.le_trans (Int.le_trans first step) (Int.le_of_eq ?_)
  unfold q K
  grind only

/-- A fixed-parameter bound, uniform in the final degree. -/
theorem spectral (s : Simple N G) (u : UniqueCommon N G)
    (deg : ∀ x, x<N → (G x).length=g) (sh : Simple N H)
    (sub : ∀ x, x<N → H x ⊆ G x) (reg : ∀ x, x<N → (H x).length=d)
    (loss : g=d+p) (f : Nat → Int) (zero : Z (V N) f = 0) :
    norm N (A (L N G H) f) ≤
      2*(p : Int)*p*((N : Int)-g*g+2*(g-1)+1)*norm N f := by
  have e := spectral_weighted s u deg sh sub reg loss f zero (by decide : (0:Int)≤1)
  rw [Int.one_mul] at e
  exact e

#print axioms product_identity
#print axioms spectral_weighted
#print axioms spectral
end E552.Network
