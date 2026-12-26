import BatchCauchy
import BatchDouble

namespace E552.Balanced
open E552.Defect E552.PosSpec E552.Diam E552.Batch

/-- Pair the selected deleted neighbors with all deleted neighbors at the
    other end, in both directions. Bound missed pairs via the two costs. -/
theorem routes {k a c t A x y : Nat} {G H : Rows} {X Y : List Nat}
    (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ x, x<k^2 → (G x).length=k-a) (sh : Simple (k^2) H)
    (sub : ∀ x, x<k^2 → H x ⊆ G x)
    (reg : ∀ x, x<k^2 → (H x).length=k-c) (ck : c≤k)
    (xb : x<k^2) (yb : y<k^2) (ne : x≠y)
    (nx : X.Nodup) (inc : X ⊆ G x) (out : ∀ i ∈ X, i ∉ H x)
    (ny : Y.Nodup) (inc' : Y ⊆ G y) (out' : ∀ i ∈ Y, i ∉ H y)
    (tx : X.length=t) (ty : Y.length=t)
    (cx : cost (k^2) G X ≤ A*(t*t)) (cy : cost (k^2) G Y ≤ A*(t*t)) :
    ∃ e f : Nat, e*e ≤ (c-a)*(e+A*(t*t)) ∧ f*f ≤ (c-a)*(f+A*(t*t)) ∧
      2*(t*(c-a)) ≤ 2*(t+(c-a)) + e + f + t*t + overlap (k^2) H x y := by
  obtain ⟨sp,lp⟩ := Pres.minus s sh sub
  have len (z) (hz : z<k^2) : (Pres.Minus G H z).length = c-a := by
    have h := lp z hz
    rw [deg z hz,reg z hz] at h
    omega
  let E := S (Pres.Minus G H y) (hits (D (k^2) G) X)
  let F := S (Pres.Minus G H x) (hits (D (k^2) G) Y)
  refine ⟨E,F,?_,?_,routes_double s u sub xb yb ne nx inc out ny inc' out' tx ty
    (len x xb) (len y yb)⟩
  · have b : Valid (k^2) X := fun i hi => s.bound x xb i (inc hi)
    have h := batch_cauchy (G:=G) nx b (sp.nodup y yb) (sp.bound y yb)
    dsimp only at h
    rw [len y yb] at h
    exact Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.add_le_add_left cx _))
  · have b : Valid (k^2) Y := fun i hi => s.bound y yb i (inc' hi)
    have h := batch_cauchy (G:=G) ny b (sp.nodup x xb) (sp.bound x xb)
    dsimp only at h
    rw [len x xb] at h
    exact Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.add_le_add_left cy _))

#print axioms routes
end E552.Balanced
