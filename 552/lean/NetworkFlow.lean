import BlockCauchy
import NetworkRoutes

namespace E552.Network
open E552.Defect E552.PosSpec E552.Block

theorem flow {k a c t A x y : Nat} {G H : Rows} {X : List Nat}
    (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ x, x<k^2 → (G x).length=k-a) (sh : Simple (k^2) H)
    (sub : ∀ x, x<k^2 → H x ⊆ G x)
    (reg : ∀ x, x<k^2 → (H x).length=k-c) (ck : c≤k)
    (xb : x<k^2) (yb : y<k^2) (ne : x≠y)
    (nx : X.Nodup) (inc : X ⊆ G x) (out : ∀ i ∈ X, i ∉ H x)
    (tx : X.length=t) (cx : cost (k^2) G c X ≤ A*(t*t)) :
    ∃ e : Nat, e*e ≤ (c-a)*(e+A*(t*t)) ∧
      t*(c-a) ≤ t+(c-a) + e + overlap (k^2) G H x y := by
  obtain ⟨sp,lp⟩ := Pres.minus s sh sub
  have len (z) (hz : z<k^2) : (Pres.Minus G H z).length = c-a := by
    have h := lp z hz
    rw [deg z hz,reg z hz] at h
    omega
  let E := S (Pres.Minus G H y) (hits (D (k^2) G) X)
  refine ⟨E,?_,?_⟩
  · have b : Valid (k^2) X := fun i hi => s.bound x xb i (inc hi)
    have h := capped_cauchy (G:=G) nx b (sp.nodup y yb) (sp.bound y yb)
      (show (Pres.Minus G H y).length ≤ c by rw [len y yb]; omega)
    dsimp only at h
    rw [len y yb] at h
    exact Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.add_le_add_left cx _))
  · have q := Network.routes s u sub xb yb ne nx inc out
    dsimp only at q
    rw [tx,len y yb] at q
    exact q

end E552.Network
