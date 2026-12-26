import Chain11
import CountPower11
import Finish11

namespace E552.Counting
open E552.Defect

variable {k c z g d t : Nat} {G K : Rows} {L : List Rows}

/-- Lower bound for any list covering the labelled pinned factors by
adjacency. The list may repeat candidates. -/
theorem supply (hc : 1≤c) (big : 100*c*c*c ≤ k) (hd : k=d+c) (ng : g≤k)
    (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ x, x<k^2 → (G x).length=g) (pins : Reg.Sub (k^2) G K 0)
    (budget : ∀ x, x<k^2 → (K x).length ≤ z)
    (small : 32*c*c*z ≤ k) (order : Reg.strong_threshold (c+z)<k)
    (par : k^2*d%2=0) (room : 2*t+d+2 ≤ g)
    (good : ∀ J ∈ L, Cover.Valid (k^2) d J ∧ Cover.Sub (k^2) J G)
    (cover : ∀ H, Cover.Valid (k^2) d H → Cover.Sub (k^2) H G → Cover.Sub (k^2) K H →
      ∃ J ∈ L, Cover.Same (k^2) H J) :
    k^(t*k^2) ≤ (32*c*c*c)^(t*k^2)*L.length := by
  have own : Reg.Sub (k^2) G G (d+1) := ⟨s,fun _ _ _ h => h,fun x hx => by rw [deg _ hx]; omega⟩
  have vol : Reg.Vol (k^2) G + 2*0 = k^2*g := by
    have eq : Reg.Vol (k^2) G = S (V (k^2)) (fun _ => g) :=
      S_eq fun i hi => deg i (List.mem_range.mp hi)
    rw [eq,S_const,List.length_range]; simp
  have cap : 2*(0+t*k^2)+k^2*(d+2) ≤ k^2*g := by
    rw [Nat.zero_add, show 2*(t*k^2)=k^2*(2*t) by ac_rfl,←Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  have ok (J) (hj : J ∈ L) : Reg.Sub (k^2) G J d := by
    obtain ⟨⟨sj,_,dj⟩,sub⟩ := good J hj
    exact ⟨sj,sub,fun x hx => Nat.le_of_eq (dj x hx).symm⟩
  obtain ⟨R,M,r,rk,len,keep⟩ := thinList rfl (by omega) hc big hd ng s u deg own
    pins budget small vol cap ok
  obtain ⟨H,h,hr,kh⟩ := finish hc hd ng u deg r rk budget order par
  obtain ⟨J,hj,eq⟩ := cover H h (fun i hi => (hr i hi).trans (r.2.1 i hi)) kh
  have mem : J ∈ M := keep J hj ⟨(ok _ hj).1,fun x hx y hy => hr x hx ((eq x hx y).mpr hy),
    (ok _ hj).2.2⟩
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ (List.length_pos_of_mem mem)) len

end E552.Counting
#print axioms E552.Counting.thinList
#print axioms E552.Counting.supply
