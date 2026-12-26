import General11Rows
import Sharp11Pair
import Unrestricted

namespace Square.General
open E552 E552.Gap E552.Unrestricted Square.Critical
variable {K : Type} [CharTwoField K] {q c k n : Nat}

/-- The incidence construction implies the negation of the original
two-colour Ramsey forcing assertion, at each consecutive order. -/
theorem consecutive (e : Elements K q) (cp : 0<c) (room : 2*c≤q)
    (lo : q*(q-2*c)+(2*c-1)≤n+(q-2*c))
    (hi : n+(q-2*c)≤q*(q-2*c)+(q+2*c-2)) :
    ¬ Forces (n+(q-2*c)) n := by
  obtain ⟨G,s,u,r⟩ := regular e cp room lo hi
  intro forced
  exact forces_iff.mp forced ((host_iff n (q-2*c)).mp
    ⟨G,s,u,fun i hi => Nat.le_of_eq (r i hi).symm⟩)

theorem exact_square (cp : 0<c) (L : Nat) :
    ∃ k, L<k ∧ c<k ∧ Ordered (k+c) (k^2) (k-c) ((c-1)^2*(k-c+2)) ∧
      Reg.RegularHost (k^2) (k-c) ∧ ¬ Forces (k^2) (k^2-(k-c)) := by
  let r := L+c^2+2*c+1
  let Q := 2^(2^r)
  have big : L+c^2+2*c+1<Q :=
    Nat.lt_trans (Nat.lt_two_pow_self (n:=r)) Nat.lt_two_pow_self
  obtain ⟨K,F,⟨e⟩⟩ := E552.Gap.tower r
  letI : CharTwoField K := F
  let k := Q-c
  have kc : c<k := by unfold k; omega
  have ex : Ordered (k+c) (k^2) (k-c) ((c-1)^2*(k-c+2)) := by
    unfold k
    rw [Nat.sub_add_cancel (show c≤Q by omega),Nat.sub_sub,←Nat.two_mul]
    exact square e cp (show c^2+1≤Q by omega)
  refine ⟨k,by unfold k; omega,kc,ex,ex.regular,?_⟩
  have le : k-c≤k^2 := Nat.le_trans (Nat.sub_le _ _) (Nat.le_self_pow (by decide) k)
  obtain ⟨G,s,u,reg⟩ := ex.regular
  have host : Host (k^2) (k-c) := ⟨G,s,u,fun i hi => Nat.le_of_eq (reg i hi).symm⟩
  have iff' := host_iff (k^2-(k-c)) (k-c)
  rw [Nat.sub_add_cancel le] at iff'
  exact fun h => forces_iff.mp h (iff'.mp host)

/-- Exact upper examples with an upper coefficient at most one. -/
theorem sharp_examples (m c L : Nat) (mp : 0<m) (hc : 2048≤c) (prec : (48*m)^2≤2*c+1) :
    ∃ k, L<k ∧ c<k ∧ 512*(2*c+1)^6 ≤ k ∧ k+c≤(k-c-2)^2 ∧
      Ordered (k+c) (k^2) (k-c) ((c-1)^2*(k-c+2)) ∧
      ((c-1)^2*(k-c+2) ≤ c^2*(k+c+1)) ∧
      E552.Reg.RegularHost (k^2) (k-c) ∧
      (∀ q F, q≤(k-c-2)^2 → Ordered q (k^2) (k-c) F →
        (m-1)*(c^2*(k+c+1)) ≤ m*F) := by
  obtain ⟨k,large,kc,ex,host,_⟩ := exact_square (c:=c) (by omega) (L+512*(2*c+1)^6+4*c+10)
  have ub : (c-1)^2*(k-c+2) ≤ c^2*(k+c+1) :=
    Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.sub_le _ _) 2) (by omega)
  have top : k+c≤(k-c-2)^2 := by
    have le := Nat.mul_le_mul_right (k-c-2) (show 3≤k-c-2 by omega)
    rw [Nat.pow_two]
    omega
  refine ⟨k,by omega,kc,by omega,top,ex,ub,host,?_⟩
  intro q D hi g
  obtain ⟨_,_,_,P,Q,G,p,pa,pb,ip,iq,s,_,deg,_,eq⟩ := g
  rw [←eq]
  exact Geom.asym_lower p pa pb P Q ip iq s deg hc (by omega) (by omega) hi mp prec


end Square.General
#print axioms Square.General.consecutive
#print axioms Square.General.exact_square
#print axioms Square.General.sharp_examples
