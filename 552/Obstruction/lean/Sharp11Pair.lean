import Sharp11All
import Critical11Asym

namespace Square.Critical

/-- The leading coefficient is one. For each requested accuracy m and
every sufficiently large loss c, there are arbitrarily late roots at which
the lower bound applies and an incidence subgraph achieves the upper one.
The lower bound itself, in Geom.asym_lower, holds at every large root and
also allows edge insertions and arbitrary simple regular graphs. -/
theorem sharp (m c L : Nat) (mp : 0<m) (hc : 2048≤c) (prec : (48*m)^2≤2*c+1) :
    ∃ k, L<k ∧ c<k ∧ 512*(2*c+1)^6 ≤ k ∧ k+c≤(k-c-2)^2 ∧
      (∃ F, Ordered (k+c) (k^2) (k-c) F ∧
        m*F ≤ (m+1)*(c^2*(k+c+1))) ∧
      E552.Reg.RegularHost (k^2) (k-c) ∧
      (∀ q F, q≤(k-c-2)^2 → Ordered q (k^2) (k-c) F →
        (m-1)*(c^2*(k+c+1)) ≤ m*F) := by
  have mc : 2*m≤c := by
    have b := Nat.mul_le_mul_left (48*m) (show 1≤48*m by omega)
    rw [Nat.mul_one,←Nat.pow_two] at b
    omega
  obtain ⟨k,large,kc,F,ex,ub,host⟩ := asym_upper m c mp mc (L+512*(2*c+1)^6+4*c+10)
  have top : k+c≤(k-c-2)^2 := by
    have le := Nat.mul_le_mul_right (k-c-2) (show 3≤k-c-2 by omega)
    rw [Nat.pow_two]
    omega
  refine ⟨k,by omega,kc,by omega,top,⟨F,ex,ub⟩,host,?_⟩
  intro q D hi g
  obtain ⟨_,_,_,P,Q,G,p,pa,pb,ip,iq,s,_,deg,_,eq⟩ := g
  rw [←eq]
  exact Geom.asym_lower p pa pb P Q ip iq s deg hc (by omega) (by omega) hi mp prec

end Square.Critical
#print axioms Square.Critical.sharp
