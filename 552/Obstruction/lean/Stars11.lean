import Star11Rows
import Ramsey11

namespace Square.Star
open E552 E552.Gap E552.Unrestricted Square.Critical
variable {K : Type} [CharTwoField K] {q c k n d N : Nat}

theorem no_forcing (g : Reg.RegularHost (n+d) d) : ¬ Forces (n+d) n := by
  obtain ⟨G,s,u,r⟩ := g
  intro forced
  exact forces_iff.mp forced ((host_iff n d).mp
    ⟨G,s,u,fun i hi => Nat.le_of_eq (r i hi).symm⟩)

theorem interval_ramsey (e : Elements K q) (cp : 0<c) (room : 2*c+4≤q)
    (lo : q*(q-2*c)+(2*c-1)≤n+(q-2*c))
    (hi : n+(q-2*c)≤q*(q-2*c)+(2*q-2)) :
    ¬ Forces (n+(q-2*c)) n :=
  no_forcing (regular e cp room lo hi)

theorem all_losses (c L : Nat) (cp : 0<c) :
    ∃ k, L<k ∧ c<k ∧
      (∃ F, Ordered (k+c) (k^2+(k-c)) (k-c) F) ∧
      Reg.RegularHost (k^2+(k-c)) (k-c) ∧ ¬ Forces (k^2+(k-c)) (k^2) := by
  obtain ⟨k,large,kc,F,h⟩ := unbounded L cp
  exact ⟨k,large,kc,⟨F,h⟩,h.regular,no_forcing h.regular⟩

end Square.Star
#print axioms Square.Star.interval_ramsey
#print axioms Square.Star.all_losses
