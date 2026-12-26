import Supply11
import WindowPins11

namespace E552.Counting
open E552.Reserve

/-- The extra hypotheses beyond the projection scale allow pinning a
common set of middle edges throughout the counting argument. -/
def floorK (b c t : Nat) :=
  418*b^2 + (pace b * pace b)^2 + (pace b*c)^2 + (pace b*t)^2 +
    100*c*c*c + (32*c*c)^2 + c + 1

def Within (k c B b t : Nat) (G H : Rows) :=
  Profile k c B b t H ∧ Cover.Sub (k^2) H G

variable {k c b B t m : Nat} {G : Rows} {L : List Rows}

theorem band (sg : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ x, x<k^2 → (G x).length=k-b)
    (cl : Frame.Classes (k^2) (k-b) (2*(b-B)) G)
    (Bb : B<b) (room : 2*m+b+2≤c) (large : floorK b c t ≤ k) (par : k^2*(k-c)%2=0)
    (good : ∀ J ∈ L, Cover.Valid (k^2) (k-c) J ∧ Cover.Sub (k^2) J G)
    (cover : ∀ H, Within k c B b t G H → ∃ J ∈ L, Cover.Same (k^2) H J) :
    k^(m*k^2) ≤ (32*c*c*c)^(m*k^2)*L.length := by
  unfold floorK at large
  obtain ⟨K,z,pins,budget,order,profile⟩ := profilePins (t:=t) (c:=c)
    sg u deg cl Bb (by omega) (by omega) (by omega) (by omega) (by omega)
  exact supply (by omega) (by omega) (show k=k-c+c by omega) (by omega) sg u deg
    pins budget (modest order (by omega)) order par (by omega) good
    (fun H v sub kh => cover H ⟨profile H v sub kh,sub⟩)

theorem types (sg : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ x, x<k^2 → (G x).length=k-b)
    (cl : Frame.Classes (k^2) (k-b) (2*(b-B)) G)
    (Bb : B<b) (room : 2*m+b+2≤c) (large : floorK b c t ≤ k) (par : k^2*(k-c)%2=0)
    (mp : 3≤m) (big : (32*c*c*c)^m≤k)
    (cover : Cover.Covers (k^2) (Within k c B b t G) L) :
    k^((m-3)*k^2) ≤ L.length := by
  obtain ⟨S,len,ok,full⟩ := Cover.expandIf G (k-c) cover
  have bound := band sg u deg cl Bb room large par ok
    (fun H h => full H ⟨h.1.1,h.1.2.1,h.1.2.2.1⟩ h.2 h)
  exact power rfl (by unfold floorK at large; omega) big mp
    (Nat.le_trans bound (Nat.mul_le_mul_left _ len))

end E552.Counting
#print axioms E552.Counting.band
#print axioms E552.Counting.types
