import NetBound11
import BallPack11
import Counter11
import Trim11

namespace E552.Ball
open E552.Counting E552.Reg E552.Robust

def Far (k c a : Nat) (H : Rows) :=
  ∀ T : Rows, Simple (k^2) T → UniqueCommon (k^2) T →
    (∀ i, i<k^2 → k-a ≤ (T i).length) → c*k^2 ≤ 7*edits (k^2) H T

/-- A polynomial threshold in a and t. -/
def threshold (a t : Nat) :=
  let b := 20*a+41
  let c := 26*a+47
  floorK b c t + (32*c*c*c)^5 * 2^76 + 418*c^2

def Collection (k a t : Nat) :=
  let b := 20*a+41
  let c := 26*a+47
  ∃ (G : Rows) (F : Nat → Rows),
    Cover.Valid (k^2) (k-b) G ∧
    (∀ i, i<k^(a*k^2) → Within k c 5 b t G (F i) ∧
      Frame.Classes (k^2) (k-c) (2*(c-(6*a+11))) (F i) ∧ Far k c a (F i)) ∧
    ∀ i j, i<j → j<k^(a*k^2) → ¬ Close (k^2) (a*k^2) (F j) (F i)

theorem collection {k a t : Nat} (ap : 1≤a) (large : threshold a t ≤ k)
    (host : Frame.Host k (20*a+41) (2*((20*a+41)-5))) :
    Collection k a t := by
  let b := 20*a+41
  let c := 26*a+47
  change floorK b c t + (32*c*c*c)^5*2^76+418*c^2 ≤ k at large
  obtain ⟨G,s,u,deg,cl⟩ := host
  have bb : 5<b := by unfold b; omega
  have bc : b<c := by unfold b c; omega
  have par : k^2*(k-c)%2=0 := by
    rw [show c=2*(13*a+23)+1 by unfold c; omega]
    exact odd_loss_parity _ _
  have enough (L : List Rows) (h : Net (k^2) (a*k^2) (Within k c 5 b t G) L) :
      k^(a*k^2) ≤ L.length := by
    have bd := boundMany (m:=3*a+2) (v:=a) (b:=b) s u deg cl bb
      (by unfold b c; omega) (by omega) par (by omega) (cost ap rfl (by omega)) h
    rwa [show 3*a+2-a-2-a=a by omega] at bd
  obtain ⟨F,good,apart⟩ := pack enough
  refine ⟨G,F,⟨s,u,deg⟩,?_,apart⟩
  intro i hi
  have ok := good i hi
  have lines := trim ok.1 bb bc
  rw [show 5+(c-b)=6*a+11 by unfold c b; omega] at lines
  refine ⟨ok,lines,?_⟩
  intro T st ut low
  exact linear (B:=6*a+11) (c:=c) ok.1.1 ok.1.2.1 ok.1.2.2.1 lines
    (by omega) (by unfold c; omega) st ut low

/-- Unconditional examples, with no bounded-saving hypothesis. The gap
ends at k+b-5 where b is the smaller, initial loss. -/
theorem examples (a t W L : Nat) (ap : 1≤a) :
    ∃ k, L<k ∧ threshold a t ≤ k ∧
      (∀ x, k-W≤x → x≤k+20*a+36 → ¬Gap.IsPrimePower x) ∧ Collection k a t := by
  let b := 20*a+41
  obtain ⟨r,d,_,_,all⟩ := simultaneous (L+threshold a t) W b
  obtain ⟨large,_,gap,G,s,u,deg,cl,_⟩ := all 0 b (by unfold b; omega) (Nat.le_refl _)
  refine ⟨2^(2^(r+d*0))-b+4,by omega,by omega,?_,collection ap (by omega) ⟨G,s,u,deg,cl⟩⟩
  intro x lo hi
  exact gap x lo (by unfold b at *; omega)

end E552.Ball
#print axioms E552.Ball.collection
#print axioms E552.Ball.examples
