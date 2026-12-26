import Profile11
import Remainder11
import Net11Equiv

namespace E552.Reserve
open E552.Defect E552.Network E552.Reg E552.Unrestricted

variable {k c b B t : Nat} {G H : Rows}

theorem tune (h : Frame.Host k b (2*(b-B))) (Bb : B<b) (bc : b<c)
    (pre : 418*b^2 ≤ k) (par : k^2*(k-c)%2=0)
    (big : (pace b * pace b)^2 ≤ k)
    (hc : (pace b*c)^2 ≤ k) (ht : (pace b*t)^2 ≤ k) :
    Tuned k c B b t := by
  obtain ⟨G,sg,u,deg,cl⟩ := h
  obtain ⟨C,F,W,nc,lc,lf,vl,dis,_,err,few⟩ := Frame.full_coverage cl (by omega) pre
  obtain ⟨q,m,r,s,hq,even,kr,many,order,sz,width,kt⟩ :=
    parameters_growing b c t k big hc ht
  obtain ⟨H,sh,uh,sub,reg,held⟩ := preserve sg u deg bc par hq even kr many sz width kt
  have eq : k-b=k-c+(c-b) := by omega
  have lim (x) (hx : x<k^2) : (fewWalks (k^2) t H x).length ≤
      c-b+(fewWalks (k^2) (4*q*s) G x).length := by
    have len : (Pres.Minus G H x).length=c-b := by
      have l := (Pres.minus sg sh sub).2 x hx
      rw [deg _ hx,reg _ hx] at l
      omega
    have n : (fewWalks (k^2) t H x).Nodup := List.filter_sublist.nodup List.nodup_range
    have cut := n.length_le_of_subset (held x hx)
    rwa [List.length_append,len] at cut
  refine ⟨H,sh,uh,reg,fun _ hx => many_zero sg u deg sh sub reg eq hx,?_,
    C,F,W,nc,lc,lf,?_,dis,err,few,?_⟩
  · intro x hx
    have := few_walks_cap sg u deg hx order
    have := lim x hx
    omega
  · refine ⟨vl.1,?_,vl.2.2⟩
    intro i hi
    obtain ⟨nd,bd,sz',gap⟩ := vl.2.1 i hi
    refine ⟨nd,bd,sz',?_⟩
    intro a ha y hy ne
    refine ⟨ne,?_⟩
    rintro ⟨z,hz,hz'⟩
    exact (gap a ha y hy ne).2 ⟨z,sub a (bd a ha) hz,sub y (bd y hy) hz'⟩
  · intro x xb full
    obtain ⟨L,nd,bd,used,meet⟩ := Frame.remainder sg xb vl full
    rw [lc] at used meet
    exact Nat.le_trans (lim x xb) (Nat.add_le_add_left
      (quota sg u deg xb order (Nat.le_of_lt Bb) nd bd used meet) _)

#print axioms tune
end E552.Reserve
