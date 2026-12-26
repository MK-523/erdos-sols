import Tune11
import Cover11

namespace E552.Counting
open E552.Defect E552.Network E552.Reserve E552.Thin E552.Reg

/-- One sparse graph of required edges forces the profile simultaneously
for every regular factor of G containing those edges. -/
theorem profilePins {G : Rows} {k c b B t : Nat}
    (sg : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ x, x<k^2 → (G x).length=k-b)
    (cl : Frame.Classes (k^2) (k-b) (2*(b-B)) G)
    (Bb : B<b) (bc : b<c) (pre : 418*b^2 ≤ k)
    (big : (pace b * pace b)^2 ≤ k)
    (hc : (pace b*c)^2 ≤ k) (ht : (pace b*t)^2 ≤ k) :
    ∃ K : Rows, ∃ z, Reg.Sub (k^2) G K 0 ∧ (∀ x, x<k^2 → (K x).length ≤ z) ∧
      Reg.strong_threshold (c+z) < k ∧ ∀ H, Cover.Valid (k^2) (k-c) H →
      Cover.Sub (k^2) H G → Cover.Sub (k^2) K H → Reserve.Profile k c B b t H := by
  obtain ⟨C,F,W,nc,lc,lf,vl,dis,_,err,few⟩ := Frame.full_coverage cl (by omega) pre
  obtain ⟨q,m,r,s,hq,even,kr,many,order,sz,width,kt⟩ :=
    parameters_growing b c t k big hc ht
  obtain ⟨f,bound,mark⟩ := reserve sg deg (Nat.sub_le k b) hq even kr many
  let K := cage G f
  have sk := cage_simple sg f
  refine ⟨K,2*(2*r+s),⟨sk,fun _ _ => List.filter_sublist.subset,fun _ _ => Nat.zero_le _⟩,
    bound,sz,?_⟩
  rintro H ⟨sh,uh,reg⟩ sub stay
  have held : ∀ x, x<k^2 → fewWalks (k^2) t H x ⊆
      Pres.Minus G H x ++ fewWalks (k^2) (4*q*s) G x := by
    intro x xb y hy
    obtain ⟨yb,small⟩ := mem_fewWalks.mp hy
    apply List.mem_append.mpr
    by_cases xy : y ∈ G x
    · refine .inl (Pres.minus_mem.mpr ⟨xy,fun h => ?_⟩)
      have lo := adjacent sh xb h
      rw [reg x xb] at lo
      omega
    refine .inr (mem_fewWalks.mpr ⟨yb,Nat.le_of_not_gt fun h => ?_⟩)
    have a := mark x xb y yb (by rw [ends_size sg u xb yb xy]; omega)
    let Z := (ends G x y).filter fun z => f (mid G x z,z)
    have size : s < Z.length := a
    have keep (z) (hz : z ∈ Z) : mid G x z ∈ H z := by
      obtain ⟨mem,hf⟩ := List.mem_filter.mp hz
      obtain ⟨zy,_,mz⟩ := arc_info mem
      exact stay z (sg.bound y yb z zy) (mem_cage.mpr ⟨mz,.inr hf⟩)
    have nd : Z.Nodup := List.filter_sublist.nodup (List.filter_sublist.nodup (sg.nodup y yb))
    have lim := internal_bound sg u xb yb xy nd List.filter_sublist.subset sh keep
    have len (z) (hz : z<k^2) : (Pres.Minus G H z).length = c-b := by
      have v := (Pres.minus sg sh sub).2 z hz
      rw [reg z hz,deg z hz] at v
      omega
    rw [len x xb,len y yb] at lim
    omega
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
  refine ⟨sh,uh,reg,fun _ hx => many_zero sg u deg sh sub reg eq hx,?_,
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

#print axioms profilePins
end E552.Counting
