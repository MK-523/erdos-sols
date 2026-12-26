import BlockCut
import BlockMoment
import FastScale

namespace E552.FastBlock
open E552.Defect E552.Block

/-- A maximal choice of mutually permitted edges saturates nearly every
    vertex. Apply the second moment estimate outside the unsaturated set
    and the two-sided bound on forbidden incidences inside it. -/
theorem partial_factor {k g a m : Nat} {G R : Rows}
    (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ x, x<k^2 → (G x).length=g) (ga : g=k-a)
    (mp : 0<m) (large : 1000000*(a+m+1)*m^2 ≤ k)
    (sub : ∀ x, x<k^2 → R x ⊆ G x) (nd : ∀ x, x<k^2 → (R x).Nodup)
    (lo : ∀ x, x<k^2 → 8*(1000*m)*g ≤ 8*(1000*m)*(R x).length + g) :
    ∃ M : Rows, Simple (k^2) M ∧ (∀ x, x<k^2 → M x ⊆ R x) ∧
      (∀ x, x<k^2 → (M x).length ≤ m) ∧
      100*m*((List.range (k^2)).filter fun x => decide ((M x).length<m)).length ≤ k^2 := by
  obtain ⟨M,ok,mx⟩ := maximal s sub m
  refine ⟨M,ok.1,ok.2.1,ok.2.2,?_⟩
  let U := (List.range (k^2)).filter fun x => decide ((M x).length<m)
  have nu : U.Nodup := List.filter_sublist.nodup List.nodup_range
  have bu : Valid (k^2) U := fun _ h => List.mem_range.mp (List.mem_filter.mp h).1
  have low : ∀ x ∈ U, (M x).length < m := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have hn : U.length ≤ k^2 := Nat.le_trans List.filter_sublist.length_le
    (Nat.le_of_eq List.length_range)
  exact scale ga mp large hn (spread s u deg nu bu) (inside s deg sub nd lo ok mx nu bu low)

#print axioms partial_factor
end E552.FastBlock
