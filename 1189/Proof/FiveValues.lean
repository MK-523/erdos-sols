import Fibres
import Wins
import Upper18
import FinishGap

/-! Exhaustive deletion certificates for five more sharp cases. -/
namespace E1189
open FiveWays

theorem m18 : leastModulus 18 = 56 :=
  le_antisymm upper18 (HighLow.lower17 (by decide) (exact_minimum 18 (by decide)).1)
#print axioms m18

set_option maxRecDepth 65000
set_option maxHeartbeats 100000000

theorem m19 : leastModulus 19 = 56 := by
  have hs := verified (N:=_) (by decide +kernel) (by unfold Valid; decide +kernel)
    win19 (by decide +kernel)
  have hm : 56 ∈ Largest 19 := ⟨_,hs,by decide +kernel,by decide +kernel⟩
  exact le_antisymm ((exact_minimum 19 (by decide)).2 hm)
    (HighLow.lower17 (by decide) (exact_minimum 19 (by decide)).1)
#print axioms m19

theorem m20 : leastModulus 20 = 56 := by
  have hs := verified (N:=_) (by decide +kernel) (by unfold Valid; decide +kernel)
    win20 (by decide +kernel)
  have hm : 56 ∈ Largest 20 := ⟨_,hs,by decide +kernel,by decide +kernel⟩
  exact le_antisymm ((exact_minimum 20 (by decide)).2 hm)
    (HighLow.lower17 (by decide) (exact_minimum 20 (by decide)).1)
#print axioms m20

theorem m21 : leastModulus 21 = 56 := by
  have hs := verified (N:=_) (by decide +kernel) (by unfold Valid; decide +kernel)
    win21 (by decide +kernel)
  have hm : 56 ∈ Largest 21 := ⟨_,hs,by decide +kernel,by decide +kernel⟩
  exact le_antisymm ((exact_minimum 21 (by decide)).2 hm)
    (HighLow.lower17 (by decide) (exact_minimum 21 (by decide)).1)
#print axioms m21

theorem m22 : leastModulus 22 = 56 := by
  have hs := verified (N:=_) (by decide +kernel) (by unfold Valid; decide +kernel)
    win22 (by decide +kernel)
  have hm : 56 ∈ Largest 22 := ⟨_,hs,by decide +kernel,by decide +kernel⟩
  exact le_antisymm ((exact_minimum 22 (by decide)).2 hm)
    (HighLow.lower17 (by decide) (exact_minimum 22 (by decide)).1)
#print axioms m22

theorem m23 : leastModulus 23 = 56 := by
  have hs := verified (N:=_) (by decide +kernel) (by unfold Valid; decide +kernel)
    win23 (by decide +kernel)
  have hm : 56 ∈ Largest 23 := ⟨_,hs,by decide +kernel,by decide +kernel⟩
  exact le_antisymm ((exact_minimum 23 (by decide)).2 hm)
    (HighLow.lower17 (by decide) (exact_minimum 23 (by decide)).1)
#print axioms m23

end E1189
