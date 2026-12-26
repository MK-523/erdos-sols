import Bound83
import Cycles
import Bridge
import Refine

/-! The upper bound for 83 leaves via cycle counts and traces modulo 61. -/
namespace E552
open PowerTrace

theorem noRegular93 : NoRegular93 := by
  rintro ⟨G,g,u,reg⟩
  have h : Valid93 G := ⟨g,u,reg⟩
  obtain ⟨a,ν,v,c⟩ := decompose93 h
  apply (c.dataCoarse h).obstruction
  intro div
  obtain ⟨w,s,D,π,f⟩ := refine93 h c (c.waves h) (c.countsCoarse h) div
  refine ⟨w,fun i => (s i).length,D,π,f.part.nd,f.part.totalSize,
    quotientRows h f.part f.counts,?_,f.fold,f.div⟩
  intro i hi j hj
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil (s i) (f.part.nonempty i hi)
  have sq := quotientSquare h f.part f.counts i hi x hx j hj
  have missing := f.missing i hi x hx j hj
  dsimp only
  by_cases e : i = j
  · rw [if_pos e] at sq missing ⊢
    omega
  · rw [if_neg e] at sq missing ⊢
    omega

theorem exact83 : RamseyEq 83 93 := reduce83.mpr noRegular93

end E552

#print axioms E552.noRegular93
#print axioms E552.exact83

