import FinishGap
import Upper17
namespace E1189
theorem m17 : leastModulus 17 = 56 :=
  le_antisymm upper17 (HighLow.lower17 (by decide) (exact_minimum 17 (by decide)).1)
#print axioms m17
end E1189
