import UpperLast
import HighLow

namespace E1189

theorem m15 : leastModulus 15 = 45 :=
  le_antisymm upper15 (HighLow.lower15 (exact_minimum 15 (by decide)).1)

theorem m16 : leastModulus 16 = 48 :=
  le_antisymm upper16 (HighLow.lower16 (exact_minimum 16 (by decide)).1)

#print axioms m15
#print axioms m16
end E1189
