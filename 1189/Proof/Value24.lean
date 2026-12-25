import Upper24
import LiftSeven
namespace E1189

theorem m24 : leastModulus 24 = 60 :=
  le_antisymm upper24 (HighLow.lower24 (by decide) (exact_minimum 24 (by decide)).1)

#print axioms m24
end E1189
