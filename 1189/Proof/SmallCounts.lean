import Erdos1189

/-! Unrestricted exact counts and greatest reciprocal sums for the first
two admissible sizes. The bounds needed for these calculations have
already been proved by the private point argument. -/
namespace E1189

theorem sizeFive : numberOfSets 5 = 1 ∧ maxReciprocal 5 = 4/3 :=
  distribution5

set_option maxHeartbeats 120000000
set_option maxRecDepth 64000

theorem sizeSix : numberOfSets 6 = 4 ∧ maxReciprocal 6 = 17/12 := by
  change countAt 6 24 = 4 ∧ bestAt 6 24 = 17/12
  constructor <;> decide +kernel

#print axioms sizeFive
#print axioms sizeSix
end E1189

