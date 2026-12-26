import Erdos778.Low
import Erdos778.Choice

namespace Erdos778.Low
open Finset

theorem accepted : incidence = true := by native_decide
#print axioms accepted
#print axioms block
#print axioms floor
#print axioms must_four
#print axioms Choice.must_five
#print axioms Choice.high

end Erdos778.Low
