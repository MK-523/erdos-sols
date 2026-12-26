import Exact83
import W98
import W102
import W582
import W584

namespace E552

theorem exact98 : RamseyEq 98 109 :=
  sandwich lower98 (parityUpper (d := 11) rfl (by decide) (by decide) (by decide))

theorem exact102 : RamseyEq 102 113 :=
  sandwich lower102 (parityUpper (d := 11) rfl (by decide) (by decide) (by decide))

theorem exact582 : RamseyEq 582 607 :=
  sandwich lower582 (parityUpper (d := 25) rfl (by decide) (by decide) (by decide))

theorem exact584 : RamseyEq 584 609 :=
  sandwich lower584 (parityUpper (d := 25) rfl (by decide) (by decide) (by decide))

end E552

#print axioms E552.exact83
#print axioms E552.exact98
#print axioms E552.exact102
#print axioms E552.exact582
#print axioms E552.exact584
