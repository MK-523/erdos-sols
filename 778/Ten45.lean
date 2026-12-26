import Erdos778.FastExec
import Erdos778.Ten

/-! The 45 opening. Only this Boolean evaluation needs native_decide. -/
namespace Erdos778
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def witness45 : ByteArray := (include_str "K10/k45.txt").toUTF8

theorem accepted45 :
    Exec.verifyOpening Bits.fours Bits.fiveMasks witness45 (1 ||| (1 <<< 14)) 32 = true := by
  native_decide

#print axioms accepted45
end Erdos778
