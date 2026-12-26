import Erdos778.FastExec
import Erdos778.Ten

/-! The 24 opening. Only this Boolean evaluation needs native_decide. -/
namespace Erdos778
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def witness24 : ByteArray := (include_str "K10/k24.txt").toUTF8

theorem accepted24 :
    Exec.verifyOpening Bits.fours Bits.fiveMasks witness24 (1 ||| (1 <<< 8)) 32 = true := by
  native_decide

#print axioms accepted24
end Erdos778
