import Erdos778.FastExec
import Erdos778.Ten

/-! The 02 opening. Only this Boolean evaluation needs native_decide. -/
namespace Erdos778
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def witness02 : ByteArray := (include_str "K10/k02.txt").toUTF8

theorem accepted02 :
    Exec.verifyOpening Bits.fours Bits.fiveMasks witness02 (1 ||| (1 <<< 1)) 32 = true := by
  native_decide

#print axioms accepted02
end Erdos778
