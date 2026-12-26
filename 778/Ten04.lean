import Erdos778.FastExec
import Erdos778.Ten

/-! The 04 opening. Only this Boolean evaluation needs native_decide. -/
namespace Erdos778
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def witness04 : ByteArray := (include_str "K10/k04.txt").toUTF8

theorem accepted04 :
    Exec.verifyOpening Bits.fours Bits.fiveMasks witness04 (1 ||| (1 <<< 6)) 32 = true := by
  native_decide

#print axioms accepted04
end Erdos778
