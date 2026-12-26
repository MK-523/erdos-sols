import Erdos778.FastExec
import Erdos778.Ten

/-! This timed sample is for performance diagnostics. It makes no theorem claim. -/
open Erdos778

def main : IO Unit := do
  let a ← IO.FS.readBinFile "K10/k45.txt"
  let mut tested := 0
  let t ← IO.monoMsNow
  for i in [0:Exec.count a:120] do
    if !Exec.verifyRow Bits.fours Bits.fiveMasks a i then
      throw (IO.userError s!"Failed on row {i}")
    tested := tested + 1
  let elapsed := (← IO.monoMsNow) - t
  IO.println s!"Checked {tested} of {Exec.count a} positions in {elapsed} ms"
  IO.println s!"Projected seconds for a full table: {elapsed * Exec.count a / tested / 1000}"
