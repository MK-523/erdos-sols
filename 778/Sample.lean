import Erdos778.Replay

/-! Check a short prefix against the full table, for early diagnostics. -/
open Erdos778.Replay

def mainSample : IO Unit := do
  let t₀ ← IO.monoMsNow
  let t := parseRows 9 (include_str "Weak/k9.txt")
  let t₁ ← IO.monoMsNow
  IO.println s!"Parsed {t.size} positions in {t₁ - t₀} ms"
  let mut i := 0
  for a in parseRows 9 (include_str "Weak/sample.txt") do
    if !checkRow t a then throw (IO.userError s!"Failed on row {i}")
    i := i + 1
  let t₂ ← IO.monoMsNow
  IO.println s!"Checked {i} rows in {t₂ - t₁} ms"

#eval mainSample
