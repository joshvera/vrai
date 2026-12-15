import SpockIR.Json

/-! Print the *decoded* program as a closed Lean term. Decoding is outside the proof. -/

def main : IO Unit := do
  let raw ← (← IO.getStdin).readToEnd
  match Lean.Json.parse raw >>= SpockIR.decodeProgram with
  | .error e => throw (IO.userError e)
  | .ok p =>
    IO.println "import SpockIR.Syntax\nnamespace Certificate273"
    IO.println s!"def program : SpockIR.Program :=\n{repr p}"
    IO.println "end Certificate273"
