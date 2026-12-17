import Pipeline.Surface.Tr.Census

open Pipeline.Surface

def main (args : List String) : IO UInt32 := do
  let [corpus, fixture] := args | throw <| IO.userError "expected corpus and fixture graphs"
  let rc ← Tr.trcensus corpus
  if rc != 0 then return rc
  let g ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile fixture) >>= _root_.Surface.decodeGraph)
  for (m, expected) in [("plain", some []), ("translated", some [false, true]),
                         ("broken", none), ("partial", none)] do
    let st ← IO.ofExcept (Front.run g m)
    match Tr.trModel st, expected with
    | .ok t, some strengths =>
      unless t.M.fairness.map (·.strong) == strengths do
        throw <| IO.userError s!"{m}: incorrect fairness"
    | .error e, none =>
      unless e == "translator: the model's fairness is not modelled (translator: not yet this quantifier)" do
        throw <| IO.userError s!"{m}: unexpected refusal {e}"
      IO.println s!"{m}: {e}"
    | .ok t, none =>
      throw <| IO.userError s!"{m}: accepted with {t.M.fairness.length} fairness entries"
    | .error e, some _ => throw <| IO.userError s!"{m}: {e}"
  return 0
