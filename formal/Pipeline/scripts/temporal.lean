import Pipeline.Surface.Tr.Reading
import Pipeline.Surface.Cli

/-! From formal/Pipeline, export scripts/temporal.spock with surface_ast_dump,
then run lake env lean --run scripts/temporal.lean GRAPH.json. -/

open Pipeline.Surface
open Lean (Json)

private def checkModel (fe : Frontend) (name : String) (ok : Bool)
    (expected : List (String × String)) (why : Option String := none)
    (verdict : String := "safe") : IO Unit := do
  let safety := verdictLine fe name
  unless (safety.getObjValAs? String "verdict").toOption == some verdict do
    throw <| IO.userError s!"{name}: expected {verdict}: {safety}"
  let (line, passed) := propsLine fe name
  let report ← IO.ofExcept (Json.parse line)
  IO.println line
  unless checkElabProps fe name == ok && passed == ok &&
      (report.getObjValAs? Bool "ok").toOption == some ok do
    throw <| IO.userError s!"{name}: expected aggregate success = {ok}"
  let props ← IO.ofExcept (report.getObjValAs? (Array Json) "properties")
  let got ← props.toList.mapM fun p => do
    let n ← IO.ofExcept (p.getObjValAs? String "property")
    let v ← IO.ofExcept (p.getObjValAs? String "verdict")
    pure (n, v)
  unless got == expected && (report.getObjValAs? String "why").toOption == why do
    throw <| IO.userError s!"{name}: expected {expected}, reason {why}"

private def checkRejected (fe : Frontend) (name : String) : IO Unit := do
  let reason := "translator: the model's fairness is not modelled (translator: fairness: not a list of fairness conditions)"
  let (line, passed) := propsLine fe name
  let report ← IO.ofExcept (Json.parse line)
  unless !passed && !checkElabProps fe name &&
      (report.getObjValAs? String "rejected").toOption == some reason &&
      ((verdictLine fe name).getObjValAs? String "rejected").toOption == some reason do
    throw <| IO.userError s!"{name}: expected refusal of both safety and temporal verdicts: {line}"

def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "expected a source graph"
  let fe := Tr.Frontend.ofJson (← IO.FS.readFile path)
  let holds := ("stays_off", "holds")
  checkModel fe "supported" true [holds]
  checkModel fe "mixed" false [holds,
    ("can_stay", "not modelled: translator: the temporal operator potentially_always")]
  checkRejected fe "ignored"
  checkModel fe "unclosed" false [("stays_off", "not shown"), ("turns_on", "not shown")]
    (some "machine closure not shown")
  checkModel fe "unproved" false [("turns_on", "not shown")]
  checkModel fe "safety" true []
  checkRejected fe "fairness_only"
  checkModel fe "refuted" false [holds] (some "safety not shown") "unsafe"
