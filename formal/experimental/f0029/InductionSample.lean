import InductionBase

/- Optional regression data in column order. Only signed integers and
paths through nullary sums are accepted. No source text enters Lean syntax. -/
namespace F0029.Induction.Run
open Machine TypedTLA Pipeline
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000
set_option Elab.async false

open Lean in
private def sampleCell (j : Json) : Except String Val := do
  if let .ok i := fromJson? (α := Int) j then return .int i
  let path : List Bool ← fromJson? j
  return path.foldr (fun right v => if right then .inr v else .inl v) (.bool false)

open Lean in
private def sampleRow (j : Json) : Except String String := do
  let entries : List Json ← fromJson? j
  let values ← entries.mapM sampleCell
  return Columns.tuple (← values.mapM Columns.literal)

open Lean in
private def sampleFile : IO Json := do
  IO.ofExcept (Json.parse (← IO.FS.readFile "witness.json"))

elab "requests%" : term => do
  let names : List (String × String) ← Lean.ofExcept ((← sampleFile).getObjValAs? _ "requests")
  return Lean.toExpr names

def expectedRequests : List (String × String) := requests%

run_cmd do
  let input ← sampleFile
  let expected ← Lean.ofExcept (input.getObjVal? "start" >>= sampleRow)
  let after ← match input.getObjVal? "after" with
    | .error _ => pure "none"
    | .ok j => do pure ("some " ++ (← Lean.ofExcept (sampleRow j)))
  let rows ← Lean.ofExcept (input.getObjValAs? (List Lean.Json) "rows" >>= List.mapM sampleRow)
  Columns.elaborate [
    "def expectedStart : Row := " ++ expected,
    "def expectedNext : Option Row := " ++ after,
    "def samples : List Row := " ++ Columns.list rows]

theorem sample :
    checked.source.frame.header.invs.map Frame.Ref.key = expectedRequests ∧
    checked.source.initial = ([encode expectedStart],false) ∧
    expectedNext.all (fun x =>
      decide (checked.source.successors (encode expectedStart) = ([encode x],false))) = true := by
  decide +kernel

#print axioms sample
run_cmd audit ``sample
end F0029.Induction.Run
