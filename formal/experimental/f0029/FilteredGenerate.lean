import FiniteFiles
import ModelConstraints

/- Untrusted, capped BFS over admitted states only. Every raw successor
still incurs the excluded-state and fault checks of stepOkB. -/
namespace F0029.Finite.Filtered
open Machine Pipeline TypedTLA

def boundedFiltered (c : Constrained g name) (limit : Nat) : Except String Payload := do
  unless ready c.base do throw "load or initialization failed"
  let m := c.model
  let mut seen : Std.TreeSet Val compare := {}
  let mut queue : Array (Val × List Val) := #[]
  for v in (m.evA (fun _ => none) m.init).1 do
    let some admitted := m.stateIn v | throw "initial constraint fault"
    unless admitted do continue
    unless seen.contains v do
      if seen.size >= limit then throw s!"initial frontier exceeds {limit} states"
      seen := seen.insert v
      queue := queue.push (v,[])
  if queue.isEmpty then throw "no admitted initial state"
  unless checkGlobalC m (Tree.ofList seen.toList) do
    throw "invalid initial constraint or excluded initial invariant"
  for i in [:limit] do
    let some (v,tail) := queue[i]? | break
    if let some f := diagnose c.base v then return .failure f (← (v :: tail).mapM encode)
    let (vs,false) := m.evA (Model.env v) m.next | throw "unclassified step fault"
    for w in vs do
      unless stepOkB m v w do throw "constraint fault or failed invariant on excluded successor"
      if m.inModel v w == some true && !seen.contains w then
        if seen.size >= limit then throw s!"more than {limit} states"
        seen := seen.insert w
        queue := queue.push (w,v :: tail)
  return .closure (← seen.toList.mapM encode)

open Lean in
#eval show IO Unit from do
  let (raw,g,name) ← input
  let some limit := (← IO.FS.readFile "limit").trimAscii.toString.toNat?
    | throw (IO.userError "invalid state limit")
  let write := fun tag why => IO.FS.writeFile "proposal.json"
    (Json.mkObj [("outcome",.str tag),("reason",.str why)]).compress
  let some c := produceConstrained g name
    | return ← write "unsupported" "expected a final nonempty list of resolved state constraints on an inline model"
  match boundedFiltered c limit with
  | .error why => write "inconclusive" why
  | .ok payload =>
    IO.FS.writeFile "candidate.json" (toJson (⟨raw,name,payload⟩ : Artifact)).compress
    IO.FS.writeFile "proposal.json" (Json.mkObj [("outcome",.str "candidate")]).compress

end F0029.Finite.Filtered
