import FiniteFiles

/- Untrusted BFS. Queue entries share their reverse path tails. A cap
on unique states applies to the full initial frontier too. -/
namespace F0029.Finite
open Machine TypedTLA Pipeline

inductive Proposal where
  | unsupported (why : String)
  | inconclusive (why : String)
  | found (evidence : Payload)

def bounded (c : Checked g name) (limit : Nat) : Except String Payload := do
  if c.load != .ready then throw s!"load: {repr c.load}"
  let (starts,false) := c.model.evA (fun _ => none) c.model.init | throw "initialization fault"
  if starts.isEmpty then throw "no initial state"
  let mut seen : Std.TreeSet Val compare := {}
  let mut queue : Array (Val × List Val) := #[]
  for v in starts do
    unless seen.contains v do
      if seen.size >= limit then throw s!"initial frontier exceeds {limit} states"
      seen := seen.insert v
      queue := queue.push (v,[])
  for i in [:limit] do
    let some (v,tail) := queue[i]? | break
    if let some f := diagnose c v then return .failure f (← (v :: tail).mapM encode)
    let (vs,false) := c.model.evA (Model.env v) c.model.next | throw "unclassified step fault"
    for w in vs do
      unless seen.contains w do
        if seen.size >= limit then throw s!"more than {limit} states"
        seen := seen.insert w
        queue := queue.push (w,v :: tail)
  return .closure (← seen.toList.mapM encode)

def propose (g : _root_.Surface.Graph) (name : String) (limit : Nat) : Proposal := Id.run do
  if !g.models.contains name then return .unsupported s!"unknown model {name}"
  if g.files.isEmpty || g.files.length > 2 then return .unsupported "unit count"
  let some header := Frame.selectInput g name | return .unsupported "model frame or policy"
  if let .error why := resolveInput g name header then return .unsupported (reprStr why)
  let some s := readSource g name | return .unsupported "unresolved property or assumption"
  let some evidence := derive s | return .unsupported "typing of a resolved declaration or request"
  let c : Checked g name := ⟨s,evidence⟩
  match bounded c limit with
  | .error why => return .inconclusive why
  | .ok payload => return .found payload

open Lean in
def generate : IO Unit := do
  let (raw,g,name) ← input
  let some limit := (← IO.FS.readFile "limit").trimAscii.toString.toNat?
    | throw (IO.userError "invalid state limit")
  let status ← match propose g name limit with
    | .unsupported why => pure (Json.mkObj [("outcome",.str "unsupported"),("reason",.str why)])
    | .inconclusive why => pure (Json.mkObj [("outcome",.str "inconclusive"),("reason",.str why)])
    | .found evidence => do
      let artifact : Artifact := ⟨raw,name,evidence⟩
      IO.FS.writeFile "candidate.json" (toJson artifact).compress
      pure (Json.mkObj [("outcome",.str "candidate")])
  IO.FS.writeFile "proposal.json" status.compress

end F0029.Finite
