import Pipeline.Surface.Tr.Model
import Pipeline.Constrained
import Surface.Json
import Specialization
import CallableControls

/-! Experimental #551 driver. Check each exported graph once. The current
translator receives the recording state. The pinned F0029 provider receives
only the parser's graph and explicit scalar requests, in source order. -/
namespace Independence
open Lean (Json toJson)
open Surface F0029.Raw.Provider

abbrev Recording := Graph → Check.St → Check.St

def current (st : Check.St) : Except String Json := do
  let t ← match Pipeline.Surface.Tr.trModel st with
    | .ok t => pure t
    | .error msg => return Json.mkObj [("rejected", toJson msg)]
  let M := t.M
  let (states, fault) := M.evA (fun _ => none) M.init
  if fault then return Json.mkObj [("fault", toJson true)]
  let [.int n] := states | throw s!"unexpected initial states {reprStr states}"
  if Pipeline.verifyCN M then
    let (next, err) := M.evA (Pipeline.Model.env (.int n)) M.next
    if err || !(next.isEmpty || next == states) then throw "expected stutter or refusal"
    return Json.mkObj [("value", toJson n), ("verdict", toJson "safe"),
      ("refused", toJson next.isEmpty)]
  if Pipeline.refuteCB M then
    return Json.mkObj [("value", toJson n), ("verdict", toJson "unsafe")]
  throw "neither safety nor a refutation"

def argument : Json → Except String F0029.Value
  | .bool b => pure (.bool b)
  | j => return .int (← j.getInt?)

def result (name : String) : TypedTLA.EvalRes → Except String Json
  | .err => pure (toJson "fault")
  | .ok (.bool b) => do
    if name != "Bool" then throw "unexpected Boolean"
    return toJson (if b then 1 else 0)
  | .ok (.int i) => do
    if name == "Bool" then throw "unexpected integer"
    return toJson i
  | _ => throw "unexpected scalar result"

-- Inspect the body before inlineFn checks a Nat result a second time.
-- Otherwise a dropped conversion in an arm is invisible to the model.
def body (st : Check.St) (key name : String) (args : List F0029.Value) : Except String Json := do
  let some (f, unit) := st.fnDefs.get? key | throw s!"missing definition {key}"
  let some (.fn params ret) := st.callables.get? key | throw s!"missing signature {key}"
  let some values := Controls.arguments f.params args | throw "wrong arity"
  let names := f.params.map fun (.mk x _ _) => x.text
  let cx : Pipeline.Surface.Tr.Cx :=
    { st, unit, key, fn := "pick_value", locals := names.map fun x => (x,x) }
  let types := names.zip (← params.mapM cx.lay)
  let Γ : TypedTLA.TyEnv := fun x => types.lookup x
  let .mk stmts tail _ := f.body
  let code ← match Pipeline.Surface.Tr.trBlockAt 1000 .empty Γ cx (← cx.lay ret) stmts tail with
    | .ok t => pure t
    | .error msg => return Json.mkObj [("rejected", toJson msg)]
  result name (TypedTLA.evalM Pipeline.Surface.elabCfg .empty
    (F0029.liftScope F0029.encode values) code.e)

def request (g : Graph) (st : Check.St) (j : Json) : Except String (Json × Json) := do
  let owner ← (← fld j "owner").getStr?
  let name ← (← fld j "ty").getStr?
  let args ← (← arr (← fld j "args")).mapM argument
  let some file := g.files.head? | throw "no entry"
  let q : Instance := { unit := 0, file := file.path, item := if owner == "Box" then 1 else 3,
                        owner, member := 0, name := "pick_value", argument := Controls.ty name }
  let some (t, r) := Controls.execute (specialize g) q args | throw s!"F0029 refused {owner}<{name}>"
  if (scalar q.argument).map F0029.Raw.Ty.scalar != some t then throw "wrong provider type"
  return (← body st s!"{owner}<{name}>::pick_value" name args, ← result name r)

def observe (recording : Recording) (j : Json) : Except String Json := do
  let g ← decodeGraph (← fld j "graph")
  let st := recording g (← Pipeline.Surface.Front.run g "m")
  let requests ← arr (← fld j "requests")
  let (bodies, provider) := (← requests.mapM (request g st)).unzip
  return Json.mkObj [("key", ← fld j "key"), ("current", ← current st),
    ("bodies", toJson bodies), ("provider", toJson provider)]

def run (recording : Recording) : IO Unit := do
  IO.FS.withFile "observed.jsonl" .write fun h => do
    for line in ← IO.FS.lines "../inputs.jsonl" do
      let j ← IO.ofExcept (Json.parse line)
      match observe recording j with
      | .ok result => h.putStrLn result.compress
      | .error msg => throw (IO.userError s!"{j.getObjVal? "key" |>.toOption}: {msg}")

end Independence
