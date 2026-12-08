import Discipline

open Lean (Json toJson)
open SpockIR Discipline

/-!
`discipline IR.json…`: for each exported model, translate `init` and every action of the state
into the source calculus and decide `WT` and `SCommitted` of each term (`disciplineB`). Prints
one JSON line per model: its verdict, and per action `ok` with the term's size and operations,
or the reason it was refused. Exit status 1 if any model with interface operations has a refused
action; a model outside the calculus (`layout`) is reported, not failed, unless `--strict`
(`ci/discipline.sh` pins which models may be outside). Each line also lists the model's
invariants, constraints and view that read the handler's state: properties are not checked.
-/

def readJson (path : String) : IO Json := do
  match Json.parse (← IO.FS.readFile path) with
  | .ok j => pure j
  | .error e => throw (IO.userError s!"{path}: {e}")

inductive Verdict where
  | ok (size ops : Nat)
  | refused (why : String)

def Verdict.json : Verdict → Json
  | .ok size ops => Json.mkObj [("ok", Json.bool true), ("size", toJson size), ("ops", toJson ops)]
  | .refused why => Json.mkObj [("ok", Json.bool false), ("why", Json.str why)]

def checkAction (L : Layout) (a : ActionId) : Verdict :=
  match translate L a with
  | .error why => .refused why
  | .ok t =>
    if !wtB [t.fr] t.ℓ t.term then .refused "the term is not well typed (WT)"
    else if !committedB t.term then .refused "the term is not committed (SCommitted)"
    else .ok t.term.size t.term.ops

/-- One model: `(line, failed)`. -/
def checkModel (path : String) (strict : Bool) : IO (Json × Bool) := do
  let j ← readJson path
  let prog ← match decodeProgram j with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"{path}: {e}")
  let marks ← match decodeOpMarks j with
    | .ok m => pure m
    | .error e => throw (IO.userError s!"{path}: {e}")
  let base := [("file", Json.str path), ("model", Json.str prog.model.name)]
  match Layout.of prog marks with
  | .error why =>
    return (Json.mkObj (base ++ [("layout", Json.str why)]), strict)
  | .ok L =>
    let acts := (modelActions L).map fun a =>
      let name := (prog.actions[a]?.map (·.name)).getD s!"{a}"
      (name, checkAction L a)
    let bad := acts.filter fun (_, v) => match v with
      | .refused _ => true
      | .ok .. => false
    -- Properties are outside the check: list those that read the handler's state.
    let m := prog.model
    let props := m.invariants ++ m.stepProperties ++ m.constraints ++ m.stepConstraints ++
      m.view.toList
    let reads := props.eraseDups.filterMap fun f => do
      let fn ← prog.fns[f]?
      match cleanE L.cf [(0, .st 0)] efuel fn.body with
      | some _ => none
      | none => some (Json.str fn.name)
    let line := Json.mkObj (base ++ [("properties_reading_handler", Json.arr reads.toArray),
      ("accepted", toJson (acts.length - bad.length)), ("actions", toJson acts.length),
      ("verdicts", Json.mkObj (acts.map fun (n, v) => (n, v.json)))])
    return (line, !bad.isEmpty)

def main (args : List String) : IO UInt32 := do
  let strict := args.contains "--strict"
  let files := args.filter (· != "--strict")
  let mut failed := false
  for f in files do
    let (line, bad) ← checkModel f strict
    IO.println line.compress
    failed := failed || bad
  return if failed then 1 else 0
