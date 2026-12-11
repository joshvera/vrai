import Discipline

open Lean (Json toJson)
open SpockIR Discipline

/-!
`discipline IR.json…`: for each exported model, translate `init` and every action of the state
into the source calculus and decide `WT` and `SCommittedR` of each term (`disciplineRB`: a read
is not a commit point). Prints one JSON line per model: its verdict, and per action `ok` with
the term's size and operations (and, with reads, their number and whether the term is also
`SCommitted` with reads counted as operations), or the reason it was refused. Exit status 1 if any model with interface operations has a refused
action; a model outside the calculus (`layout`) is reported, not failed, unless `--strict`
(`ci/discipline.sh` pins which models may be outside). Each line also lists the model's
invariants, constraints and view that read the handler's state: properties are not checked.

Each line also has `bridge`: the hypotheses of the IR bridge (`Discipline.BridgeCorpus`,
`docs/ir-bridge.md`) for the action `next` at the engine's depth bound, within the model's
constraints: `pass` with the number of states the engine expands, `fail` with the reason, or `too-big` beyond `--bridge-cap=N` states
(default 2000). It does not change the exit status; `ci/discipline.sh` pins the counts.
-/

def readJson (path : String) : IO Json := do
  match Json.parse (← IO.FS.readFile path) with
  | .ok j => pure j
  | .error e => throw (IO.userError s!"{path}: {e}")

inductive Verdict where
  /-- Accepted: well typed and committed with reads (`disciplineRB`); `strict` when also
  committed with every read counted as an operation (`disciplineB`). -/
  | ok (size ops reads : Nat) (strict : Bool)
  | refused (why : String)

def Verdict.json : Verdict → Json
  | .ok size ops reads strict =>
    Json.mkObj ([("ok", Json.bool true), ("size", toJson size), ("ops", toJson ops)] ++
      if reads = 0 then [] else [("reads", toJson reads), ("strict", Json.bool strict)])
  | .refused why => Json.mkObj [("ok", Json.bool false), ("why", Json.str why)]

def Discipline.BridgeVerdict.json : BridgeVerdict → Json
  | .pass n => Json.mkObj [("verdict", Json.str "pass"), ("states", toJson n)]
  | .fail why => Json.mkObj [("verdict", Json.str "fail"), ("why", Json.str why)]
  | .tooBig cap => Json.mkObj [("verdict", Json.str "too-big"), ("cap", toJson cap)]

/-- The bridge's hypotheses on a model, with the context the loader builds for its layout. -/
def checkBridge (L : Layout) (prog : Program) (cap : Nat) : BridgeVerdict :=
  match Ctx.load prog with
  | .error e => .fail s!"constants: {e.kind}: {e.msg}"
  | .ok c => bridgeCheck L { prog := L.prog, consts := c.consts } cap

def checkAction (L : Layout) (a : ActionId) : Verdict :=
  match translate L a with
  | .error why => .refused why
  | .ok t =>
    if !wtB [t.fr] t.ℓ t.term then .refused "the term is not well typed (WT)"
    else if !committedRB t.term then .refused "the term is not committed (SCommittedR)"
    else .ok t.term.size t.term.ops t.term.reads (committedB t.term)

/-- One model: `(line, failed)`. -/
def checkModel (path : String) (strict : Bool) (cap : Nat) : IO (Json × Bool) := do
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
      ("verdicts", Json.mkObj (acts.map fun (n, v) => (n, v.json))),
      ("bridge", (checkBridge L prog cap).json)])
    return (line, !bad.isEmpty)

def main (args : List String) : IO UInt32 := do
  let strict := args.contains "--strict"
  let capArg := args.findSome? fun a =>
    if a.startsWith "--bridge-cap=" then (a.drop "--bridge-cap=".length).toNat? else none
  let cap := capArg.getD 2000
  let files := args.filter fun a => !a.startsWith "--"
  let mut failed := false
  for f in files do
    let (line, bad) ← checkModel f strict cap
    IO.println line.compress
    failed := failed || bad
  return if failed then 1 else 0
