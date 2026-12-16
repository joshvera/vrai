import Pipeline.Surface.Tr.Domains.Choice
import Surface.Json
import SpockIR.Eval
import SpockIR.Json

/-! Research probe for #249. Read two independent exports of the same file.
The fixtures use inline models, not Fragment.Valid's explicit spec. Reuse the
source evaluators directly, without asserting a preservation theorem. -/

open Lean (Json toJson)
open Surface
open Pipeline.Surface.Tr.Fragment
open Pipeline.Surface.Tr.Fragment.Preservation

namespace ChoiceProbe

abbrev Result := Except String

def need {α : Type} (label : String) : Option α → Result α
  | some a => pure a
  | none => throw s!"unsupported {label}"

def endpoint : Expr → Result Domains.Endpoint
  | .mk (.int i) sp => pure (.lit i sp)
  | .mk (.unary .neg (.mk (.int i) inner)) outer => pure (.minus i inner outer)
  | _ => throw "expected literal interval endpoint"

def record (n : Int) : Record := [("n", .int n)]

-- A binder body is a block in the parser tree. The outer require is
-- outside the fold and the inner require is evaluated for each value.
def sourceStep (s : Schema) (f : Binding) (n : Int) : Result Raw := do
  let ρ := entry f.decl (record n)
  let .mk ss tail _ := f.decl.body
  match tail with
  | .mk (.any [] (.arms _)) _ => return run s f ρ
  | .mk (.any [.mk (.mk (.path ⟨[x], ps⟩) pat)
      (.in_ (.mk (.range lo hi incl) rs)) bs] (.block (.mk body e _))) _ =>
    let b : Domains.Interval := ⟨x, ps, pat, ← endpoint lo, ← endpoint hi, incl, rs, bs⟩
    unless b.last - b.lo.num ≤ 8 do throw "interval outside fixture bounds"
    return statements s true (value s true 16)
      (fun env => Domains.choose b s 16 env body e) ρ ss
  | _ => throw "unsupported next"

-- Division is outside Source.applyBinary. Only the explicit division
-- control uses this adapter. Do not count an unsupported term as a fault.
def sourceInit (s : Schema) (f : Binding) : Result Raw := do
  match f.decl.body with
  | .mk [] (.mk (.struct _ [] [(x, some (.mk (.binary .div
      (.mk (.int a) _) (.mk (.int b) _)) _))] none) _) _ =>
    unless x.text == "n" && i64 a && i64 b do throw "unsupported init division"
    if b == 0 || !i64 (a.tdiv b) then return ([], true)
    return ([record (a.tdiv b)], false)
  | _ =>
    let raw := run s f []
    if raw.2 then throw "unsupported initializer"
    return raw

def rawJson (r : Raw) : Result Json := do
  let ns ← r.1.mapM fun
    | [("n", .int n)] => pure n
    | _ => throw "expected source record S"
  return Json.mkObj [("values", toJson ns), ("fault", toJson r.2)]

def intState : SpockIR.Val → Result Int
  | .struct _ [.int n] => pure n
  | _ => throw "expected IR record S"

def fault : SpockIR.Err → Result Json
  | .undefined msg => pure (toJson msg)
  | e => throw (e.kind ++ " " ++ e.msg)

def observe (c : SpockIR.Ctx) (origin : Option Int) (raw : Raw) : Result Json := do
  let m := c.prog.model
  let (act, args) := match origin with
    | none => (m.init, [])
    | some n => (m.next, [SpockIR.Val.struct c.prog.state [.int n]])
  let events := SpockIR.outs (SpockIR.actionProg c SpockIR.maxDepth act args)
  let allEvents ← events.mapM fun
    | some (.ok () v) => return toJson (← intState v)
    | some (.err e _) => fault e
    | none => throw "incomplete enumeration"
  let collected ← match SpockIR.runAction c SpockIR.maxDepth act args with
    | .error e => fault e
    | .ok vs => toJson <$> vs.mapM intState
  return Json.mkObj [("raw", ← rawJson raw), ("events", toJson allEvents),
    ("collected", collected)]

-- These two predicate forms extend Source's smaller expression vocabulary.
-- Read them from the parser output, independently of the IR function IDs.
def positive (f : Binding) (n : Int) : Result Json := do
  match f.decl.body with
  | .mk [] (.mk (.binary .gt (.mk (.field (.mk .selfValue _) x) _) (.mk (.int i) _)) _) _ =>
    unless x.text == "n" do throw "unknown field"
    return toJson (decide (n > i))
  | .mk [] (.mk (.binary .eq (.mk (.binary .div (.mk (.int a) _)
      (.mk (.field (.mk .selfValue _) x) _)) _) (.mk (.int i) _)) _) _ =>
    unless x.text == "n" && a == 1 do throw "unexpected constraint"
    if n == 0 then return toJson "division by zero"
    return toJson (a.tdiv n == i)
  | _ => throw "unknown predicate"

def probe (g : Graph) (c : SpockIR.Ctx) (ns : List Int) : Result Json := do
  let [file] := g.files | throw "expected one source file"
  let [.struct st, .impl methods, .model model] := file.ast.items | throw "unexpected items"
  let s ← need "schema" (schema st [])
  unless s.state == "S" && s.fields == [("n", .int)] && model.name.text == "test" &&
      c.prog.model.name == "test" && !c.prog.model.deadlock do throw "unexpected model"
  let fs : List Binding := methods.items.map fun f => ⟨[methods.ty.text, f.name.text], f⟩
  let get := fun k pred => need k ((reference fs model.entries k pred).map (·.1))
  let init ← get "init" false
  let next ← get "next" false
  let check := fun (k : String) (ids : List SpockIR.FnId) (n : Int) => do
    let keys := model.entries.filter fun
      | .set name _ _ => name.text == k
      | _ => false
    match keys, ids with
    | [], [] => pure Json.null
    | [_], [id] =>
      let source ← positive (← get k true) n
      let ir ← match c.predicate id (.struct c.prog.state [.int n]) with
        | .ok v => pure (toJson v)
        | .error e => fault e
      unless source == ir do throw s!"predicate disagreement on {k} at {n}"
      pure ir
    | _, _ => throw s!"predicate selection mismatch on {k}"
  let rows ← ns.mapM fun n => do
    return Json.mkObj [("n", toJson n), ("inv", ← check "invariants" c.prog.model.invariants n),
      ("constraint", ← check "constraints" c.prog.model.constraints n),
      ("step", ← observe c (some n) (← sourceStep s next n))]
  return Json.mkObj [("init", ← observe c none (← sourceInit s init)), ("rows", toJson rows)]

def readCase (j : Json) : Result Json := do
  let g ← Surface.decodeGraph (← j.getObjVal? "graph")
  let p ← SpockIR.decodeProgram (← j.getObjVal? "ir")
  let c ← (SpockIR.Ctx.load p).mapError (·.msg)
  let ns ← (← (← j.getObjVal? "states").getArr?).toList.mapM Json.getInt?
  probe g c ns

end ChoiceProbe

def main (args : List String) : IO Unit := do
  let [input] := args | throw (IO.userError "expected input file")
  for line in (← IO.FS.lines input) do
    match Json.parse line >>= ChoiceProbe.readCase with
    | .ok j => IO.println j.compress
    | .error e => throw (IO.userError e)
