import Pipeline.Surface.Tr.Census
import Pipeline.Surface.Diff
import Pipeline.LiveRefute
import Surface.Json

/-! Executable replay of named temporal reports against the source translator.
This checks a particular witness. It does not issue a proof or a model verdict. -/
open Lean Pipeline TypedTLA Pipeline.Surface.Tr

namespace Replay

-- Every suffix starting on the cycle sees the whole cycle. Before it, also
-- include the rest of the prefix. These operators quantify over positions.
def future (l : Lasso Val) (i : Nat) : List Nat :=
  (List.range l.len).drop (min i l.pre.length)

def predB (M : Model) (ρ : ValEnv) (p : TypedTLA.Expr) : Except String Bool :=
  match M.ev ρ p with
  | .ok (.bool b) => .ok b
  | _ => .error "predicate did not return a Boolean"

-- Follow Temp.Sat, including the polarity of stuttering step predicates.
def sat (M : Model) (l : Lasso Val) (ρ : ValEnv) (box : Bool) :
    Temp → Nat → Except String Bool
  | .state e, i => predB M (stEnv ρ (l.run i)) e
  | .step e, i =>
    if StateEq.eq (l.run i) (l.run (i+1)) then .ok box
    else predB M (spEnv ρ (l.run i) (l.run (i+1))) e
  | .not p, i => Bool.not <$> sat M l ρ (!box) p i
  | .and p q, i => return (← sat M l ρ box p i) && (← sat M l ρ box q i)
  | .or p q, i => return (← sat M l ρ box p i) || (← sat M l ρ box q i)
  | .imp p q, i => return !(← sat M l ρ (!box) p i) || (← sat M l ρ box q i)
  | .always p, i => (future l i).allM (sat M l ρ true p)
  | .eventually p, i => (future l i).anyM (sat M l ρ false p)
  | .leadsTo p q, i => (future l i).allM fun j => do
    if ← sat M l ρ false p j then (future l j).anyM (sat M l ρ false q) else return true
  | .all x d p, i => do
    let some vs := domOf M ρ d | throw "unreadable binder"
    vs.allM fun v => sat M l (ρ.extend x v) box p i
  | .any x d p, i => do
    let some vs := domOf M ρ d | throw "unreadable binder"
    vs.anyM fun v => sat M l (ρ.extend x v) box p i

open Pipeline.Surface

-- Invert the v1 state representation only for the layouts used here.
-- The translator supplies field order, constructor tags and atom bases.
def decode (st : _root_.Surface.Check.St) :
    Nat → _root_.Surface.Check.Ty → Json → Except String Val
  | 0, _, _ => throw "state nesting limit"
  | n+1, ty, j => do
    match ty with
    | .bool => return .bool (← j.getBool?)
    | .int | .nat | .range .. => return .int (← j.getInt?)
    | .option t =>
      if j == .str "None" then return .inl (.bool false)
      unless (← j.getObj?).size == 1 do throw "bad option"
      return .inr (← decode st n t (← j.getObjVal? "Some"))
    | .map k v =>
      let pairs ← (← j.getArr?).toList.mapM fun item => do
        let [a,b] := (← item.getArr?).toList | throw "bad pair"
        return (← decode st n k a, ← decode st n v b)
      let keys := pairs.map Prod.fst
      unless (canonSet keys).length == keys.length do throw "duplicate key"
      return .map (sortEntries pairs)
    | .def_ i =>
      let some t := st.types[i]? | throw "missing type"
      match t.kind with
      | .struct fields =>
        unless (← j.getObj?).size == fields.length do throw "wrong fields"
        return tupV (← fields.mapM fun f => do decode st n f.ty (← j.getObjVal? f.name))
      | .atoms names =>
        let name ← j.getStr?
        let some a := names.idxOf? name | throw "unknown atom"
        let cx : Cx := { st, unit := 0, fn := "replay" }
        return .atom (cx.atomBase i + a)
      | .variant cs =>
        let name ← j.getStr?
        let some a := (cs.map (·.name)).idxOf? name | throw "unknown tag"
        unless cs.all (·.fields.isEmpty) do throw "variant payload"
        return injectV a cs.length (payloadV [])
      | _ => throw "abstract type"
    | _ => throw "unsupported field"

structure Input where
  id : String
  spec : String
  model : String
  property : String
  graph : Json
  report : Json
  deriving FromJson

def replay (r : Input) : Except String String := do
  let o ← r.report.getObjVal? "outcome"
  unless (← r.report.getObjVal? "version") == toJson 1 &&
      (← r.report.getObjVal? "spec") == .str r.spec &&
      (← r.report.getObjVal? "model") == .str r.model &&
      (← r.report.getObjVal? "passed") == .bool false &&
      (← o.getObjVal? "kind") == .str "property" &&
      (← o.getObjVal? "name") == .str r.property do throw "report identity"
  let unchecked ← (← r.report.getObjVal? "unchecked").getArr?
  if unchecked.contains (.str r.property) then throw "unchecked property"
  let g ← _root_.Surface.decodeGraph r.graph
  unless g.entry == r.spec do throw "wrong graph"
  let st ← Front.run g r.model
  let t := (← accept g r.model).meaning
  let refs := ((setting st "properties").map listOf).getD []
  let named ← refs.mapM (refFn st)
  let [(f, _, _)] := named.filter (fun entry => entry.2.2 == r.property)
    | throw "property identity"
  let alias := f.name.text
  unless (named.filter (·.1.name.text == alias)).length == 1 do throw "ambiguous alias"
  let props := t.props.filter (·.1 == alias)
  let errors := t.propErrs.filter (·.1 == alias)
  if let ([], [(_, why)]) := (props, errors) then return "out of fragment: " ++ why
  let ([(_, φ)], []) := (props, errors) | throw "missing property"
  -- Hidden action labels control external log matching. They cannot affect
  -- a property evaluated solely on the reported initial state.
  let initialOnly := (φ matches .state _) && !(r.report.getObjVal? "back_to").isOk
  unless t.constraintNames.isEmpty && t.stepConstraintNames.isEmpty &&
      t.stepPropNames.isEmpty && t.ignored.all (fun k =>
        k == "expect" || (initialOnly && k == "hidden")) do throw "unsupported settings"
  let M := t.model
  let init := M.evA (fun _ => none) M.init
  unless !init.2 && M.assumes.all (fun p => isTrue (M.ev (fun _ => none) p)) do throw "init error"
  if (r.report.getObjVal? "trace_kind").isOk then throw "nonlinear witness"
  let (ty, _) ← stateOf st
  let trace ← (← (← r.report.getObjVal? "trace").getArr?).toList.mapM fun step => do
    decode st 64 ty (← step.getObjVal? "state")
  let some first := trace.head? | throw "empty trace"
  unless memB first init.1 do throw "not initial"
  let holds ← match r.report.getObjVal? "back_to" with
    | .error _ => do
      -- A top-level state formula needs no continuation or invented loop.
      let .state p := φ | throw "missing loop"
      unless trace.length == 1 && M.fairness.isEmpty do throw "unsupported prefix"
      predB M (Model.env first) p
    | .ok j => do
      let i ← j.getNat?
      let h :: rest := trace.drop i | throw "invalid loop index"
      let l : Lasso Val := ⟨trace.take i, h, rest⟩
      unless trace.all (fun s => !(M.evA (Model.env s) M.next).2) do throw "next error"
      unless behaviorB M l do throw "illegal edge"
      unless fairLassoB M l do throw "unfair cycle"
      sat M l (fun _ => none) true φ 0
  return if holds then "spurious" else "confirmed"

end Replay

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected JSON lines")
  for line in ← IO.FS.lines file do
    let r : Replay.Input ← IO.ofExcept (Json.parse line >>= fromJson?)
    let answer := match Replay.replay r with
      | .ok s => s
      | .error e => "error: " ++ e
    IO.println (toJson (r.id, answer)).compress
