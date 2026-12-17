import Surface.Json
import Pipeline.Surface.Tr.Whole.Records.TemporalAssembly

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.TemporalControls
open _root_.Surface Temporal

structure Counts where
  clauses : Nat := 0
  weak : Nat := 0
  strong : Nat := 0
  goals : Nat := 0
  steps : Nat := 0
  deriving Repr, BEq

private def scan (st : Check.St) : Except String Counts := do
  let mut counts : Counts := {}
  for e in st.model.entries do
    let .set k v _ := e | continue
    unless Requests.keys.contains k.text do continue
    let .mk (.seq xs) _ := v | throw "expected a list"
    for x in xs do
      match k.text with
      | "fairness" =>
        let (n,strong) ← clause st 999 x
        counts := { counts with
          clauses := counts.clauses + 1
          weak := counts.weak + (if strong then 0 else n)
          strong := counts.strong + (if strong then n else 0) }
      | "properties" => property st x; counts := { counts with goals := counts.goals + 1 }
      | _ => edge st x; counts := { counts with steps := counts.steps + 1 }
  return counts

private def flip : TypedTLA.Action := .ret (.not (.var "self"))
private def different : TypedTLA.Expr := .not (.eq (.var "self") (.var "next"))

private def matchesGoal : String × Temp → Bool
  | ("goal",.always (.state e)) => e == .var "self"
  | ("change",.always (.step e)) => e == different
  | _ => false

private def retained (t : TFull) (strengths : List Bool) (goals : List String)
    (steps : List String) (deadlock := true) : Bool :=
  t.ignored.isEmpty && t.propErrs.isEmpty && t.model.M.deadlock == deadlock &&
  t.model.M.fairness == strengths.map (fun b => ⟨b,flip⟩) &&
  t.stepPropNames == steps && t.model.M.stepProps == steps.map (fun name =>
    if name == "same" then .eq (.var "self") (.var "next") else different) &&
  t.props.map Prod.fst == goals && t.props.all (fun (n,x) => matchesGoal (n,x.φ))

private def controls (yes no : Graph) : Except String Unit := do
  for (m,key,role) in [("fair","advance",Role.action), ("state","ok",.state),
      ("modal","edge",.step), ("step","edge",.step)] do
    let a ← Front.run yes m
    let b ← Front.run no m
    let some state := a.stateTy | throw "state"
    let path := "State::" ++ key
    for st in [a,b] do
      let some c := st.callables.get? path | throw path
      unless st.stateTy == some state && signature role state c do throw s!"{m} flattened signature"
    let counts ← scan a
    let .error reason := scan b | throw s!"{m} accepted named parameter"
    unless reason.startsWith (path ++ "@") && reason.contains "signature" do throw reason
    let t ← accept yes m
    match m,trFull b with
    | "fair",.error why =>
      unless counts == { clauses := 1, weak := 1 } && retained t [false] [] [] &&
        why == "translator: the model's fairness is not modelled (translator: advance: self and the receiver do not match)" do
        throw s!"fair: {why}"
    | "state",.ok bad | "modal",.ok bad =>
      let goal := if m == "state" then "goal" else "change"
      unless counts == { goals := 1 } && retained t [] [goal] [] &&
        bad.ignored == ["properties"] && bad.propErrs.map Prod.fst == [goal] &&
        bad.props.isEmpty do throw s!"{m} goal loss"
    | "step",.error why =>
      unless counts == { steps := 1 } && retained t [] [] ["edge"] &&
        why.contains "not a predicate of a step" do throw s!"step: {why}"
    | _,_ => throw s!"{m} unexpected translator outcome"

  let wrong ← Front.run yes "wrong"
  let some (.fn [s,t] .int) := wrong.callables.get? "State::count" | throw "wrong result fixture"
  let .error err := scan wrong | throw "non-Boolean step"
  unless s == t && some s == wrong.stateTy && err.contains "wrong arguments or result" &&
    !(trFull wrong).isOk do throw "non-Boolean diagnostic"

  let empty ← Front.run yes "empty"
  let missing ← Front.run yes "step"
  unless (settingIn empty.model.entries "fairness").isSome &&
      (settingIn missing.model.entries "fairness").isNone &&
      retained (← accept yes "empty") [] [] [] do throw "absent versus empty"

  let mixed ← Front.run yes "mixed"
  let t ← accept yes "mixed"
  let gs := ["change","goal","change"]
  let es := ["edge","same","edge"]
  unless (← scan mixed) == ⟨2,1,1,3,3⟩ && retained t [true,false] gs es false do
    throw "mixed requests"
  if retained t [false,true] gs es false || retained t [true,false] gs.tail es false ||
      retained t [true,false] gs es.tail false ||
      retained t [true,false] gs ["same","edge","edge"] false then throw "strength, order or duplicate mutation"

  let some (.mk (.seq [_,mid,_]) _) := settingIn mixed.model.entries "properties" | throw "siblings"
  let .mk (.path path) _ := mid | throw "path"
  let some (fn,_) := mixed.fnDefs.get? "State::goal" | throw "goal"
  let .mk [] body _ := fn.body | throw "goal body"
  unless (formula mixed 2 false body).isOk && !(formula mixed 1 false body).isOk do throw "fuel"
  let stale := {mixed with fnDefs := mixed.fnDefs.insert "State::goal" (fn,1)}
  let sibling := {mixed with resAt := mixed.resAt.insert (0,path.span.lo,path.span.hi) (.fn "State::change")}
  let unsupported := {fn with body := .mk [] (.mk .hole body.sp) body.sp}
  let bad := {mixed with fnDefs := mixed.fnDefs.insert "State::goal" (unsupported,0)}
  if (scan stale).isOk || (scan sibling).isOk || (scan bad).isOk then throw "invalid middle request"
  let some (.mk (.seq [_,.mk (.call op [.mk none arg]) sp]) _) :=
    settingIn mixed.model.entries "fairness" | throw "weak call"
  let changes : SExpr := .mk (.call op [.mk none arg,.mk (some ⟨"changes",sp⟩) arg]) sp
  if (clause mixed 999 changes).isOk then throw "changes silently dropped"

private def tables (st : Check.St) (f : SourceFile) : Bool := Id.run do
  let mut ds : List Atoms.Binding := []
  unless st.atomBases.isEmpty do return false
  for (pos,e) in Atoms.bindings st.model.entries do
    let .atoms ty xs sp := e | return false
    let some (.def_ id) := st.names.get? ty.text | return false
    let some ⟨n,.atoms labels⟩ := st.types[id]? | return false
    unless st.typeUnits[id]? == some 0 && n == ty.text && labels == xs.map (·.text) do return false
    ds := ds ++ [⟨pos,ty,xs,sp,id⟩]
  unless (ds.map (·.ty.text)).mergeSort == (Atoms.declarations f).mergeSort &&
    (ds.map (·.id)).eraseDups.length == ds.length do return false
  for d in ds do
    for x in d.labels do
      unless st.atoms.get? x == some (Atoms.occurrences ds x) do return false
  return true

private def baseSites (g : Graph) (st : Check.St) (base : Whole2.Entries) : Bool := Id.run do
  for e in base do
    let .set k v _ := e | return false
    if k.text == "deadlock" then
      let .mk (.bool _) _ := v | return false
      continue
    let action := k.text == "init" || k.text == "next"
    let some paths := (match action,v with
      | true,.mk (.path _) _ => some [v]
      | false,.mk (.seq xs) _ => some xs
      | _,_ => none) | return false
    for x in paths do
      let .mk (.path ⟨[o,m],sp⟩) _ := x | return false
      let some (.fn key) := st.resAt.get? (0,sp.lo,sp.hi) | return false
      let some (fn,u) := st.fnDefs.get? key | return false
      let some f := g.files[u]? | return false
      unless fn.name.text == m.text && (!action || fn.kind == .action) &&
        (f.ast.items.flatMap headers).any (fun (owner,item) =>
          owner.map (·.text) == some o.text && encFnItem item == encFnItem fn) do return false
  return true

/-- Independent of trFull and of the six expected identities. The prior
gate separately pins the 61 rows having none of these settings. -/
private def project (g : Graph) (m : String) : Except String (Option Counts) := do
  let some file := g.files.head? | throw "entry"
  let [mo] := modelsNamed file m | throw "model"
  let es := Atoms.requests mo.entries
  let base := es.filter Requests.base
  let keys := es.map Check.modelKey
  let old := ["set constraints","set invariants","set deadlock"]
  unless file.path == g.entry && mo.base.isNone && base.length < es.length &&
    keys.take 2 == ["set init","set next"] && keys.eraseDups == keys &&
    base.map Check.modelKey == ["set init","set next"] ++ old.filter keys.contains do return none
  let st ← Front.run g m
  unless st.units[0]?.map (·.path) == some file.path && st.units[0]!.pre == "" &&
      st.model.name == mo.name && st.model.span == mo.span &&
      st.model.entries.map encModelEntry == mo.entries.map encModelEntry &&
      st.effects.isEmpty && st.opaqueTys.isEmpty && st.wantAt.isEmpty && st.monoWant.isEmpty &&
      tables st file && baseSites g st base do return none
  match scan st with
  | .ok counts => return some counts
  | .error _ => return none

def run (graphs yes no : String) : IO Unit := do
  let load := fun path => do IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path) >>= decodeGraph)
  IO.ofExcept (controls (← load yes) (← load no))
  IO.println "Checked four temporal receiver pairs, Boolean result, mixed requests and mutations"
  let mut total := 0
  let mut rows := []
  for line in ← IO.FS.lines graphs do
    let g ← IO.ofExcept (Lean.Json.parse line >>= decodeGraph)
    for m in g.models do
      total := total + 1
      if let some c ← IO.ofExcept (project g m) then
        let key := g.entry ++ " " ++ m
        IO.println s!"Temporal candidate {key} {repr c}"
        rows := (key,c)::rows
  let expected : List (String × Counts) := [
    ("specs/acp_nb_wrong.spock two_participants",⟨2,3,0,0,0⟩),
    ("specs/dijkstra_mutex.spock four",⟨1,4,0,0,0⟩),
    ("specs/dijkstra_mutex.spock three",⟨1,3,0,1,0⟩),
    ("specs/flash_with_mutex.spock live",⟨6,9,0,8,0⟩),
    ("specs/hour_clock.spock hc2",⟨0,0,0,0,1⟩),
    ("specs/hour_clock.spock live",⟨1,1,0,2,0⟩)]
  unless total == 264 && rows.length == expected.length && expected.all rows.contains do
    throw <| IO.userError "temporal projection changed"
  IO.println "67/264 reached record checks (61 prior + 6 temporal), no new whole-model proofs counted"

end Pipeline.Surface.Tr.Fragment.Whole.Records.TemporalControls

def main : List String → IO Unit
  | [graphs,yes,no] => Pipeline.Surface.Tr.Fragment.Whole.Records.TemporalControls.run graphs yes no
  | _ => throw <| IO.userError "expected inventory graphs and receiver and named fixtures"
