import Lean.Util.CollectAxioms
import Surface.Json
import Pipeline.Surface.Tr.Whole2.Plant
import Pipeline.Surface.Tr.Whole2.Pair

namespace Pipeline.Surface.Tr.Fragment.Whole2.Controls
open _root_.Surface

private def audited : List Lean.Name := [
  ``Job.originals, ``Job.batch, ``Uses.expanded, ``Selected.behavior, ``Selected.settings,
  ``Selected.assemble, ``noBounds, ``state, ``Initial.sound, ``invoke, ``Body.sound,
  ``Arms.sound, ``matched, ``Next.block, ``selected, ``batch, ``combined, ``Plant.covered,
  ``Plant.admitted, ``Pair.covered, ``Pair.both]

#eval show Lean.CoreM Unit from do
  for name in audited do
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
  IO.println s!"Verified {audited.length} batch axiom reports"

private def common (j : Job Plan) (m : ModelItem) (u : Nat) : IO Check.St := do
  let st ← IO.ofExcept (Front.run j.graph j.name)
  unless st.effects.isEmpty && st.opaqueTys.isEmpty && st.wantAt.isEmpty && st.monoWant.isEmpty &&
      st.model.entries.map encModelEntry == m.entries.map encModelEntry do
    throw <| IO.userError "unexpected context or requests"
  let some (.def_ 0) := st.stateTy | throw <| IO.userError "state type"
  unless st.typeUnits[0]? == some u do throw <| IO.userError "wrong home unit"
  for x in [j.source.init,j.source.next] do
    let some (.fn key) := st.resAt.get? (u,x.pathSpan.lo,x.pathSpan.hi)
      | throw <| IO.userError "missing action reference"
    let some (f,unit) := st.fnDefs.get? key | throw <| IO.userError "missing declaration"
    unless key == x.key && unit == u && encFnItem f == encFnItem x.decl do
      throw <| IO.userError s!"wrong declaration {key}"
  let t ← IO.ofExcept j.run
  unless t.state == j.source.init.owner.text && t.model.M.deadlock == j.source.deadlock &&
      !t.assumptionsOnly && t.invNames.isEmpty && t.constraintNames.isEmpty &&
      t.stepConstraintNames.isEmpty && t.stepPropNames.isEmpty && t.terminalName.isNone &&
      t.props.isEmpty && t.propErrs.isEmpty && t.ignored.isEmpty && t.stabs.isEmpty &&
      t.leads.isEmpty && t.model.M.invs.isEmpty && t.model.M.constraints.isEmpty do
    throw <| IO.userError "unexpected translation metadata"
  return st

private def pair (b : Bool) : IO Unit := do
  let st ← common (Pair.job b) (Pair.model b) 1
  let some ⟨"cell::Cell",.struct [⟨"enabled",.bool⟩,⟨"count",.int⟩]⟩ := st.types[0]?
    | throw <| IO.userError "mixed layout"
  let .ok ((spec,1),_) := (Check.findSpec (Pair.picked b)).run {st with cur := 0}
    | throw <| IO.userError "imported spec"
  unless st.units[1]!.pre == "cell::" && encItem (.spec spec) == encItem (.spec (Pair.spec b)) do
    throw <| IO.userError "wrong spec"
  let cx := (Pair.plan b).init.cx st
  let some (.def_ 0) := cx.tyAtRec 1 (if b then ⟨83,115⟩ else ⟨147,180⟩)
    | throw <| IO.userError "constructor type"
  let some .int := cx.tyAtRec 1 (if b then ⟨97,98⟩ else ⟨177,178⟩)
    | throw <| IO.userError "number type"
  let some .bool := cx.tyAtRec 1 (if b then ⟨109,113⟩ else ⟨163,168⟩)
    | throw <| IO.userError "flag type"

#eval show IO Unit from do
  pair true
  pair false
  let ts ← IO.ofExcept ([Pair.job true,Pair.job false].mapM Job.run)
  unless ts.map (·.model.M.deadlock) == [true,false] do throw <| IO.userError "batch order"
  IO.println "Checked two imported specs and mixed initializers"

open Plant

-- Check the parser graph through the recording front end before comparing
-- the entire graph to the theorem. A generic graph mismatch cannot pass a control.
private def recording (g : Graph) : Except String Unit := do
  let st ← Front.run g "plant"
  let some (.mk (.bool false) _) := setting st "deadlock" | throw "expected deadlock = false"
  let some (d,0) := st.fnDefs.get? helper.key | throw "no move_to"
  unless encBlock d.body == encBlock move.body do throw "wrong move_to body"

private def mutations (g : Graph) : IO Unit := do
  let [f] := g.files | throw <| IO.userError "plant file"
  let recItem :: .impl impl :: .model m :: siblings := f.ast.items
    | throw <| IO.userError "plant items"
  let init :: setter :: rest := impl.items | throw <| IO.userError "plant methods"
  let variant := fun methods requests =>
    let items := recItem :: .impl {impl with items := methods} :: .model requests :: siblings
    {g with files := [{f with ast := ⟨items⟩}]}
  let entries := m.entries.filter fun
    | .set key _ _ => key.text != "deadlock"
    | _ => true
  let dropped := variant impl.items {m with entries}
  let zero := setPhase 283 304 (.mk (.int 0) ⟨298,302⟩)
  let constant := {setter with body := .mk [] zero ⟨281,306⟩}
  let substituted := variant (init :: constant :: rest) m
  for (input,reason) in [(dropped,"expected deadlock = false"),(substituted,"wrong move_to body")] do
    match recording input with
    | .ok _ => throw <| IO.userError s!"accepted mutation: {reason}"
    | .error msg =>
      unless msg == reason do throw <| IO.userError s!"expected {reason}, got {msg}"
      IO.println s!"Rejected plant mutation: {reason}"

def plant (g : Graph) : IO Unit := do
  IO.ofExcept (recording g)
  let [f] := g.files | throw <| IO.userError "plant file"
  let _ :: .impl impl :: _ :: siblings := f.ast.items | throw <| IO.userError "plant items"
  let r : Rest := ⟨impl.items.drop 3,siblings,g.lowered⟩
  unless encGraph g == encGraph (graph r) do throw <| IO.userError "plant differs from theorem"
  let st ← common (job r) model 0
  let some ⟨"State",.struct [⟨"phase",.int⟩]⟩ := st.types[0]? | throw <| IO.userError "layout"
  let some (d,0) := st.fnDefs.get? helper.key | throw <| IO.userError "no move_to"
  unless st.units[0]!.pre == "" && encFnItem d == encFnItem move &&
      (st.fxOps.lookup helper.key).isNone do throw <| IO.userError "wrong move_to"
  let some (.action [.def_ 0,.int] (.def_ 0)) := st.callables.get? helper.key
    | throw <| IO.userError "move_to signature"
  let cx := caller st
  let child := helper.context cx
  let some (.local_ "dest") := child.resAtRec 0 ⟨298,302⟩ | throw <| IO.userError "dest"
  for (c,sp) in [(plan.init.cx st,⟨215,233⟩),(child,⟨283,304⟩),(cx,⟨354,358⟩)] do
    let some (.def_ 0) := c.tyAtRec 0 sp | throw <| IO.userError "state read"
  for (c,sp) in [(plan.init.cx st,⟨230,231⟩),(cx,⟨354,364⟩),(cx,⟨403,404⟩),
      (cx,⟨420,421⟩),(cx,⟨456,457⟩)] do
    let some .int := c.tyAtRec 0 sp | throw <| IO.userError "integer read"
  for (lo,hi) in [(395,402),(412,419),(448,455)] do
    let some (.fn k) := cx.resAtRec 0 ⟨lo,hi⟩ | throw <| IO.userError "missing call"
    unless k == helper.key do throw <| IO.userError "wrong call"
  let broken := { st with resAt := st.resAt.erase (0,412,419) }
  unless ((caller broken).resAtRec 0 ⟨412,419⟩).isNone && (trFull broken).toOption.isNone do
    throw <| IO.userError "missing helper resolution did not block translation"
  IO.println "Checked fair_recovery.plant and missing-call control"
  mutations g

end Pipeline.Surface.Tr.Fragment.Whole2.Controls

open Surface Pipeline.Surface.Tr Pipeline.Surface.Tr.Fragment
open Lean (Json toJson)
open Pipeline.Surface.Tr.Fragment.Whole2

/- The diagnostics describe the original fragment. accept supplies observed
ignored metadata only. Neither the proof nor its premises use these results. -/

def structural (g : Graph) (m : String) : List String := Id.run do
  let mut reasons := []
  if g.files.length != 1 then reasons := reasons ++ ["file count"]
  if g.models != [m] then reasons := reasons ++ ["model list"]
  let some f := g.files.head? | return reasons
  if (Effects.models f.ast).length != 1 then reasons := reasons ++ ["model declarations"]
  if (f.ast.items.filterMap fun | .spec s => some s | _ => none).length != 1 then
    reasons := reasons ++ ["spec count"]
  match f.ast.items.filterMap fun | .struct s => some s | _ => none with
  | [r] =>
    match schema r [] with
    | some s => if s.fields != [("n",.int)] then reasons := reasons ++ ["record layout"]
    | none => reasons := reasons ++ ["record layout"]
  | _ => reasons := reasons ++ ["record count"]
  return reasons

def scan (g : Graph) (m : String) : Except String Json := do
  let st ← Pipeline.Surface.Front.run g m
  let full ← accept g m
  let (entries,u) ← entriesIn st
  let refs := st.resAt.toList.filterMap fun ((i,a,b),res) =>
    match res with
    | .fn key => some (i,a,b,key)
    | _ => none
  let defs := st.fnDefs.toList.map fun (key,f,i) => (key,i,f.span.lo,f.span.hi)
  return Json.mkObj [
    ("key", toJson (g.entry ++ " " ++ m)), ("ignored", toJson full.ignored),
    ("propErrs", toJson full.propErrs), ("state", toJson full.state), ("unit",toJson u),
    ("structural", toJson (structural g m)), ("keys", toJson (st.model.entries.map Check.modelKey)),
    ("entries",toJson (entries.map encModelEntry)), ("units",toJson (st.units.map (·.path))),
    ("wants", toJson (st.wantAt.size + st.monoWant.size)), ("opaque",toJson st.opaqueTys.length),
    ("refs",toJson refs), ("decls",toJson defs), ("effects",toJson st.effects.length)]

def analyze (input output : String) : IO Unit := do
  let out ← IO.FS.Handle.mk output .write
  let mut plantCount := 0
  for line in ← IO.FS.lines input do
    let g ← IO.ofExcept (Lean.Json.parse line >>= decodeGraph)
    if g.entry == "specs/fair_recovery.spock" then
      Controls.plant g
      plantCount := plantCount + 1
    for m in g.models do
      match scan g m with
      | .ok row => out.putStrLn row.compress
      | .error e => throw <| IO.userError (g.entry ++ " " ++ m ++ " " ++ e)
  unless plantCount == 1 do throw <| IO.userError "expected one plant graph"

def main : List String → IO Unit
  | [input,output,suite] => do
    let g ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile suite) >>= decodeGraph)
    unless encGraph g == encGraph Pair.graph do throw <| IO.userError "import fixture mismatch"
    analyze input output
  | _ => throw <| IO.userError "expected graphs, observations and imported fixture"
