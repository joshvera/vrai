import Lean.Util.CollectAxioms
import Surface.Json
import Pipeline.Surface.Tr.Whole.Census
import Pipeline.Surface.Tr.Whole.Example

namespace Pipeline.Surface.Tr.Fragment.Whole.Controls
open _root_.Surface

private def audited : List Lean.Name := [
  ``Identity.rejectsEntry, ``Identity.rejectsName, ``Identity.rejectsSpan,
  ``Selection.resolve, ``Valid.selection,
  ``Valid.inventory, ``Valid.assemble, ``initial, ``complete, ``Action.sound, ``scalarModel,
  ``membersSound, ``combined, ``Example.plan, ``Example.instanceOf, ``necessary, ``excludesFairness]

#eval show Lean.CoreM Unit from do
  for name in audited do
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    IO.println s!"{name}: {axioms.toList}"
  IO.println s!"Verified {audited.length} whole-model axiom reports"

/- Operational observations for Example.Tables. No native decision procedure
is trusted by the theorem. The census separately checks parser fidelity. -/
open Example

private def agrees (st : Check.St) (f : SourceFile) (mo : ModelItem) (sp : SpecItem) : Bool :=
  st.units[0]?.map (·.path) == some f.path && st.model.name == mo.name &&
  st.model.span == mo.span && st.model.entries.map encModelEntry == mo.entries.map encModelEntry &&
  match st.specs.get? sp.name.text with
  | some (found,0) => encItem (.spec found) == encItem (.spec sp)
  | _ => false

private def checkSites (st : Check.St) : IO Unit := do
  unless st.effects.isEmpty && st.opaqueTys.isEmpty && st.wantAt.isEmpty && st.monoWant.isEmpty &&
      st.units[0]!.pre == "" && agrees st file model spec do
    throw <| IO.userError "unexpected checker context"
  let some (.def_ 0) := st.stateTy | throw <| IO.userError "state type"
  let some ⟨"S",.struct [⟨"n",.int⟩]⟩ := st.types[0]? | throw <| IO.userError "state layout"
  unless st.typeUnits[0]? == some 0 do throw <| IO.userError "wrong unit"
  for (sp,f) in [(paths.init.span,start), (paths.next.span,step), (paths.allow.span,allowed),
      (paths.safe.span,safe), (⟨220,223⟩,put)] do
    let key := "S::" ++ f.name.text
    let some (.fn k) := st.resAt.get? (0,sp.lo,sp.hi) | throw <| IO.userError s!"unresolved {key}"
    let some (found,0) := st.fnDefs.get? k | throw <| IO.userError s!"absent {k}"
    unless key == k && encFnItem found == encFnItem f do throw <| IO.userError s!"wrong {key}"
  let some (.action [.def_ 0,.int] (.def_ 0)) := st.callables.get? "S::put"
    | throw <| IO.userError "helper signature"
  let cx := caller st
  unless (st.monoRes.get? (cx.key,0,220,223)).isNone && (st.fxOps.lookup "S::put").isNone do
    throw <| IO.userError "unexpected helper dispatch"
  for (c,sp) in [(initCx (input st),⟨55,65⟩), (cx,⟨224,228⟩)] do
    let some (.def_ 0) := c.tyAtRec 0 sp | throw <| IO.userError "missing record type"
  for (c,sp) in [(initCx (input st),⟨62,63⟩), (cx,⟨224,230⟩), (cx,⟨233,234⟩),
      (predCx st,⟨319,325⟩)] do
    let some .int := c.tyAtRec 0 sp | throw <| IO.userError "missing integer type"
  let some (.set .int) := (predCx st).tyAtRec 0 ⟨329,350⟩ | throw <| IO.userError "set type"
  for (c,b) in [(cx,dom), (predCx st,keys)] do
    let some .int := c.patTyRec 0 b.patSpan | throw <| IO.userError "binder pattern"
    unless (bvAt c b.lo.expr.sp).isNone && (bvAt c b.hi.expr.sp).isNone &&
        b.name.text != "self" && c.name b.name.text != "self" &&
        i64 b.lo.num && i64 b.hi.num do throw <| IO.userError "domain reads"

#eval show IO Unit from do
  unless (firstRefusal graph "demo").isNone do throw <| IO.userError "fixture refused"
  let st ← IO.ofExcept (Front.run graph "demo")
  checkSites st
  unless built st do throw <| IO.userError "body builder refused the mixed example"
  if built {st with resAt := {}} then throw <| IO.userError "unresolved x accepted"
  let t ← IO.ofExcept (accept graph "demo")
  unless t.state == "S" && t.invNames == ["safe"] && t.constraintNames == ["allowed"] &&
      t.ignored.isEmpty && t.model.M.deadlock do throw <| IO.userError "effective requests changed"
  IO.println "Checked mixed whole model and missing-resolution control"

/- Select past an earlier sibling. The dependency exports the same names as
the entry, so even a structurally equal spec in unit 1 is the wrong site. -/
open Witness (ident path methodRef)

private def alternate : SpecItem := ⟨ident "alternate" 528, [
  .set (ident "init" 540) (methodRef "start" 547 555) ⟨540,556⟩,
  .set (ident "next" 557) (methodRef "step" 564 571) ⟨557,572⟩], ⟨523,574⟩⟩

private def other : ModelItem := ⟨ident "other" 581, none,
  [.spec (path "alternate" 596) ⟨589,606⟩], ⟨575,608⟩⟩

private def dependency : SourceFile :=
  { file with path := "scripts/lib.spock", module := some "lib" }

private def entryWith (items : List _root_.Surface.Item) : SourceFile :=
  let useLib : UseItem := ⟨⟨[],ident "lib" 613,⟨613,616⟩⟩,none,.path,[],⟨609,617⟩⟩
  { file with ast := ⟨.use useLib :: .spec alternate :: .model other :: items⟩ }

private def siblings : Graph :=
  { graph with
    models := ["other","demo"]
    lowered := [("other",none),("demo",none)]
    files := [entryWith file.ast.items,dependency] }

example : Selection siblings "demo" (entryWith file.ast.items) model spec :=
  ⟨rfl,rfl,by decide,rfl,rfl⟩

#eval show IO Unit from do
  for (m,expected) in [("demo","behavior"),("other","alternate")] do
    let some (f,mo,sp) := select? siblings m | throw <| IO.userError s!"missing {m}"
    let st ← IO.ofExcept (Front.run siblings m)
    unless mo.name.text == m && sp.name.text == expected && agrees st f mo sp &&
        st.units[1]?.map (·.path) == some dependency.path do
      throw <| IO.userError s!"wrong declaration for {m}"
  unless (firstRefusal siblings "demo").isNone do throw <| IO.userError "siblings refused"
  let st ← IO.ofExcept (Front.run siblings "demo")
  checkSites st
  if agrees {st with specs := st.specs.insert "behavior" (spec,1)} file model spec ||
      agrees st file {model with name := other.name} spec ||
      agrees st file {model with span := other.span} spec then
    throw <| IO.userError "accepted mismatched checker identity"
  let t ← IO.ofExcept (accept siblings "demo")
  unless t.invNames == ["safe"] && t.constraintNames == ["allowed"] do
    throw <| IO.userError "translated the wrong sibling"
  let replaceItems := fun items => { siblings with files := [entryWith items,dependency] }
  let twoUses := { model with entries := model.entries ++ other.entries }
  for (label,g) in [
      ("wrong entry", {siblings with files := siblings.files.reverse}),
      ("unlisted model", {siblings with models := ["other"]}),
      ("duplicate model", replaceItems (.model model :: file.ast.items)),
      ("duplicate spec", replaceItems (.spec spec :: file.ast.items)),
      ("two spec references", replaceItems [.spec spec,.model twoUses]),
      ("import only", replaceItems [.model model])] do
    if (select? g "demo").isSome then throw <| IO.userError s!"selected {label}"
  IO.println "Checked sibling selection and rejected mismatched identities"

/- Census observations only. No change to the proved filter or its verdict. -/
private def observedSite (g : Graph) (st : Check.St) (action : Bool)
    (p : _root_.Surface.Path) : Bool := Id.run do
  let [owner,member] := p.segments | return false
  let some (.fn key) := st.resAt.get? (0,p.span.lo,p.span.hi) | return false
  let some (fn,u) := st.fnDefs.get? key | return false
  let some f := g.files[u]? | return false
  unless fn.name.text == member.text && (!action || fn.kind == .action) do return false
  return f.ast.items.any fun
    | .impl i => i.ty.text == owner.text && i.items.any (fun x => encFnItem x == encFnItem fn)
    | _ => false

private def inlineBucket (g : Graph) (m : String) : String := Id.run do
  let some f := g.files.head? | return "entry"
  let [mo] := modelsNamed f m | return "model"
  unless f.path == g.entry && g.models.contains m && (references mo).isEmpty do
    return "entry or reference"
  if mo.base.isSome then return "base"
  let keys := mo.entries.map Check.modelKey
  if keys.count "set init" != 1 || keys.count "set next" != 1 then return "missing actions"
  let .ok st := Check.checkModel g m true | return "checker"
  unless st.units[0]?.map (·.path) == some f.path && st.units[0]!.pre == "" &&
      st.model.name == mo.name && st.model.span == mo.span &&
      st.model.entries.map encModelEntry == mo.entries.map encModelEntry do return "identity"
  let optional := ["set constraints", "set invariants", "set deadlock"]
  let expected := ["set init", "set next"] ++ optional.filter (fun k => keys.contains k)
  if keys != expected then
    if let some extra := keys.find? (fun k => !expected.contains k) then
      return "selected / extra " ++ ((extra.splitOn " ").take (if extra.startsWith "set " then 2 else 1) |> String.intercalate " ")
    return "selected / entry order"
  let mut sites := []
  let mut flag := "default"
  for e in mo.entries do
    let .set k v _ := e | return "selected / non-setting"
    match k.text, v with
    | "deadlock", .mk (.bool b) _ => flag := toString b
    | "init", .mk (.path p) _ | "next", .mk (.path p) _ => sites := (true,p) :: sites
    | "invariants", .mk (.seq xs) _ | "constraints", .mk (.seq xs) _ =>
      for x in xs do
        let .mk (.path p) _ := x | return "selected / predicate expression"
        sites := (false,p) :: sites
    | _, _ => return "selected / value form"
  if sites.any (fun s => s.2.segments.length != 2) then return "selected / path form"
  unless st.effects.isEmpty && st.opaqueTys.isEmpty && st.wantAt.isEmpty && st.monoWant.isEmpty do
    return "frame / non-plain"
  unless sites.all (fun s => observedSite g st s.1 s.2) do return "frame / declaration site"
  return "record check / deadlock " ++ flag

def census (graphs inventory fixture : String) : IO Unit := do
  let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile fixture) >>= decodeGraph)
  unless encGraph parsed == encGraph Example.graph do
    throw <| IO.userError "whole_model.spock differs from the theorem fixture"
  let mut pending : Std.HashSet String := {}
  for line in (← IO.FS.lines inventory).drop 1 do
    let key ← IO.ofExcept (Lean.Json.parse line >>= (·.getObjValAs? String "model"))
    if pending.contains key then throw <| IO.userError s!"duplicate inventory row {key}"
    pending := pending.insert key
  let total := pending.size
  unless total == 264 do throw <| IO.userError s!"expected 264 models, got {total}"
  let mut projection : Std.TreeMap String Nat := {}
  let mut counts : Std.TreeMap String Nat := {}
  for line in ← IO.FS.lines graphs do
    let g ← IO.ofExcept (Lean.Json.parse line >>= decodeGraph)
    for m in g.models do
      let key := g.entry ++ " " ++ m
      unless pending.contains key do throw <| IO.userError s!"unexpected model {key}"
      pending := pending.erase key
      if let some (f,mo,sp) := select? g m then
        let st ← IO.ofExcept ((Check.checkModel g m true).mapError fun d => s!"{key}: {d.msg}")
        unless agrees st f mo sp do throw <| IO.userError s!"checker disagrees for {key}"
      let some why := firstRefusal g m
        | throw <| IO.userError s!"{key} needs full coverage analysis"
      if why == "selection" then
        let bucket := inlineBucket g m
        if bucket.startsWith "record check" then IO.println s!"Inline candidate {key} ({bucket})"
        projection := projection.insert bucket (projection.getD bucket 0 + 1)
      counts := counts.insert why (counts.getD why 0 + 1)
  unless pending.isEmpty do throw <| IO.userError s!"missing models {pending.toList}"
  for (bucket,n) in projection.toList do IO.println s!"Inline projection {bucket}: {n}"
  let selected := counts.getD "record count" 0 + counts.getD "record layout" 0
  IO.println s!"{selected}/{total} reached record checks with matching checker identities"
  for (why,n) in counts.toList do IO.println s!"{why}: {n}"
  IO.println s!"0/{total} admitted, every model fails a proved necessary condition"

end Pipeline.Surface.Tr.Fragment.Whole.Controls

def main : List String → IO Unit
  | [graphs,inventory,fixture] =>
    Pipeline.Surface.Tr.Fragment.Whole.Controls.census graphs inventory fixture
  | _ => throw <| IO.userError "expected graphs, inventory and fixture"
