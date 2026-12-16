import Lean.Util.CollectAxioms
import Surface.Json
import Pipeline.Surface.Tr.Whole.Records.Increment
import Pipeline.Surface.Tr.Whole.Records.Example

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.Controls
open _root_.Surface TypedTLA

#eval show Lean.CoreM Unit from do
  let names := [``complete,``aligned,``fromSpec,``Layout.sound,``countersSound,
    ``Counter.generated,``Example.covered,``Example.missing,
    ``Threads.Tables.range,``Threads.Sites.initBlock,``Threads.Sites.write,``Threads.Sites.step,
    ``Threads.sound,``Threads.admitted]
  for name in names do
    for ax in ← Lean.collectAxioms name do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
  IO.println s!"Verified {names.length} Whole.Records axiom reports"

def installed (st : Check.St) (r : Whole2.Ref) : Bool := Id.run do
  let some (.fn k) := st.resAt.get? (0,r.pathSpan.lo,r.pathSpan.hi) | return false
  let some (f,u) := st.fnDefs.get? k | return false
  return k == r.key && u == r.unit && encFnItem f == encFnItem r.decl

def kept (t : TFull) (model : Pipeline.Model) : Bool := Id.run do
  let some [generated] := t.inductiveInv | return false
  let .pair .int .bool := t.model.S | return false
  let yes := (Tm.boolLit (Φ := .empty) (Γ := Model.selfTy PairTy) true).e
  let no := (Tm.boolLit (Φ := .empty) (Γ := Model.selfTy PairTy) false).e
  return t.invNames == [typesName,"yes","no","yes"] && t.constraintNames == ["no","yes"] &&
    generated.e == nonnegative.e && model.invs == [nonnegative.e,yes,no,yes] &&
    model.constraints == [no,yes] && !model.deadlock && t.ignored.isEmpty

def observe (g : _root_.Surface.Graph) : Except String Unit := do
  let [file] := g.files | throw "expected a single fixture file"
  let [.struct _,.struct decl,.impl impl,.spec s,.model m] := file.ast.items
    | throw "expected the extra record before Cell"
  let st ← Front.run g "demo"
  let p := Example.input st decl
  let some ⟨"Cell",.struct [⟨"count",.nat⟩,⟨"enabled",.bool⟩]⟩ := st.types[1]? | throw "layout"
  let [.spec q _] := m.entries.take 1 | throw "missing spec"
  let .ok ((actual,0),_) := (Check.findSpec q).run {st with cur := 0} | throw "spec resolution"
  unless st.stateTy == some (.def_ 1) && st.typeUnits[1]? == some 0 && st.units[0]!.pre == "" &&
      st.effects.isEmpty && st.opaqueTys.isEmpty && st.wantAt.isEmpty && st.monoWant.isEmpty &&
      st.model.entries.map encModelEntry == m.entries.map encModelEntry &&
      m.entries.tail.map encModelEntry == p.requests.map encModelEntry &&
      s.entries.map encModelEntry == p.actions.map encModelEntry &&
      actual.entries.map encModelEntry == p.actions.map encModelEntry &&
      decl.name.text == "Cell" && decl.fields.map (·.name.text) == ["count","enabled"] &&
      impl.ty.text == "Cell" &&
      impl.items.map encFnItem == [Example.start,Example.keep,Example.yes,Example.no].map encFnItem &&
      (p.init.cx st).tyAtRec 0 ⟨114,146⟩ == some (.def_ 1) &&
      (p.init.cx st).tyAtRec 0 ⟨143,144⟩ == some .nat do throw "source/checker mismatch"
  let rs := p.init :: p.next :: p.predicates
  unless rs.all (installed st) do throw "unresolved fixture"
  let missing := {st with resAt := st.resAt.erase (0,429,438)}
  unless (rs.dropLast.all (installed missing)) && !(rs.all (installed missing)) do
    throw "lost the last, repeated predicate site"
  let t ← accept g "demo"
  unless kept t t.model.M do throw "changed target"
  let [gen,a,b,c] := t.model.M.invs | throw "predicate count"
  let reordered := {t.model.M with invs := [gen,b,a,c]}
  let dropped := {t.model.M with invs := [a,b,c]}
  -- Mutate the observation, never manufacture a typing proof for the modified model.
  if kept t reordered || kept t dropped then
    throw "indistinguishable invariant controls"
  if kept {t with invNames := [typesName,"no","yes","yes"]} t.model.M ||
      kept {t with invNames := t.invNames.tail} t.model.M || kept {t with inductiveInv := some []} t.model.M then
    throw "accepted reordered predicates or missing generated check"


open Threads

private def recorded (st : Check.St) : Except String Unit := do
  let some ⟨"Pc",.variant [⟨"Start",[]⟩,⟨"Done",[]⟩]⟩ := st.types[0]? | throw "Pc layout"
  let some ⟨"State",.struct [⟨"pc",.map (.range "1" "2") (.def_ 0)⟩,⟨"counter",.int⟩]⟩ :=
    st.types[1]? | throw "State layout"
  unless st.stateTy == some (.def_ 1) && st.typeUnits[1]? == some 0 && st.units[0]!.pre == "" &&
      st.effects.isEmpty && st.opaqueTys.isEmpty && st.wantAt.isEmpty && st.monoWant.isEmpty &&
      st.monoTy.isEmpty do throw "state or specialization"
  for (key,n,x) in [("1",1,246),("2",2,250)] do
    let some (.mk (.int value) sp,0,false) := st.boundExprs.get? key | throw "missing bound"
    unless value == n && sp.lo == x && sp.hi == x+1 &&
        st.tyAt.get? (0,x,x+1) == some .int do throw s!"wrong bound {key}"
  let a := Threads.initCx st
  let b := inside st
  unless a.tyAtRec 0 ⟨391,445⟩ == some (.def_ 1) && a.tyAtRec 0 ⟨403,431⟩ == some MapField &&
      a.tyAtRec 0 ⟨442,443⟩ == some .int && a.patTyRec 0 ⟨420,421⟩ == some Thread &&
      (stepCx st).patTyRec 0 ⟨498,499⟩ == some Thread do throw "init or binder types"
  for (lo,hi,ty) in [(530,534,Check.Ty.def_ 1),(530,540,.def_ 0),(544,549,.def_ 0),
      (563,634,.def_ 1),(582,586,.def_ 1),(582,589,MapField),(616,620,.def_ 1),
      (616,628,.int),(631,632,.int)] do
    unless b.tyAtRec 0 ⟨lo,hi⟩ == some ty do throw s!"wrong type at {lo}..{hi}"
  let some (.ctor (.def_ 0) 0) := (a.bind "t").resAtRec 0 ⟨410,415⟩ | throw "initial Start"
  let some (.ctor (.def_ 0) 0) := b.resAtRec 0 ⟨544,549⟩ | throw "guard Start"
  let some (.ctor (.def_ 0) 1) := b.resAtRec 0 ⟨600,604⟩ | throw "update Done"
  for lo in [538,597] do
    let some (.local_ "t") := b.resAtRec 0 ⟨lo,lo+1⟩ | throw s!"thread at {lo}"
  unless (b.resAtRec 0 ⟨590,596⟩).isNone do throw "expected builtin update"

private def retained (t : TFull) : Bool := Id.run do
  let .pair (.map .int (.sum .bool .bool)) .int := t.model.S | return false
  let some [ind] := t.inductiveInv | return false
  let .ok [] := t.rankings | return false
  let expected : Pipeline.Model :=
    { init := initAct.a, next := nextAct.a, invs := [Threads.generated.e],
      deadlock := false, cfg := elabCfg }
  return t.model.M == expected && ind.e == Threads.generated.e && t.state == "State" &&
    t.invNames == [typesName] && t.constraintNames.isEmpty && t.ignored.isEmpty &&
    t.stabs.isEmpty && t.props.isEmpty && t.propErrs.isEmpty && t.leads.isEmpty &&
    t.stepConstraintNames.isEmpty && t.stepPropNames.isEmpty && t.terminalName.isNone

private def increment (g : _root_.Surface.Graph) : Except String Unit := do
  let [file] := g.files | throw "increment graph"
  let [.type _,.type _,.struct decl,.impl impl,.spec s,.model m] := file.ast.items
    | throw "increment declarations"
  let st ← Front.run g "two_threads"
  let p := Threads.input st decl
  let .spec q _ :: rest := m.entries | throw "missing increment spec"
  let .ok ((actual,0),_) := (Check.findSpec q).run {st with cur := 0} | throw "spec resolution"
  unless st.model.entries.map encModelEntry == m.entries.map encModelEntry &&
      rest.map encModelEntry == p.requests.map encModelEntry &&
      s.entries.map encModelEntry == p.actions.map encModelEntry &&
      actual.entries.map encModelEntry == p.actions.map encModelEntry &&
      decl.name.text == "State" && decl.fields.map (·.name.text) == ["pc","counter"] &&
      impl.ty.text == "State" && impl.items.map encFnItem == [first,later].map encFnItem &&
      installed st p.init && installed st p.next do throw "increment source or resolution"
  recorded st
  unless retained (← accept g "two_threads") do throw "increment target"
  let changed := { m with entries := m.entries.take 1 }
  let edit := { g with files := [{ file with ast := ⟨file.ast.items.set 5 (.model changed)⟩ }] }
  let t ← accept edit "two_threads"
  unless t.model.M.deadlock && !retained t do throw "missing explicit deadlock setting"

-- Count witnessed instances only. No exclusion claim for the remaining models.
def census (graphs : String) : IO Unit := do
  let mut keys := []
  let mut hits := []
  for line in ← IO.FS.lines graphs do
    let g ← IO.ofExcept (Lean.Json.parse line >>= decodeGraph)
    for m in g.models do
      let key := g.entry ++ " " ++ m
      if keys.contains key then throw <| IO.userError s!"duplicate model {key}"
      keys := key :: keys
      if g.entry == "specs/increment_abstract.spock" && m == "two_threads" then
        IO.ofExcept (increment g)
        hits := key :: hits
  unless keys.length == 264 && hits.length == 1 do
    throw <| IO.userError s!"unexpected Whole.Records census {hits} of {keys.length}"
  IO.println s!"Whole.Records witnessed {hits.length}/{keys.length} {hits}"

end Pipeline.Surface.Tr.Fragment.Whole.Records.Controls

def main : List String → IO Unit
  | [fixture,graphs] => do
    let g ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile fixture) >>= Surface.decodeGraph)
    IO.ofExcept (Pipeline.Surface.Tr.Fragment.Whole.Records.Controls.observe g)
    IO.println "Checked extra record, reversed writes, repeated predicates and three refusal controls"
    Pipeline.Surface.Tr.Fragment.Whole.Records.Controls.census graphs
  | _ => throw <| IO.userError "expected fixture and inventory graphs"
