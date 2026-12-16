import Lean.Util.CollectAxioms
import Surface.Json
import Pipeline.Surface.Tr.Whole.Records.Example

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.Controls
open _root_.Surface TypedTLA

#eval show Lean.CoreM Unit from do
  let names := [``complete,``aligned,``fromSpec,``Layout.sound,``countersSound,
    ``Counter.generated,``Example.covered,``Example.missing]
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

end Pipeline.Surface.Tr.Fragment.Whole.Records.Controls

def main : List String → IO Unit
  | [fixture] => do
    let g ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile fixture) >>= Surface.decodeGraph)
    IO.ofExcept (Pipeline.Surface.Tr.Fragment.Whole.Records.Controls.observe g)
    IO.println "Checked extra record, reversed writes, repeated predicates and three refusal controls"
  | _ => throw <| IO.userError "expected whole_records.spock graph"
