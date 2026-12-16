import Lean.Util.CollectAxioms
import Surface.Json
import Pipeline.Surface.Tr.Whole.Records.InlineExample

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.InlineControls
open _root_.Surface

#eval show Lean.CoreM Unit from do
  let audited := [``FromInline.entries,``fromInline,``inlineComplete,``Inline.layout,
    ``Inline.rejectsMissing,``Inline.rejectsRequests,``Inline.rejectsAction,``Inline.rejectsFlippedDefault,
    ``InlineExample.valid,``InlineExample.covered,``InlineExample.translated,``Inline.counterSlot]
  for thm in audited do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{thm} depends on {ax}"
  IO.println s!"Verified {audited.length} inline axiom reports"

private def agrees (st : Check.St) (f : SourceFile) (mo : ModelItem) : Bool :=
  st.units[0]?.map (·.path) == some f.path && st.units[0]!.pre == "" &&
    st.model.name == mo.name && st.model.span == mo.span &&
    st.model.entries.map encModelEntry == mo.entries.map encModelEntry

private def plain (st : Check.St) :=
  st.effects.isEmpty && st.opaqueTys.isEmpty && st.wantAt.isEmpty && st.monoWant.isEmpty

private def installed (st : Check.St) (r : Whole2.Ref) : Bool := Id.run do
  let some (.fn k) := st.resAt.get? (0,r.pathSpan.lo,r.pathSpan.hi) | return false
  let some (fn,u) := st.fnDefs.get? k | return false
  return k == r.key && u == r.unit && encFnItem fn == encFnItem r.decl

open TypedTLA in
private def retained (t : TFull) (target : Pipeline.Model) (expected : Bool) : Bool := Id.run do
  let some [gen] := t.inductiveInv | return false
  let .pair .int .bool := t.model.S | return false
  let a := (Tm.boolLit (Φ := .empty) (Γ := Model.selfTy PairTy) true).e
  let b := (Tm.boolLit (Φ := .empty) (Γ := Model.selfTy PairTy) false).e
  return t.invNames == [typesName,"yes","no","yes"] && t.constraintNames == ["no","yes"] &&
    gen.e == nonnegative.e && target.invs == [gen.e,a,b,a] && target.constraints == [b,a] &&
    target.deadlock == expected && t.ignored.isEmpty

open InlineExample in
private def observe (g : Graph) (q : Bool) : Except String Unit := do
  let st ← Front.run g (name q)
  let p := input st q
  let some ⟨"Cell",.struct [⟨"count",.nat⟩,⟨"enabled",.bool⟩]⟩ := st.types[1]? | throw "layout"
  unless agrees st file (model q) && plain st && st.stateTy == some (.def_ 1) &&
      st.typeUnits[1]? == some 0 && (refs p).all (installed st) &&
      (p.init.cx st).tyAtRec 0 ⟨114,146⟩ == some (.def_ 1) &&
      (p.init.cx st).tyAtRec 0 ⟨143,144⟩ == some .nat do throw "inline checker tables"

  let a :: b :: c :: d :: rest := st.model.entries | throw "missing requests"
  for entries in [a :: c :: d :: rest,a :: b :: d :: rest,a :: b :: d :: c :: rest] do
    let changed := {st with model := {st.model with entries}}
    if agrees changed file (model q) then throw "lost next, dropped or reordered requests"
  let key := (0,p.next.pathSpan.lo,p.next.pathSpan.hi)
  let wrong := {st with resAt := st.resAt.insert key (.fn p.init.key)}
  if installed wrong p.next then throw "next resolved to init"

  let t ← accept g (name q)
  let target := t.model.M
  unless retained t target (!q) do throw "inline target"
  let [gen,x,y,z] := target.invs | throw "invariant count"
  if retained t {target with deadlock := q} (!q) ||
      retained t {target with invs := [gen,x,y]} (!q) ||
      retained t {target with invs := [gen,y,x,z]} (!q) then
    throw "retained a flipped deadlock bit or changed predicate list"

#eval show IO Unit from do
  for q in [false,true] do IO.ofExcept (observe InlineExample.graph q)
  IO.println "Checked both inline models and rejected missing next, stale action, changed requests and flipped deadlock"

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

/-- Stop at the record check. A new counter-shaped state needs a body review. -/
private def bucket (g : Graph) (m : String) : Except String String := do
  let some f := g.files.head? | throw "entry"
  let [mo] := modelsNamed f m | throw "model"
  unless f.path == g.entry && g.models.contains m && (references mo).isEmpty do
    throw "entry or reference"
  if mo.base.isSome then return "base"
  let keys := mo.entries.map Check.modelKey
  if keys.count "set init" != 1 || keys.count "set next" != 1 then return "actions"
  let st ← Front.run g m
  unless agrees st f mo do return "identity"
  let optional := ["set constraints","set invariants","set deadlock"]
  let expected := ["set init","set next"] ++ optional.filter (fun k => keys.contains k)
  if keys != expected then
    let some extra := keys.find? (fun k => !expected.contains k) | return "order"
    if extra.startsWith "atoms " then return "atoms"
    if extra.startsWith "const " then return "constants"
    return "other"
  unless plain st do return "non-plain"
  let mut mode := "default"
  for e in mo.entries do
    let .set k v _ := e | return "non-setting"
    match k.text,v with
    | "deadlock", .mk (.bool b) _ => mode := toString b
    | "init", .mk (.path p) _ | "next", .mk (.path p) _ =>
      unless observedSite g st true p do return "action site"
    | "invariants", .mk (.seq xs) _ | "constraints", .mk (.seq xs) _ =>
      for x in xs do
        let .mk (.path p) _ := x | return "predicate expression"
        unless observedSite g st false p do return "predicate site"
    | _,_ => return "value form"
  if let some (.def_ id) := st.stateTy then
    if let some ⟨_,.struct [⟨_,.nat⟩,⟨_,.bool⟩]⟩ := st.types[id]? then
      throw s!"{g.entry} {m} needs counters body analysis"
  return "record " ++ mode

-- WholeModelTest checks the same graph stream against the 264 inventory rows.
def run (graphs fixture : String) : IO Unit := do
  let g ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile fixture) >>= decodeGraph)
  unless encGraph g == encGraph InlineExample.graph do throw <| IO.userError "inline fixture drift"
  let mut counts : Std.TreeMap String Nat := {}
  let mut found : List String := []
  for line in ← IO.FS.lines graphs do
    let graph ← IO.ofExcept (Lean.Json.parse line >>= decodeGraph)
    for m in graph.models do
      let why ← if (select? graph m).isSome then pure "named" else IO.ofExcept (bucket graph m)
      counts := counts.insert why (counts.getD why 0 + 1)
      if why.startsWith "record " then found := s!"{graph.entry} {m} {why}" :: found
  let expected := ["specs/die_hard.spock die_hard record default","specs/fair_recovery.spock plant record false",
    "specs/hour_clock.spock hc record default","specs/packet_sequence.spock wrapped record false",
    "specs/sliding_puzzles.spock klotski record default","specs/two_phase_handshake.spock mc record default"]
  for (why,n) in counts.toList do IO.println s!"Inline census {why}: {n}"
  for key in found do IO.println s!"Inline candidate {key}"
  unless found.mergeSort == expected && counts.toList ==
      [("actions",7),("atoms",75),("base",50),("constants",64),("identity",5),("named",47),
       ("other",10),("record default",4),("record false",2)] do
    throw <| IO.userError "inline census changed"
  IO.println "53/264 reached record checks (47 named + 6 inline), 0/6 match the counters layout"

end Pipeline.Surface.Tr.Fragment.Whole.Records.InlineControls

def main : List String → IO Unit
  | [graphs,fixture] => Pipeline.Surface.Tr.Fragment.Whole.Records.InlineControls.run graphs fixture
  | _ => throw <| IO.userError "expected graphs and inline fixture"
