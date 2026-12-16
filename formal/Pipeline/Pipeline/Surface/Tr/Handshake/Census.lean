import Pipeline.Surface.Tr.Handshake.Model
import Surface.Json

/-! Match the selected graph, replay the checker premises and compare the
full result. Every control must still translate to its own expected model. -/

namespace Pipeline.Surface.Tr.Handshake
open _root_.Surface TypedTLA
open RangeState (ident path bin lit lookupTy)

private def recorded (st : Check.St) : Except String Unit := do
  unless st.model.entries.map encModelEntry == entries.map encModelEntry &&
      st.effects.isEmpty && st.fxOps.isEmpty && st.opaqueTys.isEmpty && st.monoTy.isEmpty &&
      st.monoRes.isEmpty && st.wantAt.isEmpty && st.monoWant.isEmpty do throw "unexpected context"
  let some ⟨"State",.struct [⟨"p",.int⟩,⟨"c",.int⟩,⟨"x",.int⟩]⟩ := st.types[0]?
    | throw "expected integer fields p, c, x in order"
  unless st.typeUnits[0]? == some 0 && st.stateTy == some (.def_ 0) do throw "state type"
  for f in methods.items do
    let some (fn,0) := st.fnDefs.get? ("State::" ++ f.name.text) | throw s!"missing {f.name.text}"
    unless encFnItem fn == encFnItem f do throw s!"changed {f.name.text}"
  for key in ["State::producer_step","State::consumer_step"] do
    let some (.action [.def_ 0] (.def_ 0)) := st.callables.get? key | throw s!"signature of {key}"
  for (s,k) in [(initRef.sp,"State::init"),(nextRef.sp,"State::next"),(invRef.sp,"State::inv"),
      (⟨931,944⟩,"State::producer_step"),(⟨953,966⟩,"State::consumer_step")] do
    let some (.fn name) := st.resAt.get? (0,s.lo,s.hi) | throw s!"missing resolution for {k}"
    unless name == k do throw s!"expected {k}, found {name}"
  let reads := fun (xs : List Span) (ty : Check.Ty) => xs.all fun sp => lookupTy st sp == some ty
  let proj := fun (s : Site) => reads [s.base] (.def_ 0) && reads [s.outer] .int
  unless reads [initBody.sp] (.def_ 0) && reads [⟨600,601⟩,⟨606,607⟩,⟨612,613⟩] .int do
    throw "initializer types"
  for a in [prodSite,consSite] do
    unless proj a.left && proj a.right && proj a.value && reads [a.record] (.def_ 0) &&
        reads [a.one,a.add,a.two] .int do throw s!"step types at {a.record.lo}"
  for s in [leftSite,rightSite] do
    unless proj s.value && reads [s.zero,s.one] .int && reads [s.set] (.set .int) &&
        reads [s.outer] .bool do throw s!"membership types at {s.outer.lo}"

private def retained (t : TFull) (expected := target) : Bool := Id.run do
  let .pair .int (.pair .int .int) := t.model.S | return false
  let some [] := t.inductiveInv | return false
  let .ok [] := t.rankings | return false
  return t.model.M == expected && !t.assumptionsOnly && t.state == "State" &&
    t.invNames == ["inv"] && t.stabs.isEmpty && t.props.isEmpty && t.propErrs.isEmpty &&
    t.ignored.isEmpty && t.leads.isEmpty && t.constraintNames.isEmpty &&
    t.stepConstraintNames.isEmpty && t.stepPropNames.isEmpty && t.terminalName.isNone

def observe (g : _root_.Surface.Graph) : Except String Unit := do
  unless encGraph g == encGraph (source g.lowered) do throw "handshake source mismatch"
  recorded (← Front.run g "mc")
  unless retained (← accept g "mc") do throw "handshake retention"
  let [file] := g.files | throw "file count"
  let [_,.impl impl,_] := file.ast.items | throw "handshake declarations"
  let check := fun (i : Nat) (f : SFn) (expected : Pipeline.Model) (label : String) => do
    let item := _root_.Surface.Item.impl { impl with items := impl.items.set i f }
    let changed := { g with files := [{ file with ast := ⟨file.ast.items.set 1 item⟩ }] }
    let t ← accept changed "mc"
    unless retained t expected && !retained t do throw s!"handshake mutation: {label}"
  let prod := fun (tail : SExpr) =>
    { producer with body := .mk [.require (prodSite.guard .p) prodSite.stmt] tail ⟨663,749⟩ }
  let cons := fun (guard tail : SExpr) =>
    { consumer with body := .mk [.require guard consSite.stmt] tail ⟨791,877⟩ }
  let inv := fun (body : SExpr) => { invFn with body := .mk [] body ⟨1003,1055⟩ }
  -- Add one explicit field to the producer spread. x must cease to be copied.
  let overwrite : SExpr := .mk (.struct (path "Self" prodSite.owner) [] [
    (ident "p" prodSite.field,some (prodSite.update .p)),(ident "x" ⟨742,743⟩,some (lit 1 ⟨744,745⟩))]
    (some (.mk .selfValue prodSite.base))) ⟨707,746⟩
  let changedX := triple Port.p.changed cVal (Tm.intLit 1)
  check 1 (prod overwrite) { target with
    next := .any [.req Port.p.condition.e (.ret changedX.e),Port.c.action.a] } "overwriting x"
  check 2 (cons (consSite.guard .p) (consSite.body .c)) { target with
    next := .any [Port.p.action.a,.req Port.p.condition.e (.ret Port.c.result.e)] } "consumer guard"
  let mod3 := triple pVal (Tm.mod (Tm.add cVal (Tm.intLit 1)) (Tm.intLit 3)) xVal
  check 2 (cons (consSite.guard .c) (consSite.spread .c (consSite.update .c 3))) { target with
    next := .any [Port.p.action.a,.req Port.c.condition.e (.ret mod3.e)] } "consumer modulus"
  let alternate := bin .and (leftSite.test .p) (rightSite.test .c 2) ⟨1013,1049⟩
  let other : Term Env (.set .int) :=
    Tm.setInsert (Tm.intLit 0) (Tm.setInsert (Tm.intLit 2) (Tm.setEmpty .int))
  check 4 (inv alternate) { target with
    invs := [.and (.mem pVal.e bitsT.e) (.mem cVal.e other.e)] } "consumer membership set"
  check 4 (inv (rightSite.test .c)) { target with
    invs := [.mem cVal.e bitsT.e] } "missing producer membership"

def census (input : String) : IO Unit := do
  let mut total := 0
  let mut admitted := []
  for line in ← IO.FS.lines input do
    let g ← IO.ofExcept (Lean.Json.parse line >>= decodeGraph)
    for m in g.models do
      total := total + 1
      if g.entry == "specs/two_phase_handshake.spock" && m == "mc" then
        IO.ofExcept (observe g)
        admitted := (g.entry ++ " " ++ m) :: admitted
  unless total == 264 && admitted.length == 1 do
    throw <| IO.userError s!"unexpected handshake census: {admitted} of {total}"
  IO.println s!"{total} models, {admitted.length} two-phase handshake instance: {admitted}"
  IO.println "Rejected x overwrite, changed guard, modulus 3, changed set and dropped membership"

end Pipeline.Surface.Tr.Handshake
