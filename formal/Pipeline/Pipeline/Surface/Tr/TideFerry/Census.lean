import Pipeline.Surface.Tr.TideFerry.Model
import Surface.Json

/-! Run the recording checker on the inventory graph and compare all
inputs to admitRecurring. Check the exact output again on four edits.
Each edit must translate and preserve the unrelated settings. -/

namespace Pipeline.Surface.Tr.TideFerry
open _root_.Surface TypedTLA
open RangeState (bin lookupTy)

private def recorded (st : Check.St) : Except String Unit := do
  unless st.model.entries.map encModelEntry == (entries "strongly_fair").map encModelEntry &&
      st.effects.isEmpty && st.fxOps.isEmpty && st.opaqueTys.isEmpty && st.monoTy.isEmpty &&
      st.monoRes.isEmpty && st.wantAt.isEmpty && st.monoWant.isEmpty do throw "unexpected context"
  let some ⟨"Phase",.variant [⟨"Closed",[]⟩,⟨"Open",[]⟩,⟨"Across",[]⟩]⟩ := st.types[0]?
    | throw "phase constructors"
  let some ⟨"State",.struct [⟨"phase",.def_ 0⟩]⟩ := st.types[1]? | throw "state field"
  unless st.typeUnits[1]? == some 0 && st.stateTy == some (.def_ 1) do throw "state"
  for f in methods.items do
    let some (fn,0) := st.fnDefs.get? ("State::" ++ f.name.text) | throw s!"missing {f.name.text}"
    unless encFnItem fn == encFnItem f do throw s!"changed {f.name.text}"
  for k in ["State::turn","State::sail"] do
    let some (.action [.def_ 1] (.def_ 1)) := st.callables.get? k | throw s!"signature of {k}"
  for (sp,k) in [(initRef.sp,"State::init"),(nextRef.sp,"State::next"),(stopRef.sp,"State::across"),
      (⟨655,659⟩,"State::turn"),(⟨668,672⟩,"State::sail"),(⟨907,918⟩,"State::turn"),
      (⟨935,946⟩,"State::sail")] do
    let some (.fn name) := st.resAt.get? (0,sp.lo,sp.hi) | throw s!"missing resolution for {k}"
    unless name == k do throw s!"expected {k}, found {name}"
  unless (st.resAt.get? (0,968,992)).isNone && (st.resAt.get? (0,785,798)).isNone do
    throw "expected qualified temporal references"
  let reads := fun (xs : List Span) (ty : Check.Ty) => xs.all fun sp => lookupTy st sp == some ty
  unless reads [initBody.sp,turnBody.sp,sailBody.sp,⟨400,404⟩,⟨552,556⟩,⟨448,452⟩,⟨710,714⟩]
      (.def_ 1) do throw "record types"
  unless reads [toggle.sp,⟨400,410⟩,⟨414,420⟩,⟨552,562⟩,⟨566,570⟩,⟨448,458⟩,
      ⟨462,468⟩,⟨710,720⟩,⟨724,730⟩] (.def_ 0) do throw "phase types"
  for (lo,hi,i) in [(339,345,0),(595,601,2),(471,475,1),(485,491,0),
      (414,420,2),(566,570,1),(462,468,0),(724,730,2)] do
    let some (.ctor (.def_ 0) n) := st.resAt.get? (0,lo,hi) | throw s!"missing phase at {lo}"
    unless n == i do throw s!"wrong phase at {lo}"

private inductive Edit where
  | original | weakSail | noTerminal | alwaysAcross | reversedGuard
  deriving BEq

private def retained (t : TFull) (edit := Edit.original) : Bool := Id.run do
  let .sum .bool (.sum .bool .bool) := t.model.S | return false
  let some [] := t.inductiveInv | return false
  let .ok [] := t.rankings | return false
  let sailAction := if edit == .reversedGuard then
      (Ta.req (Tm.not (Tm.eq here openT)) (Ta.ret acrossT)).a else sailT.a
  let expected := { target with
    next := .any [turnT.a,sailAction],
    fairness := [⟨false,turnT.a⟩,⟨edit != .weakSail,sailAction⟩],
    terminal := if edit == .noTerminal then none else some doneT.e }
  let name := if edit == .noTerminal then none else some "across"
  unless t.model.M == expected && !t.assumptionsOnly && t.state == "State" &&
      t.invNames.isEmpty && t.stabs.isEmpty && t.propErrs.isEmpty && t.ignored.isEmpty &&
      t.leads.isEmpty && t.constraintNames.isEmpty && t.stepConstraintNames.isEmpty &&
      t.stepPropNames.isEmpty && t.terminalName == name do return false
  let [("eventually_across",p)] := t.props | return false
  match p.φ with
  | .eventually (.state e) => return edit != .alwaysAcross && e == doneT.e
  | .always (.state e) => return edit == .alwaysAcross && e == doneT.e
  | _ => return false

def observe (g : _root_.Surface.Graph) : Except String Unit := do
  let [file] := g.files | throw "file count"
  let [_,_,.impl impl,.model m,.model other] := file.ast.items | throw "ferry declarations"
  unless encGraph g == encGraph (source other g.lowered) do throw "ferry source mismatch"
  recorded (← Front.run g "recurring_windows")
  unless retained (← accept g "recurring_windows") do throw "ferry retention"
  let check := fun (i : Nat) (item : _root_.Surface.Item) (edit : Edit) (msg : String) => do
    let changed := { g with files := [{ file with ast := ⟨file.ast.items.set i item⟩ }] }
    let t ← accept changed "recurring_windows"
    unless retained t edit && !retained t do throw msg
  check 3 (.model { m with entries := entries "weakly_fair" }) .weakSail "sail fairness"
  check 3 (.model { m with entries := m.entries.dropLast }) .noTerminal "missing terminal"
  let always := unary "always" ⟨774,784⟩ ⟨774,799⟩ inProp
  let prop := { propFn with body := .mk [] always ⟨772,801⟩ }
  check 2 (.impl { impl with items := impl.items.set 5 prop }) .alwaysAcross "temporal operator"
  let reversed := bin .ne (field ⟨552,556⟩ ⟨557,562⟩ ⟨552,562⟩) (tag "Open" ⟨566,570⟩) ⟨552,570⟩
  let fn := { sailFn with body := .mk [.require reversed ⟨544,571⟩] sailBody ⟨534,609⟩ }
  check 2 (.impl { impl with items := impl.items.set 2 fn }) .reversedGuard "sail in next and fairness"

def census (input : String) : IO Unit := do
  let mut total := 0
  let mut admitted := []
  for line in ← IO.FS.lines input do
    let g ← IO.ofExcept (Lean.Json.parse line >>= decodeGraph)
    for m in g.models do
      total := total + 1
      if g.entry == "examples/tide_ferry.spock" && m == "recurring_windows" then
        IO.ofExcept (observe g)
        admitted := (g.entry ++ " " ++ m) :: admitted
  unless total == 264 && admitted.length == 1 do
    throw <| IO.userError s!"unexpected ferry census: {admitted} of {total}"
  IO.println s!"{total} models, {admitted.length} tide ferry instance: {admitted}"
  IO.println "Rejected weak sail, missing terminal, always instead of eventually and reversed sail guard"

end Pipeline.Surface.Tr.TideFerry
