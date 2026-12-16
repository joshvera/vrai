import Pipeline.Surface.Tr.LiveClock.Model
import Surface.Json

/-! A separate executable check of the parser graph, the theorem premises,
and the exact output. Mutations must reach translation with one change. -/

namespace Pipeline.Surface.Tr.LiveClock
open _root_.Surface TypedTLA RangeState RangeState.Clock

private def recorded (st : Check.St) : Except String Unit := do
  unless st.model.entries.map encModelEntry == (entries "weakly_fair").map encModelEntry &&
      st.effects.isEmpty && st.fxOps.isEmpty && st.opaqueTys.isEmpty && st.monoTy.isEmpty &&
      st.monoRes.isEmpty && st.wantAt.isEmpty && st.monoWant.isEmpty do throw "unexpected context"
  let some ⟨"State",.struct [⟨"hr",.range "1" "12"⟩]⟩ := st.types[0]? | throw "range field"
  unless st.typeUnits[0]? == some 0 && st.stateTy == some (.def_ 0) do throw "state"
  for (n,s) in [(1,bounds.lower),(12,bounds.upper)] do
    let some (e,0,false) := st.boundExprs.get? (toString n) | throw "missing bound"
    unless encExpr e == encExpr (lit n s) && lookupTy st s == some .int do throw "bound"
  for f in [plan.initFn,plan.nextFn,alwaysTick,allTimes,helper] do
    let some (fn,0) := st.fnDefs.get? (key bounds f) | throw s!"missing {f.name.text}"
    unless encFnItem fn == encFnItem f do throw s!"changed {f.name.text}"
  let some (.action [.def_ 0] (.def_ 0)) := st.callables.get? "State::next" | throw "next type"
  let some (.fn [.def_ 0,.def_ 0] .bool) := st.callables.get? "State::hc_nxt" | throw "method type"
  for (sp,k) in [(plan.firstRef.ref,"State::init"),(plan.nextRef.ref,"State::next"),
      (fairRef.ref,"State::next"),(⟨1126,1132⟩,"State::hc_nxt")] do
    let some (.fn name) := st.resAt.get? (0,sp.lo,sp.hi) | throw s!"missing resolution for {k}"
    unless name == k do throw s!"expected {k}, found {name}"
  unless (st.resAt.get? (0,1787,1805)).isNone && (st.resAt.get? (0,1815,1831)).isNone do
    throw "expected qualified temporal references"
  for (sp,x) in [(lhs.base,"next"),(earlier.base,"s"),(later.base,"next"),(hour.base,"s"),
      (recv.sp,"s"),(arg.sp,"next"),(⟨1359,1360⟩,"n")] do
    let some (.local_ name) := st.resAt.get? (0,sp.lo,sp.hi) | throw s!"unbound {x}"
    unless name == x do throw s!"expected {x}, found {name}"
  unless (context st bounds plan.initFn).patTyRec 0 init.name == some .int &&
      (context st bounds allTimes).patTyRec 0 hours.pat.sp == some .int do throw "binder type"
  let reads := fun (xs : List Span) (ty : Check.Ty) => xs.all fun sp => lookupTy st sp == some ty
  unless reads [init.lo,init.hi,⟨1297,1298⟩,⟨1301,1303⟩,⟨1359,1360⟩] .int &&
      reads [init.record,recv.sp] (.def_ 0) && reads [invoke.sp,changed.sp] .bool do
    throw "initializer or closure types"
  for t in [plan.next,helperRhs] do
    unless reads [t.record,t.test.base,t.value.base] (.def_ 0) &&
        reads [t.test.outer,t.value.outer] bounds.range &&
        reads [t.limit,t.one,t.reset,t.ite] .int do throw "successor types"
  for s in [lhs,later,earlier,hour] do
    unless reads [s.base] (.def_ 0) && reads [s.outer] bounds.range do throw "projection types"

private def retained (t : TFull) (strong := false) (limit domainHi : Int := 12) : Bool := Id.run do
  let .int := t.model.S | return false
  let some [inv] := t.inductiveInv | return false
  let .ok [] := t.rankings | return false
  let expected := { target with fairness := [⟨strong,plan.successor.a⟩] }
  unless t.model.M == expected && inv.e == bounds.invariant.e && !t.assumptionsOnly &&
      t.state == "State" && t.invNames == [typesName] && t.stabs.isEmpty && t.propErrs.isEmpty &&
      t.ignored.isEmpty && t.leads.isEmpty && t.constraintNames.isEmpty &&
      t.stepConstraintNames.isEmpty && t.stepPropNames.isEmpty && t.terminalName.isNone do
    return false
  let [("always_tick",a),("all_times",b)] := t.props | return false
  let .always (.eventually (.step (.and
      (.letIn "State::hc_nxt.next" (.var "next") (.eq (.var "State::hc_nxt.next")
        (.ite (.not (.eq (.var "self") (.intLit k))) (.add (.var "self") (.intLit 1)) (.intLit 1))))
      (.not (.eq (.var "next") (.var "self")))))) := a.φ | return false
  let .all "all_times.n" (.rangeSet (.intLit 1) (.intLit hi))
    (.always (.eventually (.state (.eq (.var "self") (.var "all_times.n"))))) := b.φ
    | return false
  return k == limit && hi == domainHi

def observe (g : _root_.Surface.Graph) : Except String Unit := do
  unless encGraph g == encGraph (source g.lowered) do throw "live source mismatch"
  recorded (← Front.run g "live")
  unless retained (← accept g "live") do throw "live retention"
  let [file] := g.files | throw "file count"
  let [_,.impl impl,_,_,.model m] := file.ast.items | throw "clock declarations"
  let replace := fun (i : Nat) (item : _root_.Surface.Item) =>
    { g with files := [{ file with ast := ⟨file.ast.items.set i item⟩ }] }
  let strong ← accept (replace 4 (.model { m with entries := entries "strongly_fair" })) "live"
  unless retained strong true && !retained strong do throw "weak and strong fairness confused"
  -- Change only hc_nxt, leaving the next action and its fairness untouched.
  let step := bin .eq (lhs.after bounds "next") (helperRhs.body { bounds with hi := 11 }) ⟨719,773⟩
  let fn := { helper with body := .mk [] step ⟨709,779⟩ }
  let tick ← accept (replace 1 (.impl { impl with items := impl.items.set 2 fn })) "live"
  unless retained tick false 11 12 && !retained tick do throw "helper guard not distinguished"
  let q := quantified { hours with hi := .lit 11 ⟨1301,1303⟩ }
  let narrowed := { allTimes with body := .mk [] q ⟨1278,1380⟩ }
  let times ← accept (replace 1 (.impl { impl with items := impl.items.set 5 narrowed })) "live"
  unless retained times false 12 11 && !retained times do throw "property domain not distinguished"

/-- Run on the same inventory-filtered graphs as the range and Whole2
checks. Count the exact model key once, including its file and siblings. -/
def census (input : String) : IO Unit := do
  let mut total := 0
  let mut admitted := []
  for line in ← IO.FS.lines input do
    let g ← IO.ofExcept (Lean.Json.parse line >>= decodeGraph)
    for m in g.models do
      total := total + 1
      if g.entry == "specs/hour_clock.spock" && m == "live" then
        IO.ofExcept (observe g)
        admitted := (g.entry ++ " " ++ m) :: admitted
  unless total == 264 && admitted.length == 1 do
    throw <| IO.userError s!"unexpected live census: {admitted} of {total}"
  IO.println s!"{total} models, {admitted.length} live clock instance: {admitted}"
  IO.println "Rejected strong fairness, hc_nxt guard 11 and all_times domain 1..=11 separately"

end Pipeline.Surface.Tr.LiveClock
