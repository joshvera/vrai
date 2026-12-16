import Pipeline.Surface.Tr.SumsEven.Model
import Surface.Json

/-! Parser and recording observations are executable checks, separate from
the conditional kernel result. Count only the original inventory graph. -/

namespace Pipeline.Surface.Tr.SumsEven
open _root_.Surface TypedTLA RangeState

private def found (st : Check.St) (sp : Span) (fn : SFn) : Bool := Id.run do
  let some (.fn key) := st.resAt.get? (0,sp.lo,sp.hi) | return false
  let some (f,0) := st.fnDefs.get? key | return false
  return key == fn.name.text && encFnItem f == encFnItem fn

private def recordings (st : Check.St) : Except String Unit := do
  unless st.model.entries.map encModelEntry == mc.entries.map encModelEntry &&
      st.effects.isEmpty && st.wantAt.isEmpty && st.monoWant.isEmpty &&
      st.monoTy.isEmpty && st.monoRes.isEmpty && st.monoPat.isEmpty do
    throw "unexpected effective entries or recording context"
  unless integers.all (fun s => st.tyAt.get? (0,s) == some .int) &&
      st.patTy.get? (0,571,572) == some .int do throw "integer or binder type"
  let some ⟨c,0,some v,0,true⟩ := st.consts.get? "MAX_NAT" | throw "model constant"
  unless encItem (.const c) == encItem (.const decl) && encExpr v == encExpr mc.value do
    throw "MAX_NAT declaration or winning value"
  for s in [(448,455),(580,587)] do
    let some (.const "MAX_NAT") := st.resAt.get? (0,s) | throw "constant resolution"
  for s in [(370,371),(595,596),(599,600)] do
    let some (.local_ "x") := st.resAt.get? (0,s) | throw "local resolution"
  let some (.fn [.int] .bool) := st.callables.get? "even" | throw "helper signature"
  unless found st ⟨590,594⟩ mc.helper && found st ⟨668,686⟩ natural &&
      found st ⟨688,690⟩ t1 do throw "helper or assumption reference"

private def retained (t : TFull) (xs : List TypedTLA.Expr) (ignored : List String := []) :
    Bool := Id.run do
  let m := t.model.M
  let .bool := t.model.S | return false
  let .any [] := m.init | return false
  let .any [] := m.next | return false
  let .ok [] := t.rankings | return false
  return m.assumes == xs && m.cfg == elabCfg && m.deadlock && m.invs.isEmpty &&
    m.fairness.isEmpty && m.constraints.isEmpty && m.stepConstraints.isEmpty &&
    m.stepProps.isEmpty && m.terminal.isNone && t.assumptionsOnly && t.state.isEmpty &&
    t.invNames.isEmpty && t.stabs.isEmpty && t.props.isEmpty && t.propErrs.isEmpty &&
    t.ignored == ignored && t.leads.isEmpty && t.constraintNames.isEmpty &&
    t.stepConstraintNames.isEmpty && t.stepPropNames.isEmpty && t.terminalName.isNone &&
    t.inductiveInv.isNone

private def expected := (target mc.tests).assumes

/-- Each well-typed edit must reach accept, have the exact predicted change
and fail the original retention check. -/
private def changed (label : String) (g : _root_.Surface.Graph) (xs : List TypedTLA.Expr)
    (ignored : List String := []) : Except String Unit := do
  let t ← accept g "mc"
  unless retained t xs ignored do throw s!"{label}: unexpected translation"
  if retained t expected then throw s!"{label}: retained original"

private def replaceItem (i : Nat) (item : _root_.Surface.Item) : _root_.Surface.Graph :=
  let f := mc.file
  { mc.job.graph with files := [{ f with ast := ⟨f.ast.items.set i item⟩ }] }

private def changeT1 (q : _root_.Surface.Quant) (b : SBinder) (e : SExpr) :=
  let v : SExpr := .mk (.quant q [b] (.mk [] e ⟨588,603⟩)) ⟨567,603⟩
  replaceItem 3 (.fn { t1 with body := .mk [] v ⟨561,605⟩ })

/-- A child overrides a different inherited constant. Leaving it unset
must change both translated reads. Neither synthetic graph is counted. -/
private def overrideControl (smaller : Inputs) : Except String Unit := do
  let base := ident "base" ⟨720,724⟩
  let parent := { smaller.model with name := base }
  let fixture := fun entries =>
    let child := { mc.model with base := some base, entries }
    let items := mc.file.ast.items.take 4 ++ [.model parent,.model child]
    { mc.job.graph with
      models := ["base","mc"], lowered := [("base",none),("mc",none)],
      files := [{ mc.file with ast := ⟨items⟩ }] }
  let g := fixture mc.entries
  recordings (← Front.run g "mc")
  unless retained (← accept g "mc") expected do throw "child override lost"
  changed "inherited constant" (fixture mc.entries.tail) (target smaller.tests).assumes

def controls : Except String Unit := do
  let n := mc.lower.e
  let u := mc.universal.e
  let d := mc.domain.e
  let a := mc.applied.e
  let smaller := { mc with limit := 999999 }
  overrideControl smaller
  changed "constant at both reads" smaller.job.graph (target smaller.tests).assumes
  let strict := bin .gt (ref "MAX_NAT" ⟨448,455⟩) (lit 0 ⟨459,460⟩) ⟨448,460⟩
  changed "comparison" (replaceItem 2 (.fn { natural with body := .mk [] strict ⟨442,462⟩ }))
    [.lt (.intLit 0) (.intLit mc.limit),u]
  let div := bin .eq (bin .div (ref "x" ⟨370,371⟩) (lit 2 ⟨374,375⟩) ⟨370,375⟩)
    (lit 0 ⟨379,380⟩) ⟨370,380⟩
  changed "remainder" (replaceItem 1 (.fn { mc.helper with body := .mk [] div ⟨364,382⟩ }))
    [n,.forallIn "t1.x" d (.letIn "even.x" arg.e (.eq (.div (.var "even.x") (.intLit 2)) (.intLit 0)))]
  changed "quantifier" (changeT1 .exists_ binder call) [n,.existsIn "t1.x" d a]
  let exclusive : SBinder := .mk (.mk (.path (path "x" ⟨571,572⟩)) ⟨571,572⟩)
    (.in_ (.mk (.range (lit 0 ⟨576,577⟩) (ref "MAX_NAT" ⟨580,587⟩) false) ⟨576,587⟩)) ⟨571,587⟩
  changed "endpoint" (changeT1 .all exclusive call) [n,.forallIn "t1.x" smaller.domain.e a]
  let single : SExpr := .mk (.call (ref "even" ⟨590,594⟩) [.mk none (ref "x" ⟨595,596⟩)]) ⟨590,601⟩
  changed "call argument" (changeT1 .all binder single)
    [n,.forallIn "t1.x" d (.letIn "even.x" (.var "t1.x") mc.body.e)]
  let reversed := mc.entries.set 1 (.set (ident "assumptions" ⟨653,664⟩)
    (.mk (.seq [secondRef,firstRef]) ⟨667,691⟩) ⟨653,692⟩)
  changed "assumption order" (replaceItem 4 (.model { mc.model with entries := reversed })) [u,n]
  let extra := mc.entries ++ [.set (ident "expect" ⟨695,701⟩) (ref "ok" ⟨704,706⟩) ⟨695,707⟩]
  changed "ignored stateless request" (replaceItem 4 (.model { mc.model with entries := extra }))
    expected ["expect"]

def observe (g : _root_.Surface.Graph) : Except String String := do
  unless encGraph g == encGraph mc.job.graph do throw "sums_even graph mismatch"
  recordings (← Front.run g "mc")
  unless retained (← accept g "mc") expected do throw "sums_even retention"
  return g.entry ++ " mc"

end Pipeline.Surface.Tr.SumsEven
