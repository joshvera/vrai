import Pipeline.Surface.Tr.RangeState.Clock
import Surface.Json

/-! Experimental #248. Run against parser graphs. Check the two concrete
instances' source and recording hypotheses before observing the translation.
These observations are separate from the kernel theorems. -/

namespace Pipeline.Surface.Tr.RangeState.Clock
open _root_.Surface TypedTLA

private def found (st : Check.St) (r : Ref) (f : SFn) : Bool := Id.run do
  let some (.fn k) := st.resAt.get? (0,r.ref.lo,r.ref.hi) | return false
  let some (d,0) := st.fnDefs.get? k | return false
  return k == key bounds f && encFnItem d == encFnItem f

private def bound (st : Check.St) (n : Int) (sp : Span) : Bool := Id.run do
  let some (e,0,false) := st.boundExprs.get? (toString n) | return false
  return encExpr e == encExpr (lit n sp) && lookupTy st sp == some .int

private def tables (p : Plan) (st : Check.St) : Except String Unit := do
  unless st.model.entries.map encModelEntry == p.entries.map encModelEntry &&
      st.effects.isEmpty && st.opaqueTys.isEmpty && st.wantAt.isEmpty &&
      st.monoTy.isEmpty && st.monoWant.isEmpty do throw "unexpected settings or context"
  let some ⟨"State",.struct [⟨"hr",.range "1" "12"⟩]⟩ := st.types[0]? | throw "range schema"
  unless st.typeUnits[0]? == some 0 && st.stateTy == some (.def_ 0) &&
      bound st 1 bounds.lower && bound st 12 bounds.upper do throw "range bounds"
  unless found st p.firstRef p.initFn && found st p.nextRef p.nextFn do throw "actions"
  unless (context st bounds p.initFn).patTyRec 0 init.name == some .int do throw "binder"
  let reads := fun (xs : List Span) (ty : Check.Ty) => xs.all fun sp => lookupTy st sp == some ty
  unless reads [init.lo,init.hi,next.limit,next.one,next.reset,next.ite] .int &&
      reads [init.record,next.record,next.test.base,next.value.base] (.def_ 0) &&
      reads [next.test.outer,next.value.outer] bounds.range do throw "action types"
  if let some e := p.edge then
    let a := e.body
    let some (.local_ x) := (e.cx st bounds).resAtRec 0 a.next.base | throw "parameter"
    unless x == a.param && found st e.site (e.fn bounds) &&
        reads [a.next.base,a.now.base] (.def_ 0) && reads [a.next.outer,a.now.outer] bounds.range &&
        reads [a.modulus,a.rem,a.increment,a.add] .int do throw "step predicate"

private def invariant (upper : Int) : List TypedTLA.Expr → Bool
  | [.mem (.var "self") (.rangeSet (.intLit 1) (.intLit hi))] => hi == upper
  | _ => false

private def retained (p : Plan) (t : TFull) (modelHi : Int := 12) (inductiveHi : Int := 12) : Bool := Id.run do
  let m := t.model.M
  let .int := t.model.S | return false
  let .oneOf "init.hr" (.rangeSet (.intLit 1) (.intLit 12)) (.ret (.var "init.hr")) := m.init
    | return false
  let .ret (.ite (.not (.eq (.var "self") (.intLit 12)))
      (.add (.var "self") (.intLit 1)) (.intLit 1)) := m.next | return false
  let some inv := t.inductiveInv | return false
  let .ok [] := t.rankings | return false
  unless invariant modelHi m.invs && invariant inductiveHi (inv.map (·.e)) && m.cfg == elabCfg &&
      m.assumes.isEmpty && m.deadlock && m.fairness.isEmpty && m.constraints.isEmpty &&
      m.stepConstraints.isEmpty && m.terminal.isNone && !t.assumptionsOnly && t.state == "State" &&
      t.invNames == [typesName] && t.stabs.isEmpty && t.props.isEmpty && t.propErrs.isEmpty &&
      t.ignored.isEmpty && t.leads.isEmpty && t.constraintNames.isEmpty &&
      t.stepConstraintNames.isEmpty && t.terminalName.isNone do return false
  match p.edge,t.stepPropNames,m.stepProps with
  | none,[],[] => return true
  | some _,["hc_nxt2"],[.eq (.var "next") (.add (.mod (.var "self") (.intLit 12)) (.intLit 1))] =>
    return true
  | _,_,_ => return false

def observe (g : _root_.Surface.Graph) : Except String (List String) := do
  let [f] := g.files | throw "file count"
  let [.struct state,.impl impl,_,_,.model live] := f.ast.items | throw "clock items"
  let _ :: _ :: other :: _ :: rest := impl.items | throw "clock methods"
  unless encGraph g == encGraph (graph ⟨other,rest,live,g.lowered⟩) do throw "clock graph mismatch"
  let mut passed := []
  for (m,p) in [("hc",hc),("hc2",hc2)] do
    let st ← Front.run g m
    tables p st
    unless retained p (← accept g m) do throw s!"{m} retention"
    passed := passed ++ [g.entry ++ " " ++ m]
  -- A well-typed mutation must reach translation and fail retention.
  let changed := bin .eq (prop.body.next.after bounds "next")
    (bin .add (bin .rem (prop.body.now.now bounds) (lit 12 prop.body.modulus) prop.body.rem)
      (lit 2 prop.body.increment) prop.body.add) prop.body.eq
  let fn := { prop.fn bounds with body := .mk [] changed prop.header.body }
  let items := f.ast.items.set 1 (.impl { impl with items := impl.items.set 3 fn })
  let mutant := { g with files := [{ f with ast := ⟨items⟩ }] }
  let t ← accept mutant "hc2"
  let [.eq (.var "next") (.add (.mod (.var "self") (.intLit 12)) (.intLit 2))] := t.model.M.stepProps
    | throw "mutation missing from translated predicate"
  if retained hc2 t then throw "retained a changed step predicate"
  -- Change only the field declaration. The initializer and both step bodies
  -- still mention 12, so the two invariant lists must account for the rejection.
  let [field] := state.fields | throw "expected one clock field"
  let .mk (.range lo (.mk (.int 12) hi) true) sp := field.ty | throw "expected 1..=12"
  let narrower := { field with ty := .mk (.range lo (lit 11 hi) true) sp }
  let items := f.ast.items.set 0 (.struct { state with fields := [narrower] })
  let narrowed := { g with files := [{ f with ast := ⟨items⟩ }] }
  for (m,p) in [("hc",hc),("hc2",hc2)] do
    let out ← accept narrowed m
    unless retained p out 11 11 do throw s!"{m} expected only the two bounds to change"
    if retained p out 12 11 then throw s!"{m} retained the original model bound"
    if retained p out 11 12 then throw s!"{m} retained the original inductive bound"
    if retained p out then throw s!"{m} retained the original range"
  return passed

/-- Count just the instances witnessed here. Fail closed on a missing,
duplicate or changed graph, or if a model fails the recording front end. -/
def census (input inventory : String) : IO Unit := do
  let mut pending : Std.HashSet String := {}
  for line in (← IO.FS.lines inventory).drop 1 do
    let k ← IO.ofExcept (Lean.Json.parse line >>= (·.getObjValAs? String "model"))
    if pending.contains k then throw <| IO.userError s!"duplicate inventory row {k}"
    pending := pending.insert k
  let total := pending.size
  unless total == 264 do throw <| IO.userError s!"expected 264 models, got {total}"
  let mut graphs := 0
  let mut admitted := []
  for line in ← IO.FS.lines input do
    let g ← IO.ofExcept (Lean.Json.parse line >>= decodeGraph)
    graphs := graphs + 1
    for m in g.models do
      let k := g.entry ++ " " ++ m
      unless pending.contains k do throw <| IO.userError s!"unexpected model {k}"
      pending := pending.erase k
      let _ ← IO.ofExcept (Front.run g m)
    if g.entry == "specs/hour_clock.spock" then
      admitted := admitted ++ (← IO.ofExcept (observe g))
  unless pending.isEmpty do throw <| IO.userError s!"missing models {pending.toList}"
  unless admitted.length == 2 do throw <| IO.userError "clock count"
  IO.println "Rejected hc2 step predicate mutation (+2)"
  IO.println "Rejected 1..=11 in model.invs and inductiveInv independently for hc and hc2"
  IO.println s!"{graphs} graphs, {total} models, {admitted.length} range instances: {admitted}"

end Pipeline.Surface.Tr.RangeState.Clock
