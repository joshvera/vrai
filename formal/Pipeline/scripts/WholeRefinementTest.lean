import Lean.Util.CollectAxioms
import Surface.Json
import Pipeline.Surface.Tr.Whole.Paired.Racy
import Pipeline.Surface.Tr.Whole.Paired.Peterson

namespace Pipeline.Surface.Tr.Fragment.Whole.Paired.Controls
open _root_.Surface TypedTLA

#eval show Lean.CoreM Unit from do
  let names := [``Valid.expansion,``Valid.behavior,``complete,``Racy.admitted,``Peterson.admitted]
  for name in names do
    for ax in ← Lean.collectAxioms name do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
  IO.println s!"Verified {names.length} paired refinement axiom reports"

private def sameType (x y : Check.TypeDef) : Bool :=
  x.name == y.name && match x.kind,y.kind with
    | .struct a,.struct b => a.map (fun f => (f.name,f.ty)) == b.map (fun f => (f.name,f.ty))
    | .variant a,.variant b => a.map (·.name) == b.map (·.name) &&
        (a ++ b).all (·.fields.isEmpty)
    | _,_ => false

private def sameSig : Check.Callable → Check.Callable → Bool
  | .fn a r,.fn b t | .action a r,.action b t => a == b && r == t
  | _,_ => false

private def sameName : Check.Res → Check.Res → Bool
  | .fn k,.fn l | .local_ k,.local_ l => k == l
  | .ctor t i,.ctor u j => t == u && i == j
  | _,_ => false

private def sameBody (x y : SFn × Nat) := x.2 == y.2 && encFnItem x.1 == encFnItem y.1

private def agrees {α β : Type} [BEq α] [Hashable α]
    (table : Std.HashMap α β) (rows : List (α × β)) (same : β → β → Bool) : Bool :=
  table.size == rows.length && (rows.map Prod.fst).eraseDups.length == rows.length &&
    rows.all (fun (k,v) => (table.get? k).any (same v))

private def sites (st : Check.St) (r : Rows) : Bool :=
  st.wantAt.isEmpty && st.monoWant.isEmpty && st.monoTy.isEmpty &&
    st.monoPat.isEmpty && st.monoRes.isEmpty &&
    agrees st.tyAt r.terms (· == ·) && agrees st.patTy r.patterns (· == ·) &&
    agrees st.resAt r.names sameName

private def recorded (st : Check.St) (r : Rows) : Except String Unit := do
  unless st.stateTy == some (.def_ 1) && st.typeUnits == #[0,0,1,1] &&
      st.types.size == r.types.size && (st.types.zip r.types).all (fun (x,y) => sameType x y) &&
      st.effects.isEmpty && st.opaqueTys.isEmpty && st.fxOps.isEmpty do throw "layouts"
  unless agrees st.boundExprs r.bounds (fun (e,u,b) (f,v,c) =>
      encExpr e == encExpr f && u == v && b == c) do throw "range bounds"
  unless agrees st.fnDefs r.functions sameBody do throw "function bodies"
  unless agrees st.callables r.signatures sameSig do throw "signatures"
  unless sites st r do throw "term, pattern or resolution sites"

private def installed (st : Check.St) (u : Nat) (r : Whole2.Ref) : Bool := Id.run do
  let some (.fn key) := st.resAt.get? (u,r.pathSpan.lo,r.pathSpan.hi) | return false
  return key == r.key && (st.fnDefs.get? key).any (sameBody (r.decl,r.unit))

private def selected (g : _root_.Surface.Graph) (st : Check.St) (p : Source) : Except String Unit := do
  let some (file,mo,sp) := select? g p.name | throw "unique selection"
  let some dep := g.files[1]? | throw "missing unit 1"
  let [other] := specsNamed dep "main" | throw "unique imported spec"
  let .ok ((s,0),_) := (Check.findSpec p.q).run {st with cur := 0} | throw "entry spec"
  let .ok ((d,1),_) := (Check.findSpec p.specPath).run {st with cur := 0} | throw "imported spec"
  unless encItem (.spec sp) == encItem (.spec s) && encItem (.spec other) == encItem (.spec d) &&
      [p.root.first,p.root.later].all (installed st 0) &&
      [p.imported.first,p.imported.later].all (installed st 1) &&
      p.inv.toList.all (installed st 0) && p.via.decl.selfParam.isSome && p.via.decl.params.isEmpty &&
      (st.fnDefs.get? p.via.key).any (sameBody (p.via.decl,0)) &&
      (st.callables.get? p.via.key).any (sameSig (.fn [.def_ 1] (.def_ 3))) do
    throw "selected reference, declaration or mapping signature"
  unless st.units[0]?.map (·.path) == some file.path && st.units[1]?.map (·.path) == some dep.path &&
      mo.name.text == p.name && mo.base.isNone && encIdent st.model.name == encIdent mo.name &&
      encSpan st.model.span == encSpan mo.span &&
      [mo.entries,st.model.entries].all (fun es => es.map encModelEntry == p.entries.map encModelEntry) &&
      [sp,s].all (fun a => a.name.text == "main" && a.entries.map encModelEntry ==
        p.root.entries.map encModelEntry) &&
      [other,d].all (fun a => a.name.text == "main" && a.entries.map encModelEntry ==
        p.imported.entries.map encModelEntry) do throw "selected identities or entries"
  for (key,f,u) in p.rows.functions do
    let some src := g.files[u]? | throw "missing declaring unit"
    unless (src.ast.items.flatMap headers).any (fun z =>
        st.units[u]!.pre ++ headerKey z == key && encFnItem z.2 == encFnItem f) do
      throw s!"missing source declaration {key}"
  let #[ref] := st.refined | throw "expected one refinement"
  let settings := fun (r : Check.RefineRec) => r.settings.map fun (k,e) => (k,encExpr e)
  unless ref.unit == 1 && ref.state == .def_ 3 && ref.init == p.imported.first.key &&
      ref.next == p.imported.later.key && ref.map == p.via.key &&
      settings ref == settings p.recorded do throw "refinement record"

private def exactPair (t : TFull) (a : TRefined) (x : Target) : Bool := Id.run do
  let .ok [] := t.rankings | return false
  return t.model.M == x.model && t.model.S == x.S && !t.assumptionsOnly && t.state == "State" &&
    t.invNames == x.meaning.invNames && t.inductiveInv.map (·.map (·.e)) == some [x.generated] &&
    t.ignored == ["refines"] && t.stabs.isEmpty && t.props.isEmpty && t.propErrs.isEmpty &&
    t.leads.isEmpty && t.constraintNames.isEmpty && t.stepConstraintNames.isEmpty &&
    t.stepPropNames.isEmpty && t.terminalName.isNone && a.model.S == t.model.S &&
    a.model.M == t.model.M && a.S' == x.T && a.spec == x.spec && a.map.e == x.map

private def edit (g : _root_.Surface.Graph) (change : _root_.Surface.Item → _root_.Surface.Item) :=
  match g.files with
  | [] => g
  | f :: rest => { g with files := { f with ast := ⟨f.ast.items.map change⟩ } :: rest }

private def dropRequest (p : Source) (g : _root_.Surface.Graph) :=
  edit g fun
    | .model m => if m.name.text != p.name then .model m else
        .model { m with entries := m.entries.filter fun | .refines .. => false | _ => true }
    | i => i

private def changeMap (p : Source) (g : _root_.Surface.Graph) :=
  let mutate (f : SFn) : SFn := Id.run do
    if f.name.text != p.via.member.text then return f
    let .mk ss (.mk (.struct path ts [pc,(field,some (.mk _ loc))] base) sp) body := f.body
      | return f
    let out := _root_.Surface.Expr.mk (.struct path ts [pc,(field,some (.mk (.int 0) loc))] base) sp
    return { f with body := .mk ss out body }
  edit g fun
    | .impl i => .impl { i with items := i.items.map mutate }
    | i => i

private def witness (g : _root_.Surface.Graph) (p : Source) (x : Target) : Except String Unit := do
  let st ← Front.run g p.name
  selected g st p
  recorded st p.rows
  let t ← accept g p.name
  let a ← trRefine st 0
  unless exactPair t a x do throw "paired target"
  -- The required action must be resolved, even when its spelling is unchanged.
  let loc := p.root.first.pathSpan
  let missing := { st with resAt := st.resAt.erase (0,loc.lo,loc.hi) }
  if sites missing p.rows || (trFull missing).isOk then throw "missing action resolution"
  -- The concrete model alone cannot see a missing mapping body.
  let noMap := { st with fnDefs := st.fnDefs.erase p.via.key }
  unless (← trFull noMap).model.M == x.model do throw "mapping affected concrete model"
  if (trRefine noMap 0).isOk then throw "missing mapping resolution"
  let changed := changeMap p g
  let tc ← accept changed p.name
  let ac ← trRefine (← Front.run changed p.name) 0
  unless tc.model.M == x.model && tc.ignored == t.ignored && ac.spec == x.spec &&
      ac.map.e != x.map && !exactPair tc ac x do throw "changed mapping escaped comparison"
  let dropped := dropRequest p g
  let td ← accept dropped p.name
  let sd ← Front.run dropped p.name
  unless td.model.M == x.model && td.ignored.isEmpty && sd.refined.isEmpty &&
      !(trRefine sd 0).isOk do throw "dropped request escaped comparison"

def census (graphs : String) : IO Unit := do
  let mut keys := []
  let mut hits := []
  for line in ← IO.FS.lines graphs do
    let g ← IO.ofExcept (Lean.Json.parse line >>= decodeGraph)
    for m in g.models do
      let key := g.entry ++ " " ++ m
      if keys.contains key then throw <| IO.userError s!"duplicate model {key}"
      keys := key :: keys
      for (file,p,x) in [("specs/increment_racy.spock",Racy.source,Racy.target),
          ("specs/peterson.spock",Peterson.source,Peterson.target)] do
        if g.entry == file && m == p.name then
          if let .error msg := witness g p x then throw <| IO.userError s!"{key}: {msg}"
          hits := key :: hits
  unless keys.length == 264 && hits.length == 2 do
    throw <| IO.userError s!"unexpected paired refinement census {hits} of {keys.length}"
  IO.println s!"Paired refinements witnessed {hits.length}/{keys.length} {hits}"
  IO.println "Checked missing action and map resolutions, changed mapping and dropped refinement twice"

end Pipeline.Surface.Tr.Fragment.Whole.Paired.Controls

def main : List String → IO Unit
  | [graphs] => Pipeline.Surface.Tr.Fragment.Whole.Paired.Controls.census graphs
  | _ => throw <| IO.userError "expected inventory graphs"
