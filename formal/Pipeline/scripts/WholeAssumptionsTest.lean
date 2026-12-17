import Lean.Util.CollectAxioms
import Pipeline.Surface.Tr.Whole.Records.BindingChecks
import Pipeline.Surface.Tr.Whole.Records.AssumptionControls

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.Assumptions.Controls
open _root_.Surface TypedTLA BindingChecks

#eval show Lean.CoreM Unit from do
  let audited := [``interleave,``expansion,``readings,``ignored,``requested,``otherwise,
    ``Installed.lookup,``ordered,``empty,``collect,``completeWithAssumptions,
    ``assumptionsComplete,``factor,``ClosedPreserves.sound,``observations,``assumptionsPreserved,
    ``Scalar.Leaf.translate,``Scalar.Left.translate,``Scalar.Formula.translate,``Scalar.preserves,
    ``ValueCoverageA.segment,``discardPreserves,``rejectsDiscard,``oneSites,``rejectsOneOmission]
  for thm in audited do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{thm} depends on {ax}"
  IO.println s!"Verified {audited.length} assumption axiom reports"

private def selectRoot (file : SourceFile) (st : Check.St) (x : SExpr) :
    Except String Occurrence := do
  let .mk (.path ⟨[id],sp⟩) value := x | throw "path"
  let [f] := functions file id.text | throw "source"
  if st.resClash.contains (none,0,sp.lo,sp.hi) then throw "conflicting request"
  let some (.fn k) := st.resAt.get? (0,sp.lo,sp.hi) | throw "site"
  unless k == id.text do throw "key"
  let some (d,0) := st.fnDefs.get? k | throw "definition unit"
  let some (.fn [] .bool) := st.callables.get? k | throw "signature"
  unless d.kind == .fn && d.selfParam.isNone && d.params.isEmpty && d.typeParams.isEmpty do
    throw "not closed"
  unless encFnItem f == encFnItem d do throw "declaration"
  return ⟨id,sp,value,f⟩

private def selectRequest (file : SourceFile) (st : Check.St) (es : Whole2.Entries) :
    Except String Request := do
  let settings := es.filter fun e => Check.modelKey e == "set assumptions"
  match settings with
  | [] => return .absent
  | [.set k (.mk (.seq xs) sp) s] => return .many k.span s sp (← xs.mapM (selectRoot file st))
  | [.set k x s] => return .single k.span s (← selectRoot file st x)
  | _ => throw "duplicate setting"

private def matchesSource (es : Whole2.Entries) (a : Request) :=
  let rest := Constants.requests es
  let actual := rest.filter fun e => Check.modelKey e == "set assumptions"
  actual.map encModelEntry == a.entry.map encModelEntry &&
    (actual.isEmpty || (rest.take 3).map Check.modelKey == ["set init","set next","set assumptions"])

private def verify (g : Graph) (m : String) (file : SourceFile) (st : Check.St)
    (mo : ModelItem) : Except String Request := do
  unless agrees st file mo do throw "recording"
  let a ← selectRequest file st mo.entries
  let (info,_) ← (Check.checkModelInfo g m true false).mapError (·.msg)
  unless matchesSource mo.entries a && info.assumptions == a.roots.map Occurrence.key do
    throw "source setting or ordered keys"
  return a

private def closed (st : Check.St) (key : String) : Cx := {st,unit := 0,fn := "",consts := [key]}
private def slotOK (st : Check.St) (b : Constants.Binding) : Bool := Id.run do
  let some d := st.consts.get? b.key | return false
  return b.item.name.text == b.key && b.item.value.isNone && d.unit == 0 && d.valueUnit == 0 &&
    d.fromModel && encItem (.const d.item) == encItem (.const b.item) &&
    d.value.map encExpr == some (encExpr b.value) && st.constTys.get? b.key == some b.ty

private def bindingsOK (f : SourceFile) (st : Check.St) (cs : List Constants.Binding) : Bool :=
  let keys := cs.map (·.key)
  let encode := fun (x : Nat × Atoms.Entry) => (x.1,encModelEntry x.2)
  let decls := Constants.declarations f
  !cs.isEmpty && keys.eraseDups == keys && keys.mergeSort == (decls.map (·.name.text)).mergeSort &&
    (Constants.bindings st.model.entries).map encode == cs.map (fun b => encode b.entry) &&
    cs.all (fun b => slotOK st b &&
      decls.any (fun d => encItem (.const d) == encItem (.const b.item)))

private def resolve (f : SourceFile) (st : Check.St) : Option (List Constants.Binding) :=
  (Constants.bindings st.model.entries).mapM fun (pos,e) => do
    let .const n v sp := e | none
    let item ← (Constants.declarations f).find? (·.name.text == n.text)
    let t ← st.constTys.get? n.text
    return ⟨pos,n,v,sp,item,t⟩

private def labelOK (cx : Cx) (id : Nat) : SExpr → Bool
  | .mk (.path ⟨[x],loc⟩) sp => Id.run do
    let some (.atom tid i) := cx.resAtRec cx.unit loc | return false
    let some ⟨_,.atoms labels⟩ := cx.st.types[tid]? | return false
    return sp == loc && tid == id && cx.tyAtRec cx.unit sp == some (.def_ id) &&
      labels[i]? == some x.text
  | _ => false

-- A necessary screen, never a declaration of coverage. Bound references
-- must themselves select another model binding. All bindings are screened.
private def valueOK (st : Check.St) (cs : List Constants.Binding) (b : Constants.Binding) : Bool := Id.run do
  let cx := closed st b.key
  unless cx.tyAtRec 0 b.value.sp == some b.ty do return false
  match b.value,b.ty with
  | .mk (.int _) _,.int | .mk (.bool _) _,.bool => return true
  | .mk (.set es) _,.set (.def_ id) =>
    let some ⟨_,.atoms _⟩ := cx.st.types[id]? | return false
    return es.all (labelOK cx id)
  | .mk (.path ⟨[x],loc⟩) sp,t =>
    if let some (.const key) := cx.resAtRec 0 loc then
      return sp == loc && key == x.text && cs.any (fun c => c.key == key && c.ty == t)
    let .def_ id := t | return false
    return labelOK cx id b.value
  | _,_ => return false

private def rejectMutations (file : SourceFile) (st : Check.St) (a : Request) :
    Except String Unit := do
  let .many k s v [x,y,z] := a | throw "repeated request"
  for bad in [[x,y],[x,x,y,z],[y,x,z],[z,y,x]] do
    if matchesSource st.model.entries (.many k s v bad) then throw "occurrence mutation"
  let key := x.key
  let f := x.decl
  let replace := fun (d : SFn) u => {st with fnDefs := st.fnDefs.insert key (d,u)}
  let tests := [("site",{st with resAt := st.resAt.erase (0,x.site.lo,x.site.hi)}),
    ("conflicting request",{st with resClash := st.resClash.insert (none,0,x.site.lo,x.site.hi)}),
    ("definition unit",replace f 1),
    ("signature",{st with callables := st.callables.insert key (.fn [] .int)}),
    ("not closed",replace {f with selfParam := some ⟨.move,x.site⟩} 0),
    ("declaration",replace {f with body := y.decl.body} 0)]
  for (why,bad) in tests do
    let .error actual := selectRoot file bad x.expr | throw s!"accepted {why}"
    unless actual == why do throw s!"expected {why}, saw {actual}"
  let some d := st.consts.get? "N" | throw "constant"
  let bad := {st with consts := st.consts.insert "N" {d with fromModel := false}}
  let some cs := resolve file st | throw "bindings"
  unless bindingsOK file st cs && !bindingsOK file bad cs do throw "binding provenance"
  let .mk [] (.mk (.binary .eq leaf _) _) _ := f.body | throw "comparison"
  let run := fun fuel => tr fuel .empty (fun _ => none) (x.cx st) leaf
  unless (run 5).toOption.isSome && (run 4).toOption.isNone do throw "fuel boundary"

  let .mk (.path p) _ := leaf | throw "read path"
  let clash := {st with resClash := st.resClash.insert (none,0,p.span.lo,p.span.hi)}
  if (sourceSites cs clash x).isSome then throw "conflicting constant read"
  let override := (x.key,0,p.span.lo,p.span.hi)
  let mono := {clash with monoRes := clash.monoRes.insert override (.const "N")}
  unless (sourceSites cs mono x).isSome do throw "wrong fallback conflict"
  let both := {mono with resClash := mono.resClash.insert (some x.key,0,p.span.lo,p.span.hi)}
  if (sourceSites cs both x).isSome then throw "conflicting instance read"

-- Use the exact traversal required by ValueCoverageA, including fuel.
private def sites (cs : List Constants.Binding) (st : Check.St) (r : Occurrence) :=
  (sourceSites cs st r).map fun xs => xs.map (fun s => (s.binding.key,s.fuel))

private def outcomesOK (g : Graph) (m : String) (st : Check.St) (a : Request) :
    Except String Unit := do
  let t ← trFull st
  let M := t.model.M
  let actual := outcomes M
  let yes := EvalRes.ok (.bool true)
  let no := EvalRes.ok (.bool false)
  let want : List EvalRes ← match m with
    | "absent" => do
      let .absent := a | throw "not absent"
      pure []
    | "empty" => do
      let .many _ _ _ [] := a | throw "not empty"
      pure []
    | "single" => do
      let .single .. := a | throw "not single"
      pure [yes]
    | "singleton" => do
      let .many _ _ _ [_] := a | throw "not singleton"
      pure [no]
    | "repeated" => pure [yes,yes,yes]
    | "false_first" => pure [yes,no,.err]
    | "fault_first" => pure [yes,.err,no]
    | "scopes" => pure [yes,yes]
    | _ => throw "unknown sibling"
  unless actual == want do throw s!"target {repr actual}"
  let some f := g.files.head? | throw "file"
  let some cs := resolve f st | throw "bindings"
  let src := sourceResults Scalar.observe g m
  if m == "scopes" then
    let accepts := fun st' (claims : List (List (String × Nat))) => a.roots.mapM (sites cs st') == some claims
    let claims := [[],[("N",989)]]
    unless accepts st claims && src.isNone do throw "shadow or missing transitive read"
    if accepts st [[],[]] || accepts st [[("N",989)],[]] then throw "omitted or misassigned read"
    let some (callee,0) := st.fnDefs.get? "one" | throw "callee"
    let .mk [] (.mk (.binary .eq (.mk (.path p) _) _) _) _ := callee.body | throw "read"
    let stale := {st with resAt := st.resAt.erase (0,p.span.lo,p.span.hi)}
    if accepts stale claims then throw "missing transitive resolution"
    return
  unless src == some want do throw "source observation"
  for r in a.roots do
    let expected := match r.key with
      | "always_true" => []
      | "boom" => [("N",991)]
      | _ => [("N",994)]
    unless sites cs st r == some expected do throw s!"{r.key}: wrong source reads"
  if m == "repeated" then
    unless a.roots.mapM (sites cs st) == some (List.replicate 3 [("N",994)]) do
      throw "multiplicity"
    let [x,y,z] := M.assumes | throw "target length"
    unless x == y && y == z do throw "distinct target expressions"
    rejectMutations f st a
  let first := actual.zipIdx.find? fun (r,_) => !isTrue r
  let failure := match m with
    | "singleton" => some (no,0)
    | "false_first" => some (no,1)
    | "fault_first" => some (EvalRes.err,1)
    | _ => none
  unless first == failure && Witness.clean M [] == failure.isNone do throw "first failure"
  let tree := Tree.ofList (M.evA (fun _ => none) M.init).1
  unless checkGlobalC { M with assumes := [] } tree && checkGlobalC M tree == failure.isNone do
    throw "assumption verdict with all initial states covered"

private def exercise (g : Graph) (m : String) (named bad : Bool) : Except String Unit := do
  let some f := g.files.head? | throw "entry"
  let [mo] := modelsNamed f m | throw "model"
  let st ← Front.run g m
  let a ← verify g m f st mo
  if !m.startsWith "check_" then
    outcomesOK g m st a
    return
  let [_,_,_,.set setting (.mk (.seq [_,.mk (.path p) _,_]) _) _] :=
    Constants.requests mo.entries | throw "test setting"
  unless m == "check_" ++ setting.text && a.roots.map Occurrence.key == ["one"] do
    throw "wrong control"
  let some (.def_ id) := st.stateTy | throw "state"
  let some (fn,0) := st.fnDefs.get? "State::bad" | throw "definition"
  unless (if named then fn.selfParam.isNone && fn.params.length == 1
    else fn.selfParam.isSome && fn.params.isEmpty) do throw "parameter"
  let some (.fn [.def_ arg] ret) := st.callables.get? "State::bad" | throw "signature"
  unless arg == id && ret == (if bad then .int else .bool) do throw "type"
  let old := (Constants.requests mo.entries).filter (fun e => Check.modelKey e != "set assumptions")
  unless settingsOK g st old do throw "old site screen"
  match BodyLimits.roots st with
  | .ok rs => unless !bad && rs.tests.length == 3 do throw "signature accepted"
  | .error e =>
    unless bad && e.kind == .predicateSignature && e.unit == 0 && e.key == "State::bad" &&
      e.span == p.span do throw "signature diagnostic"

def fixture (path : String) (named bad : Bool) : IO Unit := do
  let g ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path) >>= decodeGraph)
  unless g.models == ["absent","empty","single","singleton","repeated","false_first",
    "fault_first","scopes","check_invariants","check_constraints"] do
    throw (IO.userError "fixture inventory")
  for m in g.models do
    if (bad && !named) || m.startsWith "check_" then
      IO.ofExcept ((exercise g m named bad).mapError fun s => s!"{m}: {s}")


-- Keep the first refusal after removing only the admitted setting.
-- For a range also record the first screen reached if the bound is ignored.
private def nextWall (g : Graph) (f : SourceFile) (st : Check.St) (onlyAtoms : Bool)
    (expected : List String) : Except String String := do
  let rest := (Constants.requests st.model.entries).filter (fun e => Check.modelKey e != "set assumptions")
  let remaining := rest.map Check.modelKey
  if let some extra := remaining.find? (fun k => !expected.contains k) then return extra
  if remaining != expected then return "order"
  let stop := fun (why : String) => if st.boundExprs.isEmpty then why else "range bounds / " ++ why
  if (Atoms.bindings st.model.entries).isEmpty then
    unless (Atoms.declarations f).isEmpty && st.atomBases.isEmpty do return stop "atom declarations"
  else unless domains st f do return stop "atom tables"
  let bindings ← if onlyAtoms then do
    unless (Constants.bindings st.model.entries).isEmpty && (Constants.declarations f).isEmpty do throw "constants"
    pure (some [])
  else pure (resolve f st)
  let some cs := bindings | return stop "declaration"
  unless onlyAtoms || bindingsOK f st cs do return stop "constant inventory"
  unless settingsOK g st rest do return stop "context or sites"
  unless cs.all (valueOK st cs) do return stop "value"
  let some (.def_ id) := st.stateTy | return stop "record shape"
  if onlyAtoms then
    let some ⟨_,.struct [⟨_,.def_ tid⟩]⟩ := st.types[id]? | return stop "record shape"
    let some ⟨_,.atoms _⟩ := st.types[tid]? | return stop "record shape"
  else
    let some ⟨_,.struct [⟨_,.int⟩]⟩ := st.types[id]? | return stop "record shape"
  throw "layout candidate needs review"

structure Count where
  total : Nat := 0
  first : Nat := 0
  afterAtoms : Nat := 0
  advanced : Nat := 0
  mixed : Nat := 0
  onlyAtoms : Nat := 0
  calls : Nat := 0
  tests : Nat := 0
  rows : List String := []

private def tally (g : Graph) (m : String) (c : Count) : Except String Count := do
  let some f := g.files.head? | throw "entry"
  let [mo] := modelsNamed f m | throw "missing model"
  let c := { c with total := c.total + 1 }
  if !(references mo).isEmpty then return c
  unless f.path == g.entry && g.models.contains m do throw "identity"
  let keys := mo.entries.map Check.modelKey
  if mo.base.isSome || keys.count "set init" != 1 || keys.count "set next" != 1 then return c
  let optional := ["set constraints","set invariants","set deadlock"]
  let expected := ["set init","set next"] ++ optional.filter (fun k => keys.contains k)
  let extras := keys.filter (fun k => !expected.contains k)
  let some first := extras.head? | return c
  let some nonAtom := extras.find? (fun k => !k.startsWith "atoms ") | return c
  let mixed := first.startsWith "atoms "
  let isConst := nonAtom.startsWith "const "
  let c := if !isConst then c else if mixed then { c with afterAtoms := c.afterAtoms + 1 }
    else { c with first := c.first + 1 }
  let rest := Constants.requests mo.entries
  if (rest.map Check.modelKey).find? (fun k => !expected.contains k) != some "set assumptions" then
    return c
  unless isConst || mixed do throw "new cohort"
  let st ← Front.run g m
  let a ← verify g m f st mo
  let .many .. := a | throw "sequence"
  let roots ← (BodyLimits.roots st).mapError (fun e => s!"{repr e}")
  let tests := rest.foldl (fun n e => match e with
    | .set k v _ => if ["constraints","invariants"].contains k.text then n + (Check.listOf v).length else n
    | _ => n) 0
  unless roots.tests.length == tests do throw "test occurrences"
  let group := if !isConst then "without" else if mixed then "atoms" else "first"
  let names := String.intercalate "," (a.roots.map Occurrence.key)
  let wall ← nextWall g f st (!isConst) expected
  let row := String.intercalate "\t" [group,g.entry,m,names,wall]
  return { c with
    rows := row :: c.rows, tests := c.tests + tests,
    advanced := c.advanced + (if isConst then 1 else 0),
    mixed := c.mixed + (if isConst && mixed then 1 else 0),
    onlyAtoms := c.onlyAtoms + (if isConst then 0 else 1),
    calls := c.calls + (if isConst then a.roots.length else 0) }

def recount (graphs baseline : String) : IO Unit := do
  let mut c : Count := {}
  for line in ← IO.FS.lines graphs do
    let g ← IO.ofExcept (Lean.Json.parse line >>= decodeGraph)
    for m in g.models do
      c ← IO.ofExcept ((tally g m c).mapError fun s => s!"{g.entry} {m}: {s}")
  let expected := (← IO.FS.lines baseline).toList
  unless c.rows.mergeSort == expected.mergeSort do
    for r in c.rows do
      if !expected.contains r then IO.println s!"New {r}"
    for r in expected do
      if !c.rows.contains r then IO.println s!"Missing {r}"
    throw (IO.userError "assumption census changed")
  unless c.total == 264 && c.first == 64 && c.afterAtoms == 55 && c.advanced == 75 &&
    c.mixed == 36 && c.onlyAtoms == 3 && c.calls == 126 && c.tests == 161 do
    throw (IO.userError "cohort or occurrence count changed")
  IO.println "Assumptions 75/119 (39 first + 36 after atoms), 3 atom only, 0 new admissions"

end Pipeline.Surface.Tr.Fragment.Whole.Records.Assumptions.Controls

open Pipeline.Surface.Tr.Fragment.Whole.Records.Assumptions.Controls in
def main : List String → IO Unit
  | [graphs,baseline,selfInt,selfBool,namedInt,namedBool] => do
    fixture selfInt false true
    fixture selfBool false false
    fixture namedInt true true
    fixture namedBool true false
    IO.println "Checked ordered assumptions, outcomes, mutations and 8 predicate signatures"
    recount graphs baseline
  | _ => throw (IO.userError "expected graphs, baseline and four assumption fixtures")
