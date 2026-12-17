import Lean.Util.CollectAxioms
import Pipeline.Surface.Tr.Whole.Records.BindingChecks
import Pipeline.Surface.Tr.Whole.Records.ConstantExample

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.Constants.Controls
open _root_.Surface TypedTLA
open BindingChecks

#eval show Lean.CoreM Unit from do
  let audited := [``constantsComplete,``interleave,``expansion,``lookup,``readings,``ignored,
    ``Label.term,``Labels.terms,``Translated.dest,``Read.ofSource,``Source.sound,
    ``Walk.reads,``Predicate.reads,``collect,``initial,``siblings,
    ``Bounds.scan_iff,``BoundRead.path,``literalBounds,``literalBound,
    ``rejectsBound,``rejectsMissing,``rejectsDuplicate,``rejectsRequest,``rejectsDefinition,
    ``rejectsType,``rejectsShadow,``rejectsUseType,``rejectsLabel,
    ``rejectsActive,``rejectsOmission,``rejectsSilentPath,``rejectsFour,
    ``Siblings.Checked.frame,``Siblings.Checked.valid,``Siblings.Checked.initial,
    ``Siblings.Marks.source,``Siblings.Checked.coverage,``Siblings.Checked.reads]
  for thm in audited do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{thm} depends on {ax}"
  IO.println s!"Verified {audited.length} constant axiom reports"

private def slotOK (st : Check.St) (b : Binding) : Bool := Id.run do
  let some d := st.consts.get? b.key | return false
  return b.item.name.text == b.key && b.item.value.isNone && d.unit == 0 && d.valueUnit == 0 &&
    d.fromModel && encItem (.const d.item) == encItem (.const b.item) &&
    d.value.map encExpr == some (encExpr b.value) && st.constTys.get? b.key == some b.ty

private def bindingsOK (f : SourceFile) (st : Check.St) (cs : List Binding) : Bool :=
  let keys := cs.map (·.key)
  let encode := fun (x : Nat × Atoms.Entry) => (x.1,encModelEntry x.2)
  let decls := declarations f
  !cs.isEmpty && keys.eraseDups == keys && keys.mergeSort == (decls.map (·.name.text)).mergeSort &&
    (bindings st.model.entries).map encode == cs.map (fun b => encode b.entry) &&
    cs.all (fun b => slotOK st b &&
      decls.any (fun d => encItem (.const d) == encItem (.const b.item)))

private def resolve (f : SourceFile) (st : Check.St) : Option (List Binding) :=
  (bindings st.model.entries).mapM fun (pos,e) => do
    let .const n v sp := e | none
    let item ← (declarations f).find? (·.name.text == n.text)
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
private def valueOK (cx : Cx) (cs : List Binding) (b : Binding) : Bool := Id.run do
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

open Siblings
private abbrev empty : TyEnv := fun _ => none

private def observed (s : Site) : Bool := Id.run do
  let b := s.binding
  let cx := s.cx
  let some (.const key) := cx.resAtRec cx.unit s.sp | return false
  unless key == b.key && !cx.consts.contains key && slotOK cx.st b &&
      cx.tyAtRec cx.unit s.sp == some b.ty && b.ty == s.value.check &&
      Front.lay cx.st Front.layDepth b.ty == some s.value.layout do return false
  let .ok dest := trDest s.fuel .empty empty (own cx b) b.ty s.value.layout b.value | return false
  let .ok term := trPath (s.fuel+1) .empty empty cx s.sp | return false
  return term.ty == s.value.layout && term.tm.e == (s.value.term .empty empty).e &&
    dest.e == term.tm.e

-- Independent fixture oracle. Each fixture path occurs once. In particular
-- the two HUES sites come from different functions. Do not generalize this
-- set comparison to bodies with repeated calls or requests.
private def exactSites (st : Check.St) (sites : List Site) : Bool :=
  let recorded := st.resAt.toList.filterMap fun
    | (loc,.const key) => some (loc,key)
    | _ => none
  let listed := sites.map fun s => ((s.cx.unit,s.sp.lo,s.sp.hi),s.binding.key)
  recorded.length == listed.length && recorded.all listed.contains && sites.all observed

private def requestOK (st : Check.St) (q : Bool) :=
  (requests st.model.entries).map encModelEntry == (input st q).entries.map encModelEntry

private def observe (q : Bool) : Except String Unit := do
  let st ← Front.run graph (name q)
  let cs := constants q
  let ds := atoms q
  let b := limit q
  let p := input st q
  let some ⟨"Cell",.struct [⟨"value",.int⟩]⟩ := st.types[2]? | throw "Cell layout"
  let some (.fn "colors") := (testCx st).resAtRec 0 ⟨270,276⟩ | throw "callee resolution"
  let some (fn,0) := st.fnDefs.get? "colors" | throw "callee definition"
  let some (.fn [] (.set (.def_ 0))) := st.callables.get? "colors" | throw "callee signature"
  let startCx := Siblings.initCx st
  let shadowed := (shadowCx st).bind "LIMIT"
  let some (.local_ "LIMIT") := shadowed.resAtRec 0 ⟨329,334⟩ | throw "shadow resolution"
  unless shadowed.tyAtRec 0 ⟨329,334⟩ == some .bool &&
      (shadowCx st).tyAtRec 0 ⟨323,327⟩ == some .bool &&
      (testCx st).tyAtRec 0 ⟨270,278⟩ == some (.set (.def_ 0)) &&
      encFnItem fn == encFnItem colors && agrees st file (model q) && plain st &&
      st.boundExprs.isEmpty && inventory file st ds && bindingsOK file st cs &&
      requestOK st q && (refs p).all (installed st) && st.stateTy == some (.def_ 2) &&
      st.typeUnits[2]? == some 0 && startCx.tyAtRec 0 ⟨168,189⟩ == some (.def_ 2) &&
      st.atoms.get? "shared" == some [(0,1),(1,0)] && cs.all (fun b => valueOK (Siblings.closed st b.key) cs b) do
    throw "checker recording, declarations or requests"
  unless exactSites st (uses st q) && (uses st q).all (fun s =>
      valueOK (own s.cx s.binding) cs s.binding) do throw "constant site, budget or term"
  let t ← accept graph (name q)
  let action := fun n => (Ta.ret (Φ := .empty) (Γ := empty) (Tm.intLit n)).a
  let colorsTerm := (Value.labels 0 [1,0]).term .empty empty
  unless t.model.M.invs == [(Tm.eq colorsTerm colorsTerm).e,
      .letIn "shadow.LIMIT" (.boolLit true) (.var "shadow.LIMIT")] do
    throw "expected both atom-set reads and a lexical variable"
  unless t.model.M.init == action (number q) && t.model.M.init != action (number (!q)) &&
      t.invNames == ["allowed","shadow"] && t.ignored.isEmpty do throw "sibling initializer"

  let changeEntries := fun es => {st with model := {st.model with entries := es}}
  let missing := changeEntries (st.model.entries.eraseIdx 1)
  let duplicate := changeEntries (st.model.entries ++ [b.entry.2])
  let extra := changeEntries (st.model.entries ++ [p.init.entry "terminal"])
  if bindingsOK file missing cs || bindingsOK file duplicate cs || requestOK extra q ||
      bindingsOK file st (constants (!q)) then throw "missing, duplicate, extra or crossed entries"
  let d := b.definition
  for wrong in [{d with unit := 1},{d with valueUnit := 1},{d with fromModel := false},
      {d with value := some (.mk (.int (number (!q))) b.value.sp)}] do
    if slotOK {st with consts := st.consts.insert b.key wrong} b then
      throw "changed value, declaration unit, value unit or provenance"
  let badTy := {st with constTys := st.constTys.insert b.key .bool}
  let stale := {st with monoRes := st.monoRes.insert ("colors",0,93,97) (.local_ "HUES")}
  let staleTy := {st with monoTy := st.monoTy.insert ("Cell::start",0,182,187) .bool}
  let swapped := {st with types := st.types.setIfInBounds 0 ⟨"Color",.atoms ["shared","red"]⟩}
  let pretend := {setter st q with cx := shadowed,sp := ⟨329,334⟩}
  if slotOK badTy b || observed (through stale q) || !observed (direct stale q) ||
      observed (setter staleTy q) || tables swapped ds || observed pretend ||
      exactSites st [setter st q,direct st q] then throw "type, resolution, labels, shadow or omitted read"
  let e := pathAt (Witness.ident "LIMIT" 182) ⟨182,187⟩
  let .ok n := tr 5 .empty empty startCx e | throw "sufficient fuel"
  let .error msg := tr 4 .empty empty startCx e | throw "insufficient fuel accepted"
  let .error cycle := tr 5 .empty empty {startCx with consts := [b.key]} e | throw "active read"
  unless n.tm.e == (Tm.intLit (Φ := .empty) (Γ := empty) (number q)).e && msg == exhausted &&
      cycle == "translator: the constant LIMIT needs itself" do throw "fuel boundary or cycle"

#eval show IO Unit from do
  for q in [false,true] do IO.ofExcept (observe q)
  IO.println "Checked both constant siblings, 3 reads each, shadow, callee, active key and fuel 4/5"
  IO.println "Rejected missing, duplicate, crossed, provenance, value, type, resolution, label, omission and request mutations"

-- A caller without instance-specific entries uses the ordinary recording.
-- Enumerate every override (including derived-field receiver types), plus
-- a fallback longer than any such key. A truncated traversal is inconclusive.
private def boundReads (st : Check.St) (u : Nat) (e : SExpr) (depth := 1000) :
    Except String (List String) := do
  let keys := ((st.monoRes.keys ++ st.monoTy.keys).map Prod.fst).eraseDups
  let fallback := (keys.foldl (fun a b => if a.length < b.length then b else a) "").push '#'
  let hits := (fallback :: keys).flatMap fun key => Bounds.scan st depth ⟨key,u,e,[]⟩
  if hits.contains none then throw "incomplete bound traversal"
  return (hits.filterMap id).eraseDups.mergeSort

-- Rebuild the nullary call without its source spans. Check the retained
-- occurrence separately, including the actual declaration it resolves to.
private def helperBound (st : Check.St) (root : String) : Except String (String × SExpr) := do
  let p : _root_.Surface.Path := ⟨[⟨root,default⟩],default⟩
  let call : SExpr := .mk (.call (.mk (.path p) default) []) default
  let key := (Check.boundId st (call,0,true)).key
  let some (e,0,true) := st.boundExprs.get? key | throw s!"missing bound {root}"
  let .mk (.call (.mk (.path path) _) []) _ := e | throw s!"wrong bound syntax {root}"
  let cx : Cx := { st, unit := 0, key := st.boundOwner key, fn := "valid" }
  unless cx.resAtRec 0 path.span == some (.fn root) do throw s!"wrong bound helper {root}"
  return (key,e)

-- Check the fixture's syntax and checker recordings independently of the scan.
private def fieldBounds (st : Check.St) : Except String Unit := do
  for (owner,root,expected) in [("explicit_end","explicit_end",["END"]),
      ("short_end","short_upper",["END"]),("local_end","local_end",[])] do
    let some (f,u) := st.fnDefs.get? owner | throw s!"missing {owner}"
    let .mk ss _ _ := f.body
    let some (.let_ _ _ (.mk (.struct _ _ [(field,value)] none) _) _) := ss.getLast?
      | throw s!"expected one Box field in {owner}"
    unless field.text == "END" && value.isSome == (owner == "explicit_end") do
      throw s!"wrong field spelling in {owner}"
    let sp := match value with
      | some rhs => rhs.sp
      | none => field.span
    match st.resAt.get? (u,sp.lo,sp.hi), expected with
    | some (.const "END"), ["END"] | some (.local_ "END"), [] => pure ()
    | _, _ => throw s!"unexpected checker resolution in {owner}"
    let (_,e) ← helperBound st root
    let names ← boundReads st 0 e
    unless names == expected do throw s!"{root} bound reads {names}, expected {expected}"
    if owner == "short_end" then
      let mask := fun key unit =>
        {st with monoRes := st.monoRes.insert (key,unit,sp.lo,sp.hi) (.local_ "END")}
      let other := mask owner (u+1)
      let moved := {other with fnDefs := st.fnDefs.insert owner (f,u+1)}
      unless (← boundReads (mask owner u) 0 e).isEmpty &&
          (← boundReads (mask root u) 0 e) == ["END"] &&
          (← boundReads other 0 e) == ["END"] &&
          (← boundReads moved 0 e).isEmpty do
        throw "wrong shorthand instance or unit"

private def boundControl (g : Graph) : Except String Unit := do
  let st ← Front.run g "test"
  fieldBounds st
  let some d := st.consts.get? "END" | throw "missing initialized constant"
  let (upper,e) ← helperBound st "upper"
  let (shadow,s) ← helperBound st "shadow"
  unless !d.fromModel && d.item.value.isSome && (← boundReads st 0 e) == ["END"] &&
      (← boundReads st 0 s).isEmpty do throw "transitive bound or lexical shadow"
  let cx : Cx := { st, unit := 0, key := "Cell::valid", fn := "valid" }
  for key in [upper,shadow] do
    let .ok (_,true) := trBound 1000 .empty empty cx key | throw s!"bound translation {key}"
  -- The helper switches owner. An override at the caller cannot mask its read.
  let mask := fun owner => {st with monoRes := st.monoRes.insert (owner,0,45,48) (.local_ "END")}
  let recursive := {st with monoRes := st.monoRes.insert ("upper",0,79,88) (.fn "upper")}
  unless (← boundReads (mask "upper") 0 e) == ["END"] &&
      (← boundReads (mask "end_value") 0 e).isEmpty &&
      (← boundReads recursive 0 e).isEmpty do throw "bound owner or recursion"
  let .error "incomplete bound traversal" := boundReads st 0 e 1 | throw "short traversal"

private def checkBounds (st : Check.St) (entry : String) : Except String Bool := do
  let mut reads := []
  for (key,(e,u,excl)) in st.boundExprs.toList do
    let names ← boundReads st u e
    reads := names ++ reads
    if entry == "specs/fifo.spock" then
      let .mk (.int n) _ := e | throw "expected FIFO literal"
      let cx : Cx := { st, unit := 0, fn := "type_ok" }
      let .ok (term,false) := trBound 3 .empty empty cx key | throw "FIFO trBound"
      unless u == 0 && !excl && key == toString n && names.isEmpty &&
          term.e == (Tm.intLit (Φ := .empty) (Γ := empty) n).e do throw "FIFO endpoint"
  if entry == "specs/fifo.spock" && st.boundExprs.keys.mergeSort != ["0","1"] then
    throw "FIFO must have both recorded endpoints"
  if entry == "specs/hanoi.spock" && reads.mergeSort != ["D","N"] then
    throw "expected both Hanoi constant reads"
  return !reads.isEmpty

private def bucket (g : Graph) (m : String) : Except String (Option (String × String)) := do
  if (select? g m).isSome then return none
  let some f := g.files.head? | throw "missing entry"
  let [mo] := modelsNamed f m | throw "missing model"
  unless f.path == g.entry && g.models.contains m && (references mo).isEmpty do
    throw "entry or reference"
  let keys := mo.entries.map Check.modelKey
  if mo.base.isSome || keys.count "set init" != 1 || keys.count "set next" != 1 then return none
  let optional := ["set constraints","set invariants","set deadlock"]
  let expected := ["set init","set next"] ++ optional.filter (fun k => keys.contains k)
  let extras := keys.filter (fun k => !expected.contains k)
  let some first := extras.head? | return none
  let some firstNonAtom := extras.find? (fun k => !k.startsWith "atoms ") | return none
  unless firstNonAtom.startsWith "const " do return none
  let cohort := if first.startsWith "atoms " then "after atoms" else "constants first"
  let stop := fun why => some (cohort,why)
  let st ← Front.run g m
  unless agrees st f mo do throw s!"identity changed {g.entry} {m}"
  let rest := requests mo.entries
  let remaining := rest.map Check.modelKey
  if let some extra := remaining.find? (fun k => !expected.contains k) then return stop extra
  if remaining != expected then return stop "order"
  if ← checkBounds st g.entry then return stop "BoundRead"
  if (Atoms.bindings mo.entries).isEmpty then
    unless (Atoms.declarations f).isEmpty && st.atomBases.isEmpty do return stop "atom declarations"
  else unless domains st f do return stop "atom tables"
  let some cs := resolve f st | return stop "declaration"
  unless bindingsOK f st cs do return stop "constant inventory"
  unless settingsOK g st rest do return stop "context or sites"
  unless cs.all (fun b => valueOK (Siblings.closed st b.key) cs b) do return stop "value"
  let some (.def_ id) := st.stateTy | return stop "record shape"
  let some ⟨_,.struct [⟨_,.int⟩]⟩ := st.types[id]? | return stop "record shape"
  return stop "layout review"

def run (graphs fixture bounds : String) : IO Unit := do
  let helper ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile bounds) >>= decodeGraph)
  IO.ofExcept (boundControl helper)
  IO.println "Checked explicit, shorthand and shadowed field bounds against checker resolutions"
  IO.println "Checked initialized constant through two helpers, shadow, instance key, recursion and truncation"
  let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile fixture) >>= decodeGraph)
  unless encGraph parsed == encGraph Siblings.graph do throw <| IO.userError "whole_constants.spock drift"
  let mut counts : Std.HashMap (String × String) Nat := {}
  let mut total := 0
  let mut hanoi := []
  let mut reached := []
  for line in ← IO.FS.lines graphs do
    let g ← IO.ofExcept (Lean.Json.parse line >>= decodeGraph)
    for m in g.models do
      total := total + 1
      let some (group,why) ← IO.ofExcept (bucket g m) | continue
      if g.entry == "specs/hanoi.spock" && why == "BoundRead" then hanoi := m :: hanoi
      if why == "record shape" then reached := (g.entry,m) :: reached
      counts := counts.insert (group,why) (counts.getD (group,why) 0 + 1)
      if !why.startsWith "set " then IO.println s!"Constant candidate {g.entry} {m} ({why})"
  let expected : List (String × List (String × Nat)) := [
    ("constants first",[("set assumptions",39),("set properties",10),("set step_properties",4),
      ("set fairness",1),("set hidden",1),("set inductive",1),("set log",1),("set terminal",1),
      ("order",1),("BoundRead",5)]),
    ("after atoms",[("set assumptions",36),("set properties",7),("set step_properties",1),
      ("set fairness",2),("set symmetry",3),("refines",1),("value",3),
      ("record shape",2)])]
  for (cohort,rows) in expected do
    for (why,n) in rows do
      let actual := counts.getD (cohort,why) 0
      IO.println s!"Constants census {cohort} / {why}: {actual}"
      unless actual == n do throw <| IO.userError s!"review changed count, expected {n}"
      counts := counts.erase (cohort,why)
  unless counts.isEmpty && total == 264 && hanoi.mergeSort == ["five_disks","three_disks"] &&
      reached.mergeSort (fun a b => a.1 <= b.1) == [("specs/fifo.spock","three_messages"),
        ("specs/missionaries_and_cannibals.spock","three_each")] do
    throw <| IO.userError "review changed constants candidates before counting admissions"
  IO.println "Constants 119/264 (64 first + 55 after atoms), 2 reached shape, 0 layout, 0 body, 0 new admissions"

end Pipeline.Surface.Tr.Fragment.Whole.Records.Constants.Controls

def main : List String → IO Unit
  | [graphs,fixture,bounds] => Pipeline.Surface.Tr.Fragment.Whole.Records.Constants.Controls.run graphs fixture bounds
  | _ => throw <| IO.userError "expected graphs, constants and bounds fixtures"
