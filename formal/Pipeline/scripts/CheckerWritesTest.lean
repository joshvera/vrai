import Lean
import Pipeline.Surface.Tr.Whole.Records.BodyLimits

/-! F0019, #440. Parse every checker module with Lean's parser. Inventory
all checker maps and sets. Occurrence and bound writes have paired
clean and conflicting executions. Declaration keys are checked at roots,
and the five ordered multimaps must use the proved append operation. -/
namespace CheckerWrites
-- ContractEnumeration defines this local tactic. Parsing a file does not
-- execute its declarations.
local syntax "unfold_enumerate" ident : tactic

section
open Lean

-- Every map and set must be classified, even if the key has no span.
-- Check the entire type of each key, including owner and table tags.
private def accumulators := [`refs, `stepped, `ctors, `atoms, `genericImpls]
private def byName := [`names,`aliasTys,`consts,`constTys,`plainReturns,`callables,`specs,
  `fnDefs,`genericTypes,`genericStructs]

private def keyPolicies : List (Name × Lean.Expr) :=
  let nat := mkConst ``Nat
  let str := mkConst ``String
  let pair := mkApp2 (mkConst ``Prod [.zero,.zero])
  let site := pair nat (pair nat nat)
  let conflict := pair (mkApp (mkConst ``Option [.zero]) str) site
  let keyed (fs : List Name) (k : Lean.Expr) := fs.map (·, k)
  keyed [`tyAt,`resAt,`patTy,`wantAt] site ++
  keyed [`monoTy,`monoRes,`monoPat,`monoWant,`monoClash] (pair str site) ++
  [(`patternRoles,conflict), (`resClash,conflict), (`typeClash,pair (mkConst ``Surface.Check.TypeSite) conflict)] ++
  keyed [`boundNames,`boundExprs] str ++
  keyed byName str ++
  [(`plainFields,pair nat str), (`monoOrigin,nat)] ++
  keyed accumulators str

private def tables (env : Environment) : List (Name × Lean.Expr) := Id.run do
  let mut fields := []
  for f in getStructureFields env ``Surface.Check.St do
    let some info := env.find? (``Surface.Check.St ++ f) | continue
    let t := info.type.getForallBody
    if t.isAppOf ``Std.HashMap || t.isAppOf ``Std.HashSet then
      fields := (f,t.getAppArgs[0]!) :: fields
  return fields

private def verifyKeys (actual policies : List (Name × Lean.Expr)) : Except String Unit := do
  for (f,k) in actual do
    unless policies.lookup f == some k do throw s!"missing or incorrect key policy for {f}"
  for (f,k) in policies do
    unless actual.lookup f == some k do throw s!"stale key policy for {f}"

-- Include the diagnostic log, specialized type index and declaration
-- histories. plain is supplied by resolvePlain at checker initialization.
private def tableFields := [`typed,`monoTypes,`derived,`callableOrder,`constOrder] ++
  keyPolicies.map Prod.fst

-- Make a new representation (for example, a type alias for a map)
-- require classification too. These are inputs, ordered sequences,
-- transient scope/recursion state or scalar settings.
private def otherFields := [`units,`cur,`model,`types,`typeUnits,`atomBases,`effects,
  `opaqueTys,`fxOps,`refined,`aliasStack,`constStack,`plain,`body,`selfTy?,`within,
  `record,`staticOnly,`structLets,`stateTy,`expect,`tySubst,`builtinImpls,`monoStack,`monoDone,
  `pending,`inMono,`synthetic]

-- The ordered multimap law append_preserves applies precisely to this
-- update. Require a read of the same list at the same key.
private def appends (f : Name) (rhs : Syntax) : Bool := Id.run do
  let `($ins:ident $k:ident (($getD:ident $j:ident []) ++ [$_])) := rhs | return false
  let .str m "insert" := ins.getId | return false
  let .str _ name := m | return false
  return name == f.toString && getD.getId == m ++ `getD && k.getId == j.getId

-- Match the declaration key at the insert itself. A constant replacement
-- would otherwise leave the owner, field name and type unchanged.
private def declarationInsert (f : Name) (rhs : Syntax) : Bool := Id.run do
  if f == `aliasTys then
    let `($fold:ident (fun $m:ident $k:ident => $ins:ident $j:ident $_) $base:ident) := rhs
      | return false
    return fold.getId == `visited.foldl && ins.getId == m.getId ++ `insert &&
      k.getId == j.getId && base.getId == `s.aliasTys
  let `($ins:ident $k:term $_) := rhs | return false
  let .str (.str _ name) "insert" := ins.getId | return false
  if name != f.toString then return false
  match f with
  | `consts => return k.raw.getId == `k
  | `monoOrigin => return k.raw.getId == `id
  | `plainFields =>
    let `(($owner:ident, $field:ident)) := k | return false
    return owner.getId == `id && field.getId == `field.name.text
  | `genericTypes | `genericStructs =>
    let `(($units:ident[$cur:ident]!.pre ++ $n:ident)) := k | return false
    return units.getId == `st.units && cur.getId == `cur &&
      n.getId == (if f == `genericTypes then `t.name.text else `s.name.text)
  | _ => return k.raw.getId == `key

private partial def writes (fields : List Name) (owner : String) (stx : Syntax) :
    Array String := Id.run do
  let mut owner := owner
  if stx.isOfKind ``Parser.Command.definition then
    owner := owner ++ "." ++ toString stx[1][0].getId
  let mut found := #[]
  if stx.isOfKind ``Parser.Term.structInstFields then
    let mut targets := #[]
    for item in stx[0].getArgs do
      if item.isOfKind ``Parser.Term.structInstField then
        let f := item[0][0].getId
        if fields.contains f then
          let rhs := item[1][2][2]
          if accumulators.contains f && !appends f rhs then
            targets := targets.push s!"invalid append to {f}"
          else if (byName ++ [`plainFields,`monoOrigin]).contains f &&
              owner != "RangeNamesTest.initial" && owner != "StaticTest" && !declarationInsert f rhs then
            targets := targets.push s!"invalid key for {f}"
          else targets := targets.push f.toString
    unless targets.isEmpty do found := found.push (owner ++ "." ++ "+".intercalate targets.toList)
  if stx.isOfKind ``Parser.Term.app then
    let f := match stx[0].getId with
      | .str _ last => Name.mkSimple last
      | _ => .anonymous
    if [`noteRes,`notePat,`expectedV,`recordBound].contains f then
      found := found.push (owner ++ "." ++ toString f)
  for child in stx.getArgs do found := found ++ writes fields owner child
  return found

private def inventory (env : Environment) (dir : System.FilePath) : IO (Array String) := do
  let fields := tableFields
  let mut sites := #[]
  for f in (← dir.readDir) do
    if f.path.extension == some "lean" then
      sites := sites ++ writes fields (f.fileName.dropEnd 5).toString (← Parser.testParseFile env f.path)
  -- Distinguish two branches of the same rule even when they call the
  -- same helper with syntactically identical arguments.
  let mut indexed := #[]
  let mut seen : Std.HashMap String Nat := {}
  for s in sites do
    let i := seen.getD s 0 + 1
    seen := seen.insert s i
    indexed := indexed.push (if ["notePat","noteRes","expectedV","recordBound",".callables",".patternRoles"].any (s.endsWith ·)
      then s!"{s}.{i}" else s)
  return indexed

end

open Surface
open Pipeline.Surface.Tr (Cx)
open Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLimits

private def key : Span := ⟨20,24⟩
private def ident (x : String) : Ident := ⟨x,key.lo,key.hi⟩
private def path (x : String) : Path := ⟨[ident x],key⟩
private def ref (x : String) : Expr := .mk (.path (path x)) ⟨19,25⟩
private def int : TypeExpr := .mk (.path (path "Int") []) key
private def generic (x m : String) : Expr :=
  .mk (.genericPath (path x) [int] (some (ident m))) ⟨19,32⟩

-- Supply declarations at the boundary of the checker rule. Leave every
-- span table empty. These tests exercise writes, not model admission.
private def initial : Check.St :=
  let fair : FnItem := ⟨false, .fn, ident "fair", none, [], int,
    .mk [] (.mk (.seq []) ⟨75,77⟩) ⟨74,78⟩, ⟨60,78⟩, []⟩
  { units := #[default], model := default, record := true, within := some "body"
    types := #[⟨"G<Int>",.struct []⟩, ⟨"V<Int>",.variant [⟨"Nil",[]⟩]⟩, ⟨"A",.atoms ["a"]⟩]
    typeUnits := #[0,0,0]
    body := { ctx := .const true, hasSelf := true, selfTy := .def_ 0,
              scopes := [[("x",.int,.none)]] }
    atoms := .ofList [("a",[(2,0)])]
    consts := .ofList [("C",default)], constTys := .ofList [("C",.int)]
    ctors := .ofList [("Nil",[(1,0)])]
    derived := [(0,"derived","G<Int>::derived",.int)]
    genericStructs := .ofList [("G",(⟨ident "G",[ident "T"],[],[],key⟩,0))]
    genericTypes := .ofList [("V",(⟨ident "V",[ident "T"],.variant [],key⟩,0))]
    monoTypes := [(("V",[.int]),.def_ 1),(("G",[.int]),.def_ 0)]
    callables := .ofList [
      ("f",.fn [] .int), ("G<Int>::read",.fn [.def_ 0] .int), ("G<Int>::make",.fn [] .int),
      ("G<Int>::step",.action [.def_ 0] (.def_ 0)), ("G<Int>::start",.action [] (.def_ 0)),
      ("step",.action [.def_ 0] (.def_ 0)), ("start",.action [] (.def_ 0)),
      ("fair",.formula fair true 0)] }

private def context (st : Check.St) : Cx :=
  { st, key := "body", fn := "body", unit := 0 }

private def run (label : String) (act : Check.M Unit) (s : Check.St) : IO Check.St := do
  match act.run s with
  | .ok (_,t) => return t
  | .error d => throw <| IO.userError s!"{label} checker refused fixture: {d.msg}"

private def conflict {α} (label : String) (r : Except Problem α) : IO Unit := do
  let .error {kind := .limit .siteConflict, span, unit := 0, key := "body", ..} := r
    | throw <| IO.userError s!"{label} missed SiteConflict"
  unless span == key do throw <| IO.userError s!"{label} wrong span"

-- Within a definition, calls of the same helper are in source order.
private def names : List (String × Check.Res × Check.M Unit) :=
  let recv := Expr.mk .selfValue ⟨1,5⟩
  let call (f : Expr) := Expr.mk (.call f []) ⟨18,38⟩
  let fair := Expr.mk (.call (ref "weakly_fair") [.mk none (ref "step")]) ⟨10,40⟩
  let ctor := Check.Res.ctor (.def_ 1) 0
  [("Expr.exprBodyAt.noteRes.1", ctor, discard <| Check.exprBody (generic "V" "Nil") none),
   ("Expr.exprBodyAt.noteRes.2", .fn "G<Int>::derived",
     discard <| Check.exprBody (.mk (.field recv (ident "derived")) ⟨1,24⟩) none),
   ("Expr.pathExprAt.noteRes.1", .local_ "x", discard <| Check.pathExpr (path "x") none),
   ("Expr.pathExprAt.noteRes.2", .const "C", discard <| Check.pathExpr (path "C") none),
   ("Expr.pathExprAt.noteRes.3", .atom 2 0, discard <| Check.pathExpr (path "a") none),
   ("Expr.pathExprAt.noteRes.4", ctor, discard <| Check.pathExpr (path "Nil") none),
   ("Expr.structExprAt.noteRes.1", ctor, discard <| Check.structExpr (path "Nil") [] [] none none key),
   ("Expr.callExprAt.noteRes.1", ctor, discard <| Check.callExpr (generic "V" "Nil") [] none key),
   ("Expr.callExprAt.noteRes.2", .fn "G<Int>::make",
     discard <| Check.callExpr (generic "G" "make") [] none key),
   ("Expr.callExprAt.noteRes.3", ctor, discard <| Check.callExpr (ref "Nil") [] none key),
   ("Expr.callExprAt.noteRes.4", .fn "f", discard <| Check.callExpr (ref "f") [] none key),
   ("Expr.methodExprAt.noteRes.1", .fn "G<Int>::read",
     discard <| Check.methodExpr recv (ident "read") [] key),
   ("Expr.actionCallAt.noteRes.1", .fn "G<Int>::step",
     discard <| Check.actionCall (.mk (.method recv (ident "step") []) ⟨1,26⟩)),
   ("Expr.actionCallAt.noteRes.2", .fn "start", discard <| Check.actionCall (call (ref "start"))),
   ("Expr.actionCallAt.noteRes.3", .fn "G<Int>::start",
     discard <| Check.actionCall (call (generic "G" "start"))),
   ("Expr.selfCallAt.noteRes.1", .fn "G<Int>::read",
     discard <| Check.selfCallAt 20 {ty := .def_ 0} (ident "read") "G<Int>::read" [] key),
   ("Model.fairnessInAt.noteRes.1", .fn "fair", Check.fairnessIn (ref "fair") (.def_ 0) 0),
   ("Model.fairnessInAt.noteRes.2", .fn "step", Check.fairnessIn fair (.def_ 0) 0),
   ("Model.callable.noteRes.1", .fn "G<Int>::start",
     discard <| Check.callable (generic "G" "start") "init"),
   ("Model.callable.noteRes.2", .fn "step", discard <| Check.callable (ref "step") "next")]

private def testName (s : Check.St) (label : String) (expected : Check.Res)
    (act : Check.M Unit) (poison : Bool) : IO Unit := do
  let before ← if poison then run label (Check.noteRes key (.local_ "other")) s else pure s
  let st ← run label act before
  let r := resolution (context st) key
  if poison then
    conflict label r
    let restored ← run label (Check.noteRes key (.local_ "other")) st
    return ← conflict label (resolution (context restored) key)
  let .ok (some v) := r | throw <| IO.userError s!"{label} failed clean lookup"
  unless v == expected do throw <| IO.userError s!"{label} wrong resolution"

private def binders : List Binder :=
  [.mk (.mk (.path (path "i")) key) (.in_ (.mk (.set [.mk (.int 1) ⟨34,35⟩]) ⟨33,36⟩)) ⟨20,36⟩]

private def pats : List (String × Check.M Unit) :=
  [("Expr.bindersAt.notePat.1", discard <| Check.binders binders false),
   ("Expr.mapOfAt.notePat.1", discard <| Check.mapOf (ref "i") (ref "x") binders none ⟨19,44⟩)]

private def testPat (s : Check.St) (label : String) (act : Check.M Unit)
    (poison : Bool) : IO Unit := do
  let before ← if poison then run label (Check.notePat key .bool) s else pure s
  let st ← run label act before
  if poison then
    conflict label (typeSite (context st) key .pattern)
    let restored ← run label (Check.notePat key .bool) st
    return ← conflict label (typeSite (context restored) key .pattern)
  let c := context st
  unless c.patTyRec 0 key == some .int && (typeSite c key .pattern).isOk do
    throw <| IO.userError s!"{label} wrong binder type"

private def seedType (s : Check.St) (t : Check.Ty) : Check.St :=
  if s.inMono || s.synthetic then
    {s with monoTy := s.monoTy.insert ("body",0,key.lo,key.hi) t}
  else {s with tyAt := s.tyAt.insert (0,key.lo,key.hi) t}

private def seedWant (s : Check.St) : Check.St :=
  if s.inMono || s.synthetic then
    {s with monoWant := s.monoWant.insert ("body",0,key.lo,key.hi) (.option .nat)}
  else {s with wantAt := s.wantAt.insert (0,key.lo,key.hi) (.option .nat)}

private def literal : Expr := .mk (.int 3) key
private def nested : Expr :=
  let branch (sp : Span) (i : Nat) (e : Expr) := Expr.mk
    (.if_ (.mk (.bool true) ⟨i,i+1⟩) (.mk [] (.mk (.int 2) ⟨i+2,i+3⟩) ⟨i+1,i+4⟩) (some e)) sp
  branch ⟨1,30⟩ 5 (branch key 12 (.mk (.int 1) ⟨28,29⟩))

private inductive Rule where
  | expression | probe | nestedIf | narrow | destination | path
  deriving BEq

/-- The raw type write rejects an ordinary conflict in the checker. Other
writes finish recording, then the scanner must reject at the same key. -/
private def testType (s : Check.St) (label : String) (rule : Rule) (poison : Bool) : IO Unit := do
  let raw := rule == .expression || rule == .probe
  let dest := rule == .destination || rule == .path
  let before := if dest then
      let st := if poison then seedWant s else s
      if rule == .destination then seedType st .int else st
    else if rule == .probe then s
    else if poison then seedType s .bool
    else if rule == .narrow then seedType s .int else s
  let act : Check.M Unit := match rule with
    | .expression => discard <| Check.exprInner literal none
    | .probe => discard <| Check.binary .in_ (if poison then .mk (.bool true) key else literal)
        (.mk (.set [.mk (.int 1) ⟨27,28⟩]) ⟨26,29⟩) none ⟨20,29⟩
    | .nestedIf => discard <| Check.ifExpr nested none
    | .narrow => discard <| Check.expectedV literal {ty := .int, lit := some 3} (some .nat)
    | .destination => discard <| Check.expectedV (.mk (.path (path "x")) key) {ty := .int} (some .nat)
    | .path => discard <| Check.expr (.mk (.path (path "x")) key) (some .nat)
  let ordinary := !s.inMono && !s.synthetic
  -- Poisoning the raw type would stop in exprInner, before the probe.
  -- true in {1} must reach the separate expectedV check in every mode.
  if poison && rule == .probe then
    let .error d := act.run before | throw <| IO.userError s!"{label} accepted a Bool probe in a set of Int"
    unless d.span == key && d.msg == "expected `Int`, found `Bool`" do
      throw <| IO.userError s!"{label} expected membership type error, got {d.msg}"
    return
  if poison && raw && ordinary then
    let .error d := act.run before | throw <| IO.userError s!"{label} overwrote a checked type"
    unless d.span == key && d.msg == "check: two expressions at this span have different types" do
      throw <| IO.userError s!"{label} expected type collision, got {d.msg}"
    return
  let st ← run label act before
  let c := context st
  if poison then return ← conflict label (site c key)
  let t := if rule == .narrow then Check.Ty.nat else .int
  unless typed c key == some t && (site c key).isOk &&
      c.wantAtRec 0 key == (if dest then some .nat else none) do
    throw <| IO.userError s!"{label} wrong type or coercion"
  if !s.synthetic && (raw || rule == .path || (ordinary && rule == .narrow)) then
    unless st.typed.any (fun (_,sp,ty) => sp == key && ty == t) do
      throw <| IO.userError s!"{label} type log missed expression"

-- The graph language admits arbitrary identifier text. First install a
-- constant named "1" through the real checker. An exclusive upper 2
-- has the same string index, but cannot reuse the declaration payload.
private def testBound (label : String) (direct poison : Bool) : IO Unit := do
  let s := { initial with
    consts := initial.consts.insert "1" default
    constTys := initial.constTys.insert "1" .int }
  let s ← if poison then run label (discard <| Check.boundConst (ref "1") false) s else pure s
  let e := Expr.mk (.int 2) key
  let result := if direct then Check.recordBound s (Check.boundPayload e 0 true) "1"
                else (Check.boundConst e true).run s
  if poison then
    let .error d := result | throw <| IO.userError s!"{label} reused an incompatible string key"
    unless d.span == key && d.msg == "check: conflicting range bound identities" do
      throw <| IO.userError s!"{label} failed before the bound write: {d.msg}"
    return
  let .ok ("1",out) := result | throw <| IO.userError s!"{label} missing effective endpoint"
  let some (.mk (.int 1) sp,0,false) := out.boundExprs.get? "1"
    | throw <| IO.userError s!"{label} retained unadjusted endpoint"
  unless sp == key && (out.boundNames.get? "1").map (·.display) == some "1" do
    throw <| IO.userError s!"{label} lost endpoint name or site"
  let .ok ("1",again) := (Check.boundConst (.mk (.int 1) ⟨40,41⟩) false).run out
    | throw <| IO.userError s!"{label} refused an equivalent bound"
  let some (.mk (.int 1) original,0,false) := again.boundExprs.get? "1"
    | throw <| IO.userError s!"{label} changed an equivalent endpoint"
  unless original == key do throw <| IO.userError s!"{label} replaced the first occurrence"

-- A conflicting revisit cannot replace a retained bound's first decision.
-- A different specialization, unit or end offset must not supply its role.
private def testRole (s : Check.St) (label : String) (k : PatternKind)
    (role : Check.PatternRole) (poison : Bool) : IO Unit := do
  let owner := if s.inMono || s.synthetic then s.within else none
  let slot := (owner,0,key.lo,key.hi)
  let t := Check.Ty.def_ 1
  let prior := (t,Check.PatternRole.ctor t 1)
  let roles := s.patternRoles.insert (some "other",0,key.lo,key.hi) prior
    |>.insert (owner,1,key.lo,key.hi) prior |>.insert (owner,0,key.lo,key.hi+1) prior
  let start := { s with patternRoles := if poison then roles.insert slot prior else roles }
  let p := Pattern.mk k key
  let st ← run label (do let _ ← Check.pattern p t none; pure ()) start
  unless st.patternRoles.get? slot == some (if poison then prior else (t,role)) &&
      replayPattern (context st) checkDepth t p == (if poison then some key else none) do
    throw <| IO.userError s!"{label} lost the first checked pattern role"

-- Run each helper caller with each recording mode. Inventory physical
-- updates separately so an additional insert in a covered function fails.
private def sweep (poison : Bool) : IO (Array String) := do
  let mut covered := #[]
  let modes := [initial, {initial with inMono := true}, {initial with synthetic := true}]
  let ctor := Check.PatternRole.ctor (.def_ 1) 0
  for ((k,r),i) in [(PatternKind.path (path "Nil"),ctor),(.path (path "x"),.binding),
      (.positional (path "Nil") [],ctor),(.named (path "Nil") [] false,ctor)].zipIdx 1 do
    let label := s!"Expr.patternAt.patternRoles.{i}"
    for s in modes do testRole s label k r poison
    covered := covered.push label
  for (label,r,act) in names do
    for s in modes do testName s label r act poison
    covered := covered.push label
  for (label,act) in pats do
    for s in modes do testPat s label act poison
    covered := covered.push label
  for (label,rule) in [("Expr.exprAt.expectedV.1",Rule.path),
                       ("Expr.binaryAt.expectedV.1",Rule.probe)] do
    for s in modes do testType s label rule poison
    covered := covered.push label
  for (mono,rs,ps) in [
      (false,"Base.noteRes.resAt+resClash","Base.notePat.patTy+typeClash"),
      (true,"Base.noteRes.monoRes+resClash","Base.notePat.monoPat+typeClash")] do
    let s := {initial with inMono := mono}
    testName s rs (.local_ "x") (Check.noteRes key (.local_ "x")) poison
    testPat s ps (Check.notePat key .int) poison
    covered := (covered.push rs).push ps
  for (label,mono,rule) in [
      ("Expr.expectedV.monoTy+typeClash",true,Rule.narrow),
      ("Expr.expectedV.typed+tyAt+typeClash",false,.narrow),
      ("Expr.expectedV.monoWant+typeClash",true,.destination),
      ("Expr.expectedV.wantAt+typeClash",false,.destination),
      ("Expr.exprInnerAt.typed+tyAt",false,.expression),
      ("Expr.exprInnerAt.monoTy",true,.expression),
      ("Expr.exprInnerAt.monoClash",true,.expression),
      ("Expr.exprInnerAt.typed",true,.expression),
      ("Expr.ifExprAt.monoTy+typeClash",true,.nestedIf),
      ("Expr.ifExprAt.tyAt+typeClash",false,.nestedIf)] do
    testType {initial with inMono := mono} label rule poison
    if mono then testType {initial with synthetic := true} label rule poison
    covered := covered.push label
  for (label,direct) in [("Base.recordBound.boundNames+boundExprs",true),
                         ("Expr.boundConstAt.recordBound.1",false)] do
    testBound label direct poison
    covered := covered.push label
  return covered

private def verify (sites clean conflicts : Array String) : Except String Unit := do
  if sites.isEmpty then throw "empty checker inventory"
  for xs in [sites,clean,conflicts] do
    unless xs.toList.eraseDups.length == xs.size do throw "duplicate checker site"
  for s in sites do
    unless clean.contains s do throw s!"{s} lacks a fixture"
    unless conflicts.contains s do throw s!"{s} lacks a conflict test"
  for s in clean ++ conflicts do unless sites.contains s do throw s!"stale checker control {s}"

-- Other writes are indexed by declarations, never by an expression.
-- Enumerate their physical updates too. An unexpected write in these
-- definitions, or a change in the order of fields, requires review.
private def declarationSites := #[
  "Model.declareTypeName.names", "Model.declareTypes.genericStructs",
  "Model.declareTypes.genericTypes", "Model.declareSpecs.specs",
  "Model.defineTypes.plainFields", "Model.declareConsts.consts+constOrder",
  "Model.declareCallables.plainReturns", "Model.declareCallables.fnDefs",
  "Model.declareCallables.callables.1", "Model.declareCallables.callables.2",
  "Model.declareCallables.callables.3", "Model.declareDerived.derived",
  "Expr.typeNamedAt.aliasTys", "Expr.constTyAt.constTys",
  "Expr.resultTy.monoTypes+monoOrigin", "Expr.instTysAt.monoTypes+monoOrigin", "Expr.instTysAt.monoTypes",
  "Expr.declareMonoAt.callables+fnDefs+callableOrder"]

private def appendSites := #["Model.declareTypes.atoms", "Model.defineTypes.ctors",
  "Model.declareCallables.genericImpls", "Base.addRef.refs", "Base.addStep.stepped"]

-- These two assignments construct test inputs, not checker transitions.
private def fixtureSites := #["RangeNamesTest.initial.consts+constTys", "StaticTest.names"]

private def testDeclarations : IO Unit := do
  let .ok (a,first) := (Check.resultTy .bool .int).run initial
    | throw <| IO.userError "cannot allocate Result<Bool,Int>"
  let .ok (b,both) := (Check.resultTy .int .bool).run first
    | throw <| IO.userError "cannot allocate Result<Int,Bool>"
  let .ok (again,done) := (Check.resultTy .bool .int).run both
    | throw <| IO.userError "cannot reuse Result<Bool,Int>"
  unless a != b && a == again && done.types.size == initial.types.size + 2 &&
      ((Check.resultParts a).run done).toOption.map Prod.fst == some (some (.bool,.int)) &&
      ((Check.resultParts b).run done).toOption.map Prod.fst == some (some (.int,.bool)) do
    throw <| IO.userError "Result instantiation lost its ordered success and error types"
  let field : FieldDecl := ⟨ident "x", int, key⟩
  let struct := fun fs => Item.struct ⟨ident "R",[],fs,[],key⟩
  let genericR := Item.struct ⟨ident "R",[ident "T"],[],[],key⟩
  let spec := Item.spec ⟨ident "S",[],key⟩
  let unit := fun items => { initial with
    names := .ofList [("R",.def_ 0)],
    units := #[{ (default : Check.SrcUnit) with file := ⟨items⟩ }] }
  for (label,good,bad) in [
      ("type", unit [struct []], unit [struct [],genericR]),
      ("field", unit [struct [field]], unit [struct [field,field]]),
      ("spec", unit [spec], unit [spec,spec]),
      ("origin", initial, {initial with monoTypes := (("G",[.bool]),.def_ 0) :: initial.monoTypes}),
      ("derived", initial, {initial with derived := initial.derived ++ initial.derived}),
      ("trait", {initial with plain := [("I","S")]},
        {initial with plain := [("I","S"),("I","T")]})] do
    unless Declaration.check good && !Declaration.check bad do
      throw <| IO.userError s!"{label} declaration uniqueness control failed"

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let file : System.FilePath := ← Lean.getFileName
  let some dir := file.parent | throwError "expected a script path"
  let actual := tables env
  for f in Lean.getStructureFields env ``Surface.Check.St do
    unless tableFields.contains f || otherFields.contains f do
      throwError "unclassified checker field {f}"
  if let .error e := verifyKeys actual keyPolicies then throwError "{e}"
  -- Membership here means the field is covered by the same lookup theorem.
  -- Check the actual inventory consumed by selection, including monoTypes.
  let recordings := [`tyAt,`resAt,`patTy,`wantAt,`monoTy,`monoRes,`monoPat,`monoWant,
    `monoClash,`resClash,`typeClash,`patternRoles]
  let semantic := Cache.maps.map fun i => Lean.Name.mkSimple i.name
  let covered := recordings ++ semantic
  unless covered.length == actual.length && actual.all (fun (f,_) => covered.count f == 1) do
    throwError "checker fields must be partitioned between occurrences and semantic caches"
  let used := Cache.inventory.map (·.name)
  for name in "monoTypes" :: semantic.map toString do
    unless used.count name == 1 do throwError "no unique coherence obligation for {name}"
  IO.println s!"Checked {recordings.length} recording tables and {semantic.length} semantic maps"
  for p in keyPolicies do
    unless (verifyKeys actual (keyPolicies.erase p)).toOption.isNone do
      throwError "unclassified key accepted for {p.1}"
  let extraKey := (`future, Lean.mkConst ``String)
  unless (verifyKeys (extraKey :: actual) keyPolicies).toOption.isNone do
    throwError "unregistered string table passed"
  let all ← inventory env (dir / ".." / ".." / "Surface" / "Surface" / "Check")
  let indexed := declarationSites ++ appendSites ++ fixtureSites
  for label in indexed do
    unless all.toList.count label == 1 do throwError "missing or repeated index update {label}"
  testDeclarations
  let sites := all.filter (!indexed.contains ·)
  let clean ← sweep false
  let conflicts ← sweep true
  if let .error e := verify sites clean conflicts then throwError "{e}"
  for defn in [
      "def added (s : St) := { s with patTy := s.patTy.insert (0,0,1) .nat }",
      "def added (s : St) := { s with boundExprs := s.boundExprs.insert k b }",
      "def added (s : St) := { s with constTys := s.constTys.insert k t }"] do
    let more := writes tableFields "New" (← Lean.Parser.testParseModule env "New.lean" defn)
    unless more.size == 1 && (verify (sites ++ more) clean conflicts).toOption.isNone do
      throwError "an uncovered checker write passed"
  let overwrite ← Lean.Parser.testParseModule env "Base.lean"
    "def addRef (s : St) := { s with refs := s.refs.insert w [callee] }"
  unless writes tableFields "Base" overwrite == #["Base.addRef.invalid append to refs"] do
    throwError "an overwrite passed as an ordered append"
  let collapsed ← Lean.Parser.testParseModule env "Model.lean"
    "def declareSpecs (s : St) := { s with specs := s.specs.insert \"one\" sp }"
  unless writes tableFields "Model" collapsed == #["Model.declareSpecs.invalid key for specs"] do
    throwError "an existing declaration write accepted a constant key"
  for s in sites do
    unless (verify sites (clean.erase s) conflicts).toOption.isNone &&
        (verify sites clean (conflicts.erase s)).toOption.isNone do
      throwError "gate missed absent evidence for {s}"
  IO.println s!"Checked {actual.length} key policies, {declarationSites.size} declaration updates and {appendSites.size} ordered appends"
  IO.println s!"Checked {sites.size} checker write sites with clean and conflicting inputs"

end CheckerWrites
