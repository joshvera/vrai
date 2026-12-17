import Lean
import Pipeline.Surface.Tr.Whole.Records.BodyLimits

/-! F0019, #440. Parse every checker module with Lean's parser. Inventory
physical writes to span tables, including history and the diagnostic type
log, and the branches using the recording helpers. Pair these with runs of
the checker on clean and conflicting inputs. -/
namespace CheckerWrites
-- ContractEnumeration defines this local tactic. Parsing a file does not
-- execute its declarations.
local syntax "unfold_enumerate" ident : tactic

section
open Lean

private def spanKey (k : Lean.Expr) : Bool :=
  let pair := mkApp2 (mkConst ``Prod [.zero,.zero]) (mkConst ``Nat)
  let key := pair (pair (mkConst ``Nat))
  (k.find? fun e => e.isConstOf ``Surface.Span || e == key).isSome

private def tables (env : Environment) : List Name := Id.run do
  let mut fields := [`typed]
  for f in getStructureFields env ``Surface.Check.St do
    let some info := env.find? (``Surface.Check.St ++ f) | continue
    let t := info.type.getForallBody
    if t.isAppOf ``Std.HashMap || t.isAppOf ``Std.HashSet then
      if let some k := t.getAppArgs[0]? then
        if spanKey k then fields := f :: fields
  return fields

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
        if fields.contains f then targets := targets.push f.toString
    unless targets.isEmpty do found := found.push (owner ++ "." ++ "+".intercalate targets.toList)
  if stx.isOfKind ``Parser.Term.app then
    let f := match stx[0].getId with
      | .str _ last => Name.mkSimple last
      | _ => .anonymous
    if [`noteRes,`notePat,`expectedV].contains f then
      found := found.push (owner ++ "." ++ toString f)
  for child in stx.getArgs do found := found ++ writes fields owner child
  return found

private def inventory (env : Environment) (dir : System.FilePath) : IO (Array String) := do
  let fields := tables env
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
    indexed := indexed.push (if ["notePat","noteRes","expectedV"].any (s.endsWith ·)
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

-- Run each helper caller with each recording mode. Inventory physical
-- updates separately so an additional insert in a covered function fails.
private def sweep (poison : Bool) : IO (Array String) := do
  let mut covered := #[]
  let modes := [initial, {initial with inMono := true}, {initial with synthetic := true}]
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
  return covered

private def verify (sites clean conflicts : Array String) : Except String Unit := do
  if sites.isEmpty then throw "empty checker inventory"
  for xs in [sites,clean,conflicts] do
    unless xs.toList.eraseDups.length == xs.size do throw "duplicate checker site"
  for s in sites do
    unless clean.contains s do throw s!"{s} lacks a fixture"
    unless conflicts.contains s do throw s!"{s} lacks a conflict test"
  for s in clean ++ conflicts do unless sites.contains s do throw s!"stale checker control {s}"

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let file : System.FilePath := ← Lean.getFileName
  let some dir := file.parent | throwError "expected a script path"
  let sites ← inventory env (dir / ".." / ".." / "Surface" / "Surface" / "Check")
  let clean ← sweep false
  let conflicts ← sweep true
  if let .error e := verify sites clean conflicts then throwError "{e}"
  let extra ← Lean.Parser.testParseModule env "New.lean"
    "def added (s : St) := { s with patTy := s.patTy.insert (0,0,1) .nat }"
  let more := writes (tables env) "New" extra
  unless more.size == 1 && (verify (sites ++ more) clean conflicts).toOption.isNone do
    throwError "an uncovered checker write passed"
  for s in sites do
    unless (verify sites (clean.erase s) conflicts).toOption.isNone &&
        (verify sites clean (conflicts.erase s)).toOption.isNone do
      throwError "gate missed absent evidence for {s}"
  IO.println s!"Checked {sites.size} checker write sites with clean and conflicting inputs"

end CheckerWrites
