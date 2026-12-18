import Lean.CoreM
import Lean.Util.CollectAxioms
import Pipeline.Surface.Tr.Model
import Pipeline.Surface.Tr.Whole.Records.BodyProvenance
import Pipeline.Surface.Tr.Whole.Records.BodyLimits
import Pipeline.Surface.Tr.Whole.Records.BodyEntry
import Pipeline.Surface.Tr.Whole.Records.BodyExprRuns
import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoots
import Pipeline.Surface.Tr.Whole.Records.CheckerSchedule
import Pipeline.Surface.Tr.Whole.Records.JointReach

/-! Graph-level controls for #440. Limit fixtures require a successful recording
check. The ill-typed or-pattern must fail before selection. -/
namespace WholeBodyLimits
open Surface
open Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLimits
open Pipeline.Surface.Tr.Fragment.Whole.Records.BodyEntry (Entry entryAt)

private def ident (x : String) (lo : Nat) : Ident := ⟨x, lo, lo + x.utf8ByteSize⟩
private def path (x : String) (lo : Nat) : Path := ⟨[ident x lo], (ident x lo).span⟩
private def ty (x : String) (lo : Nat) : TypeExpr :=
  .mk (.path (path x lo) []) (ident x lo).span
private def applied (name : String) (p : Nat) (t : TypeExpr) : TypeExpr :=
  .mk (.path (path name p) [t]) ⟨p,t.sp.hi+1⟩
private def ref (x : String) (lo : Nat) : Expr :=
  .mk (.path (path x lo)) (ident x lo).span

private def entry (x : String) (o : Nat) : ModelEntry :=
  let sp : Span := ⟨o + 8, o + 15 + x.length⟩
  .set (ident x o) (.mk (.path ⟨[ident "State" (o + 8), ident x (o + 15)], sp⟩) sp) ⟨o, sp.hi + 1⟩

-- State { x: value } or State { x }, followed by the identity action.
private def graph (field : TypeExpr) (value : Option Expr) (decls : List Item := [])
    (initBody : Option Block := none) (predicate : Option FnItem := none)
    (setting := "invariants") (nextTail : Option Expr := none) (extra : List FnItem := [])
    (settings : List ModelEntry := []) (namedNext := false)
    (initial : ModelEntry := entry "init" 232) (nextBody : Option Block := none) : Graph :=
  let init : FnItem := ⟨false, .action, ident "init" 80, none, [], ty "State" 90,
    .mk [] (.mk (.struct (path "State" 101) [] [(ident "x" 110, value)] none)
      ⟨101, 171⟩) ⟨99, 174⟩, ⟨75, 174⟩, []⟩
  let next : FnItem := ⟨false, .action, ident "next" 185, some ⟨.move, 190, 194⟩, [],
    ty "State" 199, .mk [] (nextTail.getD (.mk .selfValue ⟨210, 214⟩)) ⟨208, 216⟩, ⟨178, 216⟩, []⟩
  let next := if namedNext then
    { next with selfParam := none, params := [.mk (ident "s" 191) (ty "State" 193) ⟨191,198⟩],
                body := .mk [] (ref "s" 210) ⟨208,216⟩ }
    else { next with body := nextBody.getD next.body }
  let init := { init with body := initBody.getD init.body }
  let requests := predicate.toList.map fun _ =>
    let p : Path := ⟨[ident "State" 315, ident "test" 322], ⟨315, 326⟩⟩
    ModelEntry.set (ident setting 300)
      (.mk (.seq [.mk (.path p) p.span]) ⟨314, 327⟩) ⟨300, 328⟩
  let items : List Item := decls ++ [
    .struct ⟨ident "State" 33, [], [⟨ident "x" 41, field, ⟨41, 60⟩⟩], [], ⟨26, 62⟩⟩,
    .impl { ty := ident "State" 68, typeParams := [], traitPath := none, traitArgs := [],
            tyArgs := [], span := ⟨63, 218⟩, items := [init, next] ++ predicate.toList ++ extra },
    .model ⟨ident "demo" 225, none, ([initial, entry "next" 260] ++ requests ++ settings),
      ⟨219, 330⟩⟩]
  ⟨"limits.spock", ".", ["demo"], [("demo", none)], [⟨"limits.spock", some "limits", ⟨items⟩⟩]⟩

-- ICR #11. Compare the key observation with the translated set and
-- the production map draw, including the whole model.
private def foldedGraph (keys : Expr) (decls : List Item) (methods : List FnItem)
    (step : Bool) : Graph :=
  let vals := Expr.mk (.set [.mk (.int 1) ⟨11042,11043⟩]) ⟨11041,11044⟩
  let maps := Expr.mk (.call (ref "maps" 11025) [.mk none keys,.mk none vals]) ⟨11025,11045⟩
  let pick := Expr.mk (.call (ref "one_of" 11018) [.mk none maps]) ⟨11018,11046⟩
  let draw := Stmt.let_ (.mk (.path (path "m" 11014)) ⟨11014,11015⟩) none pick ⟨11010,11047⟩
  let one := Expr.mk (.int 1) ⟨12011,12012⟩
  if step then
    graph (ty "Int" 45) (some one) decls (extra := methods)
      (nextBody := some (.mk [draw] (.mk .selfValue ⟨12000,12004⟩) ⟨208,12016⟩))
  else
    let tail := Expr.mk (.struct (path "State" 12000) []
      [(ident "x" 12008, some one)] none) ⟨12000,12014⟩
    graph (ty "Int" 45) none decls (initBody := some (.mk [draw] tail ⟨99,12016⟩))

open Pipeline.Surface.Tr in
private def foldedKeys (label : String) (lo : Int) (hi : Expr) (incl : Bool)
    (expected : Option Nat) (decls : List Item := []) (methods : List FnItem := []) : IO Unit := do
  let keys := Expr.mk (.range (.mk (.int lo) ⟨11030,11031⟩) hi incl) ⟨11030,11038⟩
  let step := !methods.isEmpty
  let g := foldedGraph keys decls methods step
  let st ← IO.ofExcept ((Check.checkModel g "demo" true).mapError (·.msg))
  let .ok rs := roots st | throw <| IO.userError s!"{label} failed selection"
  unless rs.initial.key == "State::init" && rs.next.key == "State::next" &&
      rs.tests.isEmpty && st.effects.isEmpty do throw <| IO.userError s!"{label} unexpected requests"
  for root in [rs.initial,rs.next] do
    let _ ← IO.ofExcept ((entryAt st root.key).mapError (·.msg))
  let r := if step then rs.next else rs.initial
  let c := Cx.forCall st r.unit r.key r.fn.name.text
  let (_,layout) ← IO.ofExcept (stateOf st)
  let ctx := if step then c.bindState r.fn else c
  let Γ : TypedTLA.TyEnv := if step then Pipeline.Model.selfTy layout else fun _ => none
  let .ok ⟨.set .int,t⟩ := tr 998 .empty Γ ctx keys
    | throw <| IO.userError s!"{label} keys did not translate"
  let quoted := closedElems (Φ := .empty) (Γ := Γ) "maps" .int t.e
  let observed ← match enumeration c keys with
    | .ok (.closed n) => pure (some n)
    | .ok (.fallback _) => pure none
    | .error msg => throw <| IO.userError s!"{label} uncertain keys: {msg}"
  let result := scan st
  let act := stepActOf st layout (r.fn,r.unit,r.key) Γ step
  let whole := trModel st
  let count := quoted.toOption.map List.length
  unless observed == expected && count == expected do
    throw <| IO.userError s!"{label} expected {expected}, observed {observed}, quoted {count}, scan {repr result}"
  match expected, result, act, whole with
  | some n, .error ⟨.limit .bodyFuel,0,key,⟨11030,11038⟩,_⟩,
      .error "translator: out of fuel", .error "translator: out of fuel" =>
    unless n ≥ 998 && key == r.key do throw <| IO.userError s!"{label} wrong fuel refusal"
  | n, .ok (), .ok _, .ok model =>
    unless step do
      let (states,failed) := TypedTLA.evalActionM model.M.cfg (fun _ => none) model.M.init
      match n with
      | none => unless failed && states.isEmpty do
          throw <| IO.userError s!"{label} fallback hid the failing initializer"
      | some _ => unless !failed && states == [.int 1] do
          throw <| IO.userError s!"{label} lost a valid initializer"
    unless n.getD 0 < 998 do throw <| IO.userError s!"{label} bypassed the closed draw budget"
  | _, _, _, _ => throw <| IO.userError s!"{label} inconsistent map budget, scan {repr result}"

#eval show IO Unit from do
  let top : Int := 9223372036854775808
  let lit (i : Int) : Expr := .mk (.int i) ⟨11036,11037⟩
  let neg := Expr.mk (.unary .neg (lit (-top))) ⟨11035,11037⟩
  let block := Expr.mk (.block (.mk [] (lit top) ⟨11034,11038⟩)) ⟨11034,11038⟩
  foldedKeys "MAX" (top-1001) (lit (top-1)) false (some 1000)
  foldedKeys "MAX+1" (top-1000) (lit top) false none
  foldedKeys "negated MIN" (top-1000) neg false none
  foldedKeys "issue 524" (top-1) neg false none
  foldedKeys "empty block" (top-1000) block false none
  foldedKeys "single key" (top-1) (lit top) false none
  foldedKeys "inclusive overflow" (top-1000) (lit top) true none
  foldedKeys "overflow before negation" (-top) (.mk (.unary .neg (lit top)) ⟨11035,11037⟩) false none
  foldedKeys "failed lower before MIN" top (lit (-top)) false none
  foldedKeys "valid singleton" (top-2) (lit (top-1)) false (some 1)
  foldedKeys "MIN" (-top) (lit (-top)) false (some 0)
  foldedKeys "MAX+2" (top-1) (lit (top+1)) false none
  let add := Expr.mk (.binary .add (.mk (.int (top-1)) ⟨11032,11033⟩) (lit 1)) ⟨11032,11037⟩
  foldedKeys "checked addition" (top-1) add false none
  let value := Expr.mk (.int top) ⟨501,502⟩
  let cn := Item.const ⟨ident "K" 460, ty "Int" 470, some value, ⟨450,505⟩⟩
  foldedKeys "constant" (top-1000) (ref "K" 11034) false none [cn]
  let fn : FnItem := ⟨false,.fn,ident "hi" 461,none,[],ty "Int" 475,
    .mk [] value ⟨500,505⟩,⟨458,505⟩,[]⟩
  let call := Expr.mk (.call (ref "hi" 11033) []) ⟨11033,11037⟩
  foldedKeys "inline" (top-1000) call false none [.fn fn]
  let method := { fn with
    selfParam := some ⟨.move,466,470⟩
    body := .mk [] (.mk (.int 1000) ⟨501,502⟩) ⟨500,505⟩ }
  let member := Expr.mk (.method (.mk .selfValue ⟨11031,11035⟩) (ident "hi" 11036) []) ⟨11031,11038⟩
  foldedKeys "receiver exclusive" 0 member false (some 1000) [] [method]
  foldedKeys "receiver inclusive" 0 member true (some 1001) [] [method]
  let inner := Expr.mk (.range (.mk (.int (top-1)) ⟨520,521⟩)
    (.mk (.int top) ⟨524,525⟩) false) ⟨520,525⟩
  let bind := Stmt.let_ (.mk (.path (path "r" 516)) ⟨516,517⟩) none inner ⟨512,526⟩
  let nested := Expr.mk (.block (.mk [bind] (lit 3) ⟨510,11037⟩)) ⟨510,11037⟩
  foldedKeys "nested exclusive range" 0 nested true none
  let read := { method with
    body := .mk [] (.mk (.field (.mk .selfValue ⟨501,505⟩) (ident "x" 506)) ⟨501,507⟩) ⟨500,508⟩ }
  foldedKeys "used receiver" 0 member true none [] [read]
  IO.println "Checked folded exclusive keys, checked overflow and unused receivers"

-- The magnitude is a signed Int, but the negated value is a u64.
-- The unused binding must not turn a closed draw into fallback.
private def unsignedNegation (n : Nat) : IO Unit := do
  let operand := Expr.mk (.int (-9223372036854775808)) ⟨530,550⟩
  let neg := Expr.mk (.unary .neg operand) ⟨528,551⟩
  let bind := Stmt.let_ (.mk (.path (path "z" 516)) ⟨516,517⟩)
    (some (ty "u64" 519)) neg ⟨512,552⟩
  let hi := Expr.mk (.block (.mk [bind] (.mk (.int n) ⟨553,557⟩) ⟨510,558⟩)) ⟨510,558⟩
  foldedKeys s!"negated MIN at u64, {n} keys" 0 hi false (some n)
  IO.println s!"Checked u64 negation of MIN, map size {n}"

#eval unsignedNegation 1
#eval unsignedNegation 1000

-- ICR #9. The receiver and the lexical path can name distinct atoms.
private def keyCall : Expr := .mk (.method (ref "a" 11030) (ident "keys" 11032) []) ⟨11030,11038⟩

private def shadowGraph (shadow : String) (hi : Int) (ordinary : Bool) : Graph :=
  let decl := Item.type ⟨ident "Tag" 10, [], .atoms, ⟨5,14⟩⟩
  let tags := ModelEntry.atoms (ident "Tag" 403) [ident "A" 410, ident "B" 413] ⟨398,416⟩
  let ca := Item.const ⟨ident "a" 355,ty "Tag" 358,none,⟨349,362⟩⟩
  let va := ModelEntry.const (ident "a" 425) (ref "A" 429) ⟨419,431⟩
  let cb := Item.const ⟨ident "b" 366,ty "Tag" 369,none,⟨363,373⟩⟩
  let vb := ModelEntry.const (ident "b" 435) (ref "B" 439) ⟨432,441⟩
  let local_ := Stmt.let_ (.mk (.path (path shadow 510)) ⟨510,514⟩) none (ref "b" 517) ⟨506,519⟩
  let lhs := if ordinary then ref "self" 525 else Expr.mk .selfValue ⟨525,529⟩
  let cond := Expr.mk (.binary .eq lhs (ref "a" 533)) ⟨525,534⟩
  let range (o : Nat) (h : Int) := Expr.mk (.range (.mk (.int 0) ⟨o,o+1⟩)
    (.mk (.int h) ⟨o+4,o+7⟩) true) ⟨o,o+7⟩
  let body := Expr.mk (.if_ cond (.mk [] (range 540 hi) ⟨538,548⟩)
    (some (range 555 0))) ⟨521,563⟩
  let fn : FnItem := ⟨false,.fn,ident "keys" 461,some ⟨.move,466,470⟩,[],
    applied "Set" 475 (ty "Int" 479),.mk [local_] body ⟨500,565⟩,⟨458,565⟩,[]⟩
  let impl := Item.impl { ty := ident "Tag" 450, typeParams := [], traitPath := none,
                          traitArgs := [], tyArgs := [], span := ⟨445,568⟩, items := [fn] }
  let vals := Expr.mk (.set [.mk (.int 1) ⟨11042,11043⟩]) ⟨11041,11044⟩
  let maps := Expr.mk (.call (ref "maps" 11025) [.mk none keyCall,.mk none vals]) ⟨11025,11045⟩
  let pick := Expr.mk (.call (ref "one_of" 11018) [.mk none maps]) ⟨11018,11046⟩
  let draw := Stmt.let_ (.mk (.path (path "m" 11014)) ⟨11014,11015⟩) none pick ⟨11010,11047⟩
  let tail := Expr.mk (.struct (path "State" 12000) []
    [(ident "x" 12008, some (.mk (.int 1) ⟨12011,12012⟩))] none) ⟨12000,12014⟩
  graph (ty "Int" 45) none [decl,ca,cb,impl] (initBody := some (.mk [draw] tail ⟨99,12016⟩))
    (settings := [tags,va,vb])

open Pipeline.Surface.Tr in
private def receiverCount (shadow : String) (hi : Int) (ordinary : Bool) (expected : Nat) :
    IO Unit := do
  let g := shadowGraph shadow hi ordinary
  let st ← IO.ofExcept ((Check.checkModel g "demo" true).mapError (·.msg))
  let .ok rs := roots st | throw <| IO.userError "receiver graph failed selection"
  let r := rs.initial
  unless r.key == "State::init" && rs.next.key == "State::next" &&
      rs.tests.isEmpty && st.effects.isEmpty do throw <| IO.userError "unexpected receiver roots"
  for root in [rs.initial,rs.next] do
    let _ ← IO.ofExcept ((entryAt st root.key).mapError (·.msg))
  let c := Cx.forCall st r.unit r.key r.fn.name.text
  let (_,layout) ← IO.ofExcept (stateOf st)
  let term ← IO.ofExcept (tr 998 .empty (fun _ => none) c keyCall)
  let keys ← IO.ofExcept (closedElems (Φ := .empty) (Γ := fun _ => none) "maps" .int term.tm.e)
  let .ok (.closed count) := enumeration c keyCall
    | throw <| IO.userError "observer lost the closed key range"
  let label := s!"binder {shadow}, path {ordinary}, upper {hi}"
  let init := stepActOf st layout (r.fn,r.unit,r.key) (fun _ => none) false
  let result := scan st
  unless keys.length == expected && count == expected do
    throw <| IO.userError s!"{label}: expected {expected}, observed {count}, translated {keys.length}, scan {repr result}"
  match expected, result, init, trModel st with
  | 1000, .error ⟨.limit .bodyFuel,0,"State::init",⟨11030,11038⟩,_⟩,
      .error "translator: out of fuel", .error "translator: out of fuel" => pure ()
  | n, .ok (), .ok _, .ok _ => unless n < 998 do throw <| IO.userError s!"{label}: accepted too many keys"
  | _, _, _, _ => throw <| IO.userError s!"{label}: inconsistent map budget, scan {repr result}"

#eval show IO Unit from do
  receiverCount "self" 999 false 1000
  receiverCount "test" 999 false 1000
  receiverCount "self" 45 false 46
  receiverCount "self" 45 true 1
  receiverCount "test" 45 true 46
  IO.println "Checked receiver and shadowed local map key counts at 1000, 46 and 1"

-- Rechecking a source occurrence is separate from duplicating its syntax.
-- The extra expression check on st comes after the completed run.
open Pipeline.Surface.Tr in
#eval show IO Unit from do
  let sp : Span := ⟨608,609⟩
  let e : Expr := .mk (.int 7) sp
  let guard := Stmt.requireLet (.mk (.int 7) ⟨603,604⟩) e ⟨590,610⟩
  let sample (xs : List Stmt) := graph (ty "Int" 45) (some (.mk (.int 1) ⟨114,115⟩))
    (nextBody := some (.mk (guard :: xs) (.mk .selfValue ⟨650,654⟩) ⟨589,655⟩))
  let st ← IO.ofExcept ((Check.checkModel (sample []) "demo" true).mapError (·.msg))
  let .ok rs := roots st | throw <| IO.userError "integer guard failed selection"
  let r := rs.next
  let before ← IO.ofExcept ((entryAt st r.key).mapError (·.msg))
  let (_,entered) ← IO.ofExcept ((Check.enter.run before).mapError (·.msg))
  let (v,post) ← IO.ofExcept (((Check.exprAt (checkDepth-2) e none).run entered).mapError (·.msg))
  let read (s : Check.St) := (Cx.forCall s r.unit r.key r.fn.name.text).tyAtRec r.unit sp
  unless v.ty == .int && read post == some v.ty && read st == some v.ty && (scan st).isOk do
    throw <| IO.userError "the committed guard lost its integer recording"
  let bind (rhs : Expr) := Stmt.let_ (.mk (.path (path "x" 615)) ⟨615,616⟩)
    (some (ty "Nat" 619)) rhs ⟨612,630⟩
  let apart ← IO.ofExcept ((Check.checkModel (sample [bind (.mk (.int 7) ⟨628,629⟩)])
    "demo" true).mapError (·.msg))
  unless read apart == some v.ty && apart.tyAt.get? (0,628,629) == some .nat && (scan apart).isOk do
    throw <| IO.userError "unrelated write changed the guard"
  let (w,changed) ← IO.ofExcept
    (((Check.exprAt (checkDepth-2) e (some .nat)).run st).mapError (·.msg))
  unless w.ty == .nat && read changed == some .nat && (roots changed).isOk && (scan changed).isOk do
    throw <| IO.userError "unexpected result after replaying the same guard site"
  let input := Pipeline.Surface.Tr.Fragment.Whole.Records.BodyEntry.recordingStart changed
  let (_,committed) ← IO.ofExcept (((Check.run false).run input).mapError (·.msg))
  unless read committed == some v.ty do
    throw <| IO.userError "committed replay did not recover the original guard"
  let aliased ← IO.ofExcept ((Check.checkModel (sample [bind e]) "demo" true).mapError (·.msg))
  let c := Cx.forCall aliased r.unit r.key r.fn.name.text
  unless read aliased == some .nat && (site c sp).isOk do
    throw <| IO.userError "expected the occurrence check alone to catch the overwritten guard"
  let .error (.alias 0 (.expression,608,609)) := checkSpans aliased
    | throw <| IO.userError "duplicate syntax did not hit the occurrence check"
  let .error ⟨.limit .siteConflict,0,_,s,_⟩ := roots aliased
    | throw <| IO.userError "duplicate syntax escaped selection"
  unless s == sp do throw <| IO.userError "selection rejected the wrong occurrence"
  IO.println "Checked committed guard, disjoint write, same-site replay and duplicate syntax"

-- A recorded Option<Nat> to Option<Int> conversion still walks the
-- entire type, even though the destination contains no Nat.
private def optionConversion (n : Nat) : Graph :=
  let decl (p : Nat) (name leaf : String) (rhs : Expr) :=
    let t := (List.range n).foldr (fun i a => applied "Option" (p+8+8*i) a)
      (ty leaf (p+8+8*n))
    Stmt.let_ (.mk (.path (path name (p+4))) ⟨p+4,p+5⟩) (some t) rhs ⟨p,rhs.sp.hi+1⟩
  let inner : Block := .mk [decl 500 "a" "Nat" (ref "None" 1200),
    decl 1300 "b" "Int" (ref "a" 2000)] (.mk (.bool true) ⟨2006,2010⟩) ⟨490,2013⟩
  let ok := Stmt.let_ (.mk (.path (path "ok" 485)) ⟨485,487⟩) none
    (.mk (.block inner) ⟨490,2013⟩) ⟨481,2014⟩
  let g := graph (ty "Int" 45) (some (.mk (.int 1) ⟨115,116⟩))
    (nextBody := some (.mk [ok] (.mk .selfValue ⟨2016,2020⟩) ⟨208,2022⟩))
  { g with files := g.files.map fun f => { f with ast := ⟨f.ast.items.map fun
    | .impl i => .impl { i with span := ⟨63,2024⟩, items := i.items.map fun fn =>
        if fn.name.text == "next" then { fn with span := ⟨178,2022⟩ } else fn }
    | .model _ => .model ⟨ident "demo" 2032, none,
        [entry "init" 2040, entry "next" 2070], ⟨2026,2100⟩⟩
    | x => x⟩ } }

open Pipeline.Surface.Tr in
#eval show IO Unit from do
  for n in [63,64] do
    let st ← IO.ofExcept ((Check.checkModel (optionConversion n) "demo" true).mapError (·.msg))
    let .ok rs := roots st | throw <| IO.userError s!"Option depth {n} failed selection"
    let r := rs.next
    let cx := (Cx.forCall st r.unit r.key r.fn.name.text).bind "a"
    let nest (t : Check.Ty) := (List.range n).foldl (fun a _ => Check.Ty.option a) t
    let read := ref "a" 2000
    unless r.key == "State::next" && r.unit == 0 &&
        cx.tyAtRec 0 read.sp == some (nest .nat) && cx.wantAtRec 0 read.sp == some (nest .int) do
      throw <| IO.userError s!"Option depth {n} lost the recorded conversion at the local read"
    let src ← IO.ofExcept (cx.lay (nest .nat))
    let Γ := fun x => if x == cx.name "a" then some src else none
    let _ ← IO.ofExcept (tr 999 .empty Γ {cx with met := some (0,2000,2001)} read)
    let translated := (trModel st).map fun _ => ()
    match n, scan st, translated with
    | 63, .ok (), .ok _ => pure ()
    | 64, .error ⟨.limit .natDepth,0,"State::next",⟨2000,2001⟩,_⟩,
        .error "translator: out of fuel" => pure ()
    | 64, .ok (), .error "translator: out of fuel" =>
      throw <| IO.userError "scan accepted 64 recorded Option layers but translation exhausted fuel"
    | _, report, result =>
      throw <| IO.userError s!"Option depth {n}, scan {repr report}, translation {repr result}"
  IO.println "Checked recorded Option conversion at 63 and 64 layers"

-- Spend the production budget one guard at a time.
private def guardStmts (count : Nat) : List Stmt :=
  (List.range count).map fun i =>
    let n := 600 + 16*i
    Stmt.require (.mk (.bool true) ⟨n+8,n+12⟩) ⟨n,n+13⟩

private def guardedNext (guards : Nat) (ann : TypeExpr) (last : List Stmt)
    (tail : Expr := .mk .selfValue ⟨17120,17124⟩) (decls : List Item := [])
    (initial := ref "None" 555) : Graph :=
  let bind := Stmt.let_ (.mk (.path (path "x" 510)) ⟨510,511⟩) (some ann)
    initial ⟨506,559⟩
  graph (ty "Int" 45) (some (.mk (.int 1) ⟨114,115⟩)) decls
    (nextBody := some (.mk (bind :: guardStmts guards ++ last) tail ⟨500,17126⟩))

-- The same suffix reaches a rule unique to static checking after an
-- ordinary annotated binding. Recording by itself cannot exclude it.
#eval show IO Unit from do
  let site : Span := ⟨17020,17023⟩
  let sample (value : Expr) :=
    let stmt := Stmt.let_ (.mk (.path (path "y" 17016)) ⟨17016,17017⟩) none value ⟨17012,17024⟩
    guardedNext 0 (ty "Int" 520) [stmt] (initial := .mk (.int 1) ⟨550,551⟩)
  let wide := sample (.mk (.charLit 'a') site)
  let st ← IO.ofExcept ((Check.checkStatic wide "demo" true).mapError (·.msg))
  unless st.record && st.staticOnly do throw <| IO.userError "expected a static recording"
  let .error d := Check.checkModel wide "demo" true
    | throw <| IO.userError "character literal escaped static checking"
  unless d.span == site && d.msg == "unsupported char literal" do
    throw <| IO.userError s!"unexpected literal diagnostic {d.msg}"
  let plain := sample (.mk (.int 111) site)
  let st ← IO.ofExcept ((Check.checkModel plain "demo" true).mapError (·.msg))
  let .ok rs := roots st | throw <| IO.userError "ordinary suffix failed selection"
  let before ← IO.ofExcept ((entryAt st rs.next.key).mapError (·.msg))
  let .mk (head :: _) _ _ := rs.next.fn.body | throw <| IO.userError "missing first binding"
  let (_,entered) ← IO.ofExcept ((Check.enter.run before).mapError (·.msg))
  let (_,suffix) ← IO.ofExcept (((Check.stepStmtAt (checkDepth-1) head).run entered).mapError (·.msg))
  unless suffix.record && !suffix.staticOnly && (scan st).isOk do
    throw <| IO.userError "unexpected checker modes or scan refusal on the integer control"
  IO.println "Checked ordinary and static recording after an annotated binding"

private def optionBool : TypeExpr :=
  .mk (.path (path "Option" 530) [ty "Bool" 537]) ⟨530,542⟩

private def checkNextFuel (label : String) (g : Graph) (expected : Option Span)
    (recorded : Check.St → Bool) (owner := "State::next") : IO Unit := do
  let st ← IO.ofExcept ((Check.checkModel g "demo" true).mapError (·.msg))
  let .ok rs := roots st | throw <| IO.userError s!"{label} failed selection"
  let r := rs.next
  unless r.key == "State::next" && r.unit == 0 && recorded st do
    throw <| IO.userError s!"{label} missing next or its recording"
  let report := scan st
  let (_, layout) ← IO.ofExcept (Pipeline.Surface.Tr.stateOf st)
  let step := Pipeline.Surface.Tr.stepActOf st layout (r.fn, r.unit, r.key)
    (Pipeline.Model.selfTy layout) true
  let err := match step with | .ok _ => none | .error msg => some msg
  let site ← match report with
    | .ok () => pure none
    | .error ⟨.limit .bodyFuel, 0, key, sp, _⟩ => do
      unless key == owner do throw <| IO.userError s!"{label} fuel owner {repr key}, expected {repr owner}"
      pure (some sp)
    | .error issue => throw <| IO.userError s!"{label} unexpected problem {repr issue}"
  unless site == expected && err == expected.map (fun _ => Pipeline.Surface.Tr.exhausted) do
    throw <| IO.userError s!"{label} expected fuel site {repr expected}, scan {repr site}, translation {repr err}"

private def checkPatternFuel (label : String) (g : Graph) (expected : Option Span) : IO Unit :=
  checkNextFuel label g expected fun st => st.resAt.get? (0,17050,17051) == some (.local_ "x")

#eval show IO Unit from do
  let tail := Expr.mk (.any [] (.arms [])) ⟨17120,17124⟩
  for count in [997,998] do
    let g := graph (ty "Int" 45) (some (.mk (.int 1) ⟨114,115⟩))
      (nextBody := some (.mk (guardStmts count) tail ⟨500,17126⟩))
    let last := 600 + 16*(count-1)
    checkNextFuel s!"empty any after {count} guards" g (if count == 998 then some tail.sp else none)
      fun st => st.tyAt.get? (0,last+8,last+12) == some .bool
  IO.println "Checked empty any at one and two fuel"

private def outerBinders : List Binder :=
  [.mk (.mk (.path (path "i" 17030)) ⟨17030,17031⟩) (.in_ (ref "xs" 17035)) ⟨17030,17037⟩,
   .mk (.mk (.path (path "j" 17040)) ⟨17040,17041⟩) (.in_ (ref "xs" 17045)) ⟨17040,17047⟩]

private def bindSets (xs : Expr) (ann : Option TypeExpr := none) : Stmt :=
  .let_ (.mk (.path (path "xs" 510)) ⟨510,512⟩) ann xs ⟨506,580⟩

private def outerBody (count : Nat) (xs : Expr) (kind : ExprKind)
    (ann : Option TypeExpr := none) : Block :=
  let save := Stmt.let_ (.mk (.path (path "out" 17008)) ⟨17008,17011⟩) none
    (.mk kind ⟨17020,17070⟩) ⟨17004,17071⟩
  .mk (bindSets xs ann :: guardStmts count ++ [save]) (.mk .selfValue ⟨17120,17124⟩) ⟨500,17126⟩

private def outerTypes (t : Check.Ty) (st : Check.St) : Bool :=
  st.patTy.get? (0,17030,17031) == some t && st.patTy.get? (0,17040,17041) == some t

private def nestedSets (leaf : ExprKind) : Expr :=
  let a := Expr.mk (.set [.mk leaf ⟨530,534⟩]) ⟨529,535⟩
  .mk (.set [.mk (.set [a]) ⟨528,536⟩]) ⟨527,537⟩

#eval show IO Unit from do
  let comp := ExprKind.setOf (.mk (.bool true) ⟨17021,17025⟩) outerBinders none
  for count in [988,989] do
    let g := graph (ty "Int" 45) (some (.mk (.int 1) ⟨114,115⟩))
      (nextBody := some (outerBody count (nestedSets (.bool true)) comp))
    let site := if count == 989 then some (⟨17030,17037⟩ : Span) else none
    checkNextFuel s!"outer sets after {count} guards" g site (outerTypes (.set (.set .bool)))
  IO.println "Checked outer set enumeration after 988 and 989 guards"

private def typedBinder (dom : TypeExpr) : Binder :=
  .mk (.mk (.path (path "i" 17030)) ⟨17030,17031⟩) (.type dom) ⟨17030,dom.sp.hi⟩

-- Type binders enter typeDom before the optional outer enumeration.
-- Use the same projection and inner expression binder on both sides of
-- each boundary, so a change of strategy cannot mask an exhausted call.
private def checkTypeDomain (label : String) (dom : TypeExpr) (fits : Nat)
    (recorded : Check.Ty → Bool) (decls : List Item := [])
    (failure : Option (String × Span) := none) : IO Unit := do
  let bs : List Binder := [typedBinder dom,
    .mk (.mk (.path (path "j" 17060)) ⟨17060,17061⟩) (.in_ (ref "xs" 17065)) ⟨17060,17067⟩]
  let comp := ExprKind.setOf (.mk (.bool true) ⟨17021,17025⟩) bs none
  for count in [fits,fits+1] do
    let body := outerBody count (nestedSets (.bool true)) comp
    let g := graph (ty "Int" 45) (some (.mk (.int 1) ⟨114,115⟩)) decls (nextBody := some body)
    let (owner,sp) := failure.getD ("State::next", ⟨17030,dom.sp.hi⟩)
    let expected := if count == fits then none else some sp
    checkNextFuel s!"{label} after {count} guards" g expected (owner := owner) fun st =>
      (st.patTy.get? (0,17030,17031)).any recorded &&
      st.patTy.get? (0,17060,17061) == some (.set (.set .bool))

private def nestedSetType := applied "Set" 17033 (applied "Set" 17037 (ty "Bool" 17041))

#eval show IO Unit from do
  checkTypeDomain "Set<Set<Bool>>" nestedSetType 986 (· == .set (.set .bool))
  IO.println "Checked nested set type binder after 986 and 987 guards"

-- A single name in mapOf, choose and sum goes straight to binderDom.
-- The other consumers spend one unit on their own recursive dispatch.
#eval show IO Unit from do
  let bs := [typedBinder nestedSetType]
  let v := Expr.mk (.bool true) ⟨17060,17064⟩
  let p := Block.mk [] v ⟨17058,17066⟩
  let run (label : String) (fits : Nat) (body : Nat → Block)
      (dom := nestedSetType) (t : Check.Ty := .set (.set .bool)) : IO Unit := do
    for count in [fits,fits+1] do
      let g := graph (ty "Int" 45) (some (.mk (.int 1) ⟨114,115⟩)) (nextBody := some (body count))
      let site := if count == fits then none else some (⟨17030,dom.sp.hi⟩ : Span)
      checkNextFuel s!"typed {label} after {count} guards" g site fun st =>
        st.patTy.get? (0,17030,17031) == some t
  let save (k : ExprKind) (n : Nat) := outerBody n (nestedSets (.bool true)) k
  let leaf := ty "Bool" 17033
  run "Bool" 990 (save (.setOf v [typedBinder leaf] none)) leaf .bool
  run "final binder" 986 (save (.setOf v bs none))
  run "sequence" 986 (save (.seqOf v bs none))
  run "all" 986 (save (.quant .all bs p))
  run "exists" 986 (save (.quant .exists_ bs p))
  run "map" 987 (save (.mapOf (ref "i" 17021) v bs))
  run "choose" 987 (save (.quant .choose bs p))
  run "sum" 987 (save (.quant .sum bs (.mk [] (.mk (.int 1) ⟨17055,17056⟩) ⟨17053,17061⟩)))
  run "any" 990 fun n => .mk (guardStmts n) (.mk (.any bs (.arms [])) ⟨17020,17070⟩) ⟨500,17126⟩
  -- The option dispatch puts the boundary above the cost of the tuple key.
  let opts := applied "Set" 17033 (applied "Option" 17037 (ty "Bool" 17044))
  let key := Expr.mk (.tuple [ref "i" 17022,ref "j" 17024]) ⟨17021,17026⟩
  let j := Binder.mk (.mk (.path (path "j" 17052)) ⟨17052,17053⟩)
    (.in_ (ref "xs" 17057)) ⟨17052,17059⟩
  run "tuple map" 985 (save (.mapOf key v [typedBinder opts,j])) opts (.set (.option .bool))
  IO.println "Checked type domains in final set, sequence, quantifiers, map and any"

#eval show IO Unit from do
  let map (k v : TypeExpr) := TypeExpr.mk (.path (path "Map" 17033) [k,v]) ⟨17033,v.sp.hi+1⟩
  let sets (i : Nat) := applied "Set" i (ty "Bool" (i+4))
  checkTypeDomain "map keys" (map (sets 17037) (ty "Bool" 17048)) 986 (· == .map (.set .bool) .bool)
  checkTypeDomain "map values" (map (ty "Bool" 17037) (sets 17043)) 986 (· == .map .bool (.set .bool))
  IO.println "Checked type binder fuel on both map branches"

#eval show IO Unit from do
  let pair := TypeExpr.mk (.tuple [ty "Bool" 17034,ty "Bool" 17040]) ⟨17033,17045⟩
  checkTypeDomain "tuple" pair 988 (· == .tuple [.bool,.bool])
  let box := Item.struct ⟨ident "Box" 410, [],
    [⟨ident "x" 416,applied "Option" 420 (ty "Bool" 427),⟨416,432⟩⟩], [], ⟨402,434⟩⟩
  checkTypeDomain "record with option" (ty "Box" 17033) 986 (· == .def_ 0) [box]
  let tag := Item.type ⟨ident "Tag" 410, [], .variant [
    ⟨ident "A" 420,.none,⟨420,421⟩⟩,
    ⟨ident "B" 425,.named [⟨ident "v" 430,ty "Bool" 435,⟨430,439⟩⟩],⟨425,441⟩⟩],⟨405,442⟩⟩
  checkTypeDomain "variant" (ty "Tag" 17033) 987 (· == .def_ 0) [tag]
  IO.println "Checked type binder fuel through products and variant payloads"

#eval show IO Unit from do
  let lo := Expr.mk (.int 0) ⟨17037,17038⟩
  let hi := Expr.mk (.int 1) ⟨17041,17042⟩
  let dom := applied "Set" 17033 (.mk (.range lo hi true) ⟨17037,17042⟩)
  -- The checker records ordinary range bounds under the empty owner.
  checkTypeDomain "set of ranges" dom 985 (· matches .set (.range ..)) (failure := some ("",lo.sp))
  IO.println "Checked inherited range bound fuel in a type binder"

#eval show IO Unit from do
  let k := Binder.mk (.mk (.path (path "k" 17050)) ⟨17050,17051⟩)
    (.in_ (ref "xs" 17055)) ⟨17050,17057⟩
  let comp := ExprKind.setOf (.mk (.bool true) ⟨17021,17025⟩) (outerBinders ++ [k]) none
  let g := graph (ty "Int" 45) (some (.mk (.int 1) ⟨114,115⟩))
    (nextBody := some (outerBody 988 (nestedSets (.bool true)) comp))
  checkNextFuel "second outer binder" g (some ⟨17040,17047⟩) (outerTypes (.set (.set .bool)))
  IO.println "Located enumeration exhaustion at the second outer binder"

-- A tuple key also enters trUnion. Four set layers put the enumeration
-- boundary above the cost of translating the key. Keep the atom base empty.
#eval show IO Unit from do
  let decl := Item.type ⟨ident "Tag" 10, [], .atoms, ⟨5,14⟩⟩
  let tags := ModelEntry.atoms (ident "Tag" 403) [] ⟨398,410⟩
  let ann := [524,528,532,536,540].foldr (applied "Set") (ty "Tag" 544)
  let key := Expr.mk (.tuple [ref "i" 17022,ref "j" 17024]) ⟨17021,17026⟩
  let comp := ExprKind.mapOf key (.mk (.bool true) ⟨17060,17064⟩) outerBinders
  for count in [984,985] do
    let body := outerBody count (.mk (.set []) ⟨560,562⟩) comp (some ann)
    let g := graph (ty "Int" 45) (some (.mk (.int 1) ⟨114,115⟩)) [decl]
      (settings := [tags]) (nextBody := some body)
    let site := if count == 985 then some (⟨17030,17037⟩ : Span) else none
    checkNextFuel s!"tuple key after {count} guards" g site
      (outerTypes (.set (.set (.set (.set (.def_ 0))))))
  IO.println "Checked tuple key enumeration after 984 and 985 guards"

#eval show IO Unit from do
  let value := Expr.mk (.bool true) ⟨17021,17025⟩
  let run (count : Nat) (xs : Expr) (kind : ExprKind) :=
    graph (ty "Int" 45) (some (.mk (.int 1) ⟨114,115⟩)) (nextBody := some (outerBody count xs kind))
  checkNextFuel "symbolic union" (run 989 (nestedSets (.int 1)) (.setOf value outerBinders none))
    none (outerTypes (.set (.set .int)))
  let xs := nestedSets (.bool true)
  checkNextFuel "last binder" (run 989 xs (.setOf value outerBinders.tail none)) none
    fun st => st.patTy.get? (0,17040,17041) == some (.set (.set .bool))
  let deeper := Expr.mk (.set [xs]) ⟨526,538⟩
  checkNextFuel "universal quantifier"
    (run 987 deeper (.quant .all outerBinders (.mk [] value ⟨17020,17026⟩)))
    none (outerTypes (.set (.set (.set .bool))))
  let anyTail := Expr.mk (.any outerBinders (.arms [])) ⟨17020,17070⟩
  let body := Block.mk (bindSets xs :: guardStmts 991) anyTail ⟨500,17126⟩
  let g := graph (ty "Int" 45) (some (.mk (.int 1) ⟨114,115⟩)) (nextBody := some body)
  checkNextFuel "any" g none (outerTypes (.set (.set .bool)))
  IO.println "Skipped outer enumeration for symbolic, last, quantified and any binders"

#eval show IO Unit from do
  let ann := TypeExpr.mk (.path (path "Option" 520) [optionBool]) ⟨520,543⟩
  let aliasTy := TypeExpr.mk (.path (path "Option" 410) [ty "Bool" 417]) ⟨410,422⟩
  let aliasItem := Item.type ⟨ident "Maybe" 401, [], .alias aliasTy, ⟨396,423⟩⟩
  let qualified : Path := ⟨[ident "Maybe" 17024, ident "None" 17031], ⟨17024,17035⟩⟩
  let run (p : Path) (n : Nat) :=
    let pat := Pattern.mk (.positional (path "Some" 17019) [.mk (.path p) p.span]) ⟨17019,p.span.hi+1⟩
    let last := Stmt.requireLet pat (ref "x" 17050) ⟨17002,17052⟩
    guardedNext n ann [last] (decls := [aliasItem])
  checkPatternFuel "Some(y), five fuel" (run (path "y" 17024) 992) none
  for p in [path "None" 17024, qualified] do
    checkPatternFuel s!"Some({Check.pathText p}), six fuel" (run p 991) none
    checkPatternFuel s!"Some({Check.pathText p}), five fuel" (run p 992) (some p.span)
  IO.println "Checked bare and qualified constructor fuel in require let"

-- None leaves the nested alternative for the Some probe. A whole-value
-- binder here would now select ordered matching before the probe.
private def nestedOr (guards : Nat) (action : Bool) (p := path "None" 17061) : Graph :=
  let nonePat := Pattern.mk (.path (path "None" 17080)) ⟨17080,17084⟩
  let somePat := Pattern.mk (.positional (path "Some" 17090) [.mk .wild ⟨17095,17096⟩]) ⟨17090,17097⟩
  let inner := Pattern.mk (.or [nonePat,somePat]) ⟨17079,17098⟩
  let outer := Pattern.mk (.or [inner,.mk .wild ⟨17101,17102⟩]) ⟨17078,17103⟩
  let body (n : Nat) := Expr.mk (if action then .selfValue else .bool true) ⟨n,n+4⟩
  let first := Arm.mk (.mk (.path p) p.span) (body 17066) ⟨17061,17070⟩
  let last := Arm.mk outer (body 17107) ⟨17078,17111⟩
  let e := Expr.mk (.match_ (ref "x" 17050) [first,last]) ⟨17044,17113⟩
  if action then guardedNext guards optionBool [] e
  else guardedNext guards optionBool [.require e ⟨17036,17114⟩]

#eval show IO Unit from do
  let site := some (Span.mk 17080 17084)
  checkPatternFuel "value, three probe steps" (nestedOr 991 false) none
  checkPatternFuel "value, two probe steps" (nestedOr 992 false) site
  checkPatternFuel "action, three probe steps" (nestedOr 992 true) none
  checkPatternFuel "action, two probe steps" (nestedOr 993 true) site
  -- The ordered path needs three units for the first arm and its body.
  -- At two, exhaustion belongs to that body, never the later alternative.
  let body := some (Span.mk 17066 17070)
  for binder in [path "y" 17061, ⟨[],⟨17061,17062⟩⟩] do
    for action in [false,true] do
      checkPatternFuel "whole binder, three steps" (nestedOr 992 action binder) none
      checkPatternFuel "whole binder, two steps" (nestedOr 993 action binder) body
  IO.println "Checked nested or-pattern fuel for value and action matches"

-- Only the last pattern of (true, y) | (false, y) => y changes.
private def tupleAlternatives (both : Bool) : Graph :=
  let s := Expr.mk (.tuple [.mk (.bool false) ⟨121,126⟩, .mk (.int 7) ⟨128,129⟩]) ⟨120,130⟩
  let a := Pattern.mk (.tuple [.mk (.bool true) ⟨134,138⟩,
    .mk (.path (path "y" 140)) ⟨140,141⟩]) ⟨133,142⟩
  let last := if both then PatternKind.path (path "y" 153) else .wild
  let b := Pattern.mk (.tuple [.mk (.bool false) ⟨146,151⟩,
    .mk last ⟨153,154⟩]) ⟨145,155⟩
  let arm := Arm.mk (.mk (.or [a,b]) ⟨133,155⟩) (ref "y" 159) ⟨133,160⟩
  graph (ty "Int" 45) (some (.mk (.match_ s [arm]) ⟨114,162⟩))

#eval show IO Unit from do
  match Check.checkModel (tupleAlternatives false) "demo" true with
  | .error d =>
    unless d.msg == "every alternative must bind y, with one type" do
      throw <| IO.userError s!"unexpected or-pattern rejection {d.msg}"
  | .ok _ => throw <| IO.userError "checker accepted an alternative missing y"
  let st ← IO.ofExcept ((Check.checkModel (tupleAlternatives true) "demo" true).mapError (·.msg))
  let .ok rs := roots st | throw <| IO.userError "tuple alternatives failed selection"
  unless rs.initial.key == "State::init" && rs.next.key == "State::next" && rs.tests.isEmpty do
    throw <| IO.userError "unexpected tuple match roots"
  let some (.local_ "y") := st.resAt.get? (0,159,160)
    | throw <| IO.userError "missing match body resolution"
  let .ok () := scan st | throw <| IO.userError "tuple alternatives failed the limit scan"
  let (_, layout) ← IO.ofExcept (Pipeline.Surface.Tr.stateOf st)
  let init := (rs.initial.fn, rs.initial.unit, rs.initial.key)
  let _ ← IO.ofExcept (Pipeline.Surface.Tr.stepActOf st layout init (fun _ => none) false)
  IO.println "Rejected the missing or-pattern binding and translated the selected tuple initializer"

private def binder (seq : Bool) : Binder :=
  let xs : List Expr := [.mk (.int 1) ⟨132, 133⟩]
  let dom := Expr.mk (if seq then .seq xs else .set xs) ⟨130, 140⟩
  .mk (.mk (.path (path "i" 125)) ⟨125, 126⟩) (.in_ dom) ⟨125, 143⟩

private def sum (seq : Bool) : Expr :=
  .mk (.quant .sum [binder seq] (.mk [] (ref "i" 150) ⟨148, 153⟩)) ⟨115, 160⟩

private def setOf (bs : List Binder) : Expr :=
  .mk (.setOf (.mk (.int 1) ⟨117, 118⟩) bs none) ⟨115, 160⟩

private def typeAt (lo hi : Nat) (t : Check.Ty) (st : Check.St) : Bool :=
  st.tyAt.get? (0, lo, hi) == some t

private def constantAt (lo : Nat) (st : Check.St) : Bool :=
  match st.resAt.get? (0, lo, lo + 1) with
  | some (.const _) => true
  | _ => false

private def observe (label : String) (g : Graph) (recorded : Check.St → Bool)
    (expected : Option (Tag × String) := none) (owner := "State::init") : IO Unit := do
  match Check.checkModel g "demo" true with
  | .error d => throw <| IO.userError s!"{label} checker rejected {d.msg}"
  | .ok st =>
    unless recorded st do throw <| IO.userError s!"{label} missing checker evidence"
    match scan st, expected with
    | .ok (), none => pure ()
    | .error { kind := .limit tag, key, unit, .. }, some (want, _) =>
      unless tag == want && unit == 0 && key == owner do
        throw <| IO.userError s!"{label} wrong site or limit {repr (key, unit, tag)}"
    | .error issue, _ => throw <| IO.userError s!"{label} unexpected scan failure {repr issue}"
    | .ok (), some (tag, _) => throw <| IO.userError s!"{label} missed {repr tag}"
    match Pipeline.Surface.Tr.trModel st, expected.map Prod.snd with
    | .ok _, none => pure ()
    | .ok _, some wanted => throw <| IO.userError s!"{label} translated, expected {wanted}"
    | .error reason, wanted =>
      unless some reason == wanted do
        throw <| IO.userError s!"{label} got {reason}, expected {wanted}"

-- An ordinary getter has no explicit arguments. A method with the same
-- declaration can consume its extra parameter when supplied at the call.
private def getterGraph (extra method : Bool) : Graph :=
  let params : List Param :=
    if extra then [.mk (ident "p" 377) (ty "Bool" 380) ⟨377,384⟩] else []
  let body := Expr.mk (.field (.mk .selfValue ⟨395,399⟩) (ident "flag" 400)) ⟨395,404⟩
  let fn : FnItem := ⟨false,.fn,ident "extra" 366,some ⟨.move,372,376⟩,params,ty "Bool" 388,
    .mk [] body ⟨394,405⟩,⟨363,405⟩,[]⟩
  let decl := Item.struct ⟨ident "R" 340,[],[⟨ident "flag" 345,ty "Bool" 351,⟨345,355⟩⟩],
    [fn],⟨333,406⟩⟩
  let recv := Expr.mk (.struct (path "R" 114) []
    [(ident "flag" 118,some (.mk (.bool true) ⟨124,128⟩))] none) ⟨114,130⟩
  let access := if method then Expr.mk (.method recv (ident "extra" 131)
      [.mk none (.mk (.bool false) ⟨137,142⟩)]) ⟨114,143⟩
    else Expr.mk (.field recv (ident "extra" 131)) ⟨114,136⟩
  graph (ty "Bool" 44) (some access) [decl]

open Pipeline.Surface.Tr in
#eval show IO Unit from do
  let key := "R::extra"
  for (extra,method) in [(false,false),(true,true),(true,false)] do
    let st ← IO.ofExcept ((Check.checkModel (getterGraph extra method) "demo" true).mapError (·.msg))
    let .ok rs := roots st | throw <| IO.userError "derived getter failed selection"
    let some (.fn (.def_ owner :: ps) .bool) := st.callables.get? key
      | throw <| IO.userError "missing checked getter signature"
    unless ps == (if extra then [.bool] else []) do
      throw <| IO.userError "unexpected getter parameter list"
    let .ok (some (k,.bool),_) := (Check.derivedField owner "extra").run st
      | throw <| IO.userError "owner lost its getter"
    unless k == key && st.resAt.get? (0,131,136) == some (.fn key) do
      throw <| IO.userError "getter declaration and field resolution disagree"
    let (_,layout) ← IO.ofExcept (stateOf st)
    let root := rs.initial
    let init := stepActOf st layout (root.fn,root.unit,root.key) (fun _ => none) false
    if extra && !method then
      let .error "translator: wrong number of arguments" := init
        | throw <| IO.userError "initializer no longer witnesses the unmatched getter parameter"
      let .error "translator: wrong number of arguments" := trModel st
        | throw <| IO.userError "model no longer witnesses the unmatched getter parameter"
      let .error ⟨.limit .callArity,0,"State::init",⟨131,136⟩,"R::extra"⟩ := scan st
        | throw <| IO.userError s!"unmatched getter parameter escaped the field scan: {repr (scan st)}"
    else
      let .ok () := scan st | throw <| IO.userError "well-applied getter or method failed scanning"
      let _ ← IO.ofExcept init
      let _ ← IO.ofExcept (trModel st)
      if !method then
        let missing := { st with callables := st.callables.erase key }
        let .error ⟨.missingRecord,0,"State::init",⟨131,136⟩,_⟩ := scanRoot missing true rs.initial
          | throw <| IO.userError "missing getter signature did not fail at the field name"
  IO.println "Checked derived getter registration and missing signature at the field name"
  IO.println "Checked getter arity at the caller and explicit method arguments"

private def returnSet (n : Nat) (leaf : String) (i : Nat) : TypeExpr :=
  let base := TypeExpr.mk (.tuple [ty "Nat" (i+320),ty leaf (i+325)]) ⟨i+319,i+329⟩
  (List.range n).foldl (fun t j => .mk (.path (path "Set" (i+315-5*j)) [t])
    ⟨i+315-5*j,i+330+j⟩) base

private def returnGraph (n : Nat) (leaf : String) : Graph :=
  let tail := Expr.mk (.field (.mk .selfValue ⟨1462,1466⟩) (ident "data" 1467)) ⟨1462,1471⟩
  let fn : FnItem := ⟨false,.fn,ident "extra" 1005,some ⟨.move,1011,1015⟩,[],returnSet n leaf 1050,
    .mk [] tail ⟨1460,1473⟩,⟨1002,1473⟩,[]⟩
  let decl := Item.struct ⟨ident "R" 560,[],[⟨ident "data" 565,returnSet n "Nat" 580,⟨565,980⟩⟩],
    [fn],⟨553,1474⟩⟩
  let recv := Expr.mk (.struct (path "R" 386) []
    [(ident "data" 388,some (.mk (.set []) ⟨393,395⟩))] none) ⟨386,396⟩
  let access := Expr.mk (.field recv (ident "extra" 397)) ⟨386,402⟩
  let bind := Stmt.let_ (.mk (.path (path "y" 384)) ⟨384,385⟩) none access ⟨380,403⟩
  let pred := Expr.mk (.block (.mk [bind] (.mk (.bool true) ⟨403,407⟩) ⟨379,408⟩)) ⟨379,408⟩
  let test : FnItem := ⟨false,.fn,ident "test" 350,some ⟨.move,355,359⟩,[],ty "Bool" 373,
    .mk [] pred ⟨378,409⟩,⟨347,409⟩,[]⟩
  graph (ty "Int" 45) (some (.mk (.int 1) ⟨115,116⟩)) [decl] (predicate := some test)

open Pipeline.Surface.Tr in
#eval show IO Unit from do
  for (n,leaf) in [(2,"Int"),(62,"Int"),(63,"Nat"),(63,"Int")] do
    let st ← IO.ofExcept ((Check.checkModel (returnGraph n leaf) "demo" true).mapError (·.msg))
    let .ok rs := roots st | throw <| IO.userError "nested getter failed selection"
    let [⟨r,_⟩] := rs.tests | throw <| IO.userError "nested getter lost its invariant"
    let some (.fn _ dst) := st.callables.get? "R::extra" | throw <| IO.userError "getter missing"
    let a := Cx.forCall st 0 "R::extra" "extra"
    let pos : Span := ⟨1462,1471⟩
    let some src := a.tyAtRec 0 pos | throw <| IO.userError "missing getter tail type"
    unless r.key == "State::test" && st.resAt.get? (0,397,402) == some (.fn "R::extra") &&
        (a.wantAtRec 0 pos).isNone && natNested dst do
      throw <| IO.userError "expected an unmarked nested Nat getter return"
    let (_,layout) ← IO.ofExcept (stateOf st)
    let test := statePredFn st layout (fun _ => none) (r.fn,r.unit,r.key)
    if n == 63 && leaf == "Int" then
      let .error "translator: out of fuel" := test | throw <| IO.userError "predicate depth changed"
      let .error "translator: out of fuel" := trModel st | throw <| IO.userError "model depth changed"
      let .error ⟨.limit .natDepth,0,"R::extra",⟨1462,1471⟩,_⟩ := conversion a pos 64 src dst
        | throw <| IO.userError "explicit nested comparison did not exhaust"
      let .error ⟨.limit .natDepth,0,"R::extra",⟨1462,1471⟩,_⟩ := scan st
        | throw <| IO.userError s!"unmarked getter depth escaped the scan: {repr (scan st)}"
      -- Mutate only the tail recording. A caller marker cannot discharge
      -- the getter's conversion, and an existing getter marker owns it.
      let slot := ("R::extra",0,1462,1471)
      let caller := { st with monoWant := st.monoWant.insert (r.key,0,1462,1471) src }
      let .error ⟨.limit .natDepth,0,"R::extra",⟨1462,1471⟩,_⟩ := scanRoot caller false r
        | throw <| IO.userError "caller marker masked a callee conversion"
      let marked := { st with monoWant := st.monoWant.insert slot src }
      let .ok () := scanRoot marked false r
        | throw <| IO.userError "marked return repeated the unmarked conversion"
      let absent := { st with tyAt := st.tyAt.erase (0,1462,1471), monoTy := st.monoTy.erase slot }
      let .error ⟨.missingRecord,0,"R::extra",⟨1462,1471⟩,"return type"⟩ := scanRoot absent false r
        | throw <| IO.userError "missing tail type escaped or lost its location"
      let owned := { absent with monoTy := absent.monoTy.insert slot src }
      let .error ⟨.limit .natDepth,0,"R::extra",⟨1462,1471⟩,_⟩ := scanRoot owned false r
        | throw <| IO.userError "getter source did not follow the callee key"
    else
      let .ok () := conversion a pos 64 src dst | throw <| IO.userError "shallow or equal return rejected"
      let .ok () := scan st | throw <| IO.userError s!"getter scan failed at {n} sets with {leaf}"
      let _ ← IO.ofExcept test
      let _ ← IO.ofExcept (trModel st)
  IO.println "Checked unmarked getter return depth at 2, 62 and 63 sets with widening and equal types"

-- The graph can spell the empty name with zero segments or one empty
-- segment. The suffix always reads a singleton identifier.
private def pathGuard (p : Path) (name : String) : Graph :=
  let pat := Pattern.mk (.positional (path "Some" 17019) [.mk (.path p) p.span]) ⟨17019,p.span.hi+1⟩
  let read : Path := ⟨[⟨name,⟨17068,17069⟩⟩],⟨17068,17069⟩⟩
  guardedNext 0 optionBool [.requireLet pat (ref "x" 17050) ⟨17002,17052⟩,
    .require (.mk (.path read) read.span) ⟨17060,17070⟩]

#eval show IO Unit from do
  let sp := Span.mk 17024 17025
  for (p,name) in [(path "y" 17024, "y"), (Path.mk [⟨"",sp⟩] sp, ""), (Path.mk [] sp, "")] do
    observe s!"Some({repr (p.segments.map (·.text))})" (pathGuard p name) fun st =>
      typeAt 17050 17051 (.option .bool) st && typeAt 17068 17069 .bool st &&
      st.resAt.get? (0,17068,17069) == some (.local_ name)
  IO.println "Checked zero and one segment pattern bindings in guard suffixes"

-- A qualified path cannot introduce a binding, even when its last
-- segment alone would be a legal name.
private def unresolved : Path := ⟨[ident "Missing" 17024, ident "y" 17033], ⟨17024,17034⟩⟩

open Pipeline.Surface.Tr in
example (cx : Cx) (v : Open .empty .bool) :
    matchPat .testing 4 cx (.mk (.path unresolved) unresolved.span) .bool .bool v =
      .error "translator: pattern: unknown constructor" := by
  rw [matchPat.eq_def]
  rfl

#eval show IO Unit from do
  let .error d := Check.checkModel (pathGuard unresolved "y") "demo" true
    | throw <| IO.userError "unresolved qualified path introduced a binding"
  unless d.span == unresolved.span && d.msg.contains "isn't a constructor" do
    throw <| IO.userError s!"unexpected qualified path rejection {d.msg}"
  IO.println "Rejected an unresolved qualified pattern path"

-- A sequential match stops at the empty binder. Make the second arm
-- fail both the scan and translation when a literal leaves it reachable.
#eval show IO Unit from do
  let run (p : PatternKind) :=
    let first := Arm.mk (.mk p ⟨130,131⟩) (.mk (.int 1) ⟨135,136⟩) ⟨130,136⟩
    let last := Arm.mk (.mk .wild ⟨140,141⟩) (.mk (.set []) ⟨145,147⟩) ⟨140,147⟩
    let m := Expr.mk (.match_ (.mk (.int 7) ⟨122,123⟩) [first,last]) ⟨115,149⟩
    graph (ty "Int" 45) (some m)
  observe "refutable first arm" (run (.int 0)) (typeAt 145 147 .int)
    (some (.emptyLiteralType, "translator: a set literal not of a set type"))
  observe "empty path catch-all" (run (.path ⟨[],⟨130,131⟩⟩)) (typeAt 145 147 .int)
  IO.println "Checked sequential matching stops at a zero segment binder"

private def testPredicate (body : Block) : FnItem :=
  ⟨false, .fn, ident "test" 350, some ⟨.move,355,359⟩, [], ty "Bool" 373,
    body, ⟨347,425⟩, []⟩

-- Unlike a literal, the method probe writes its receiver's type.
-- Then check a pure call followed by a binding and a use of that name.
open Pipeline.Surface.Tr in
#eval show IO Unit from do
  let rhs := Expr.mk (.method (.mk (.int 7) ⟨608,609⟩) (ident "to_nat" 610) []) ⟨608,618⟩
  let head := Stmt.let_ (.mk .wild ⟨603,604⟩) none rhs ⟨599,619⟩
  let f : FnItem := ⟨false, .fn, ident "answer" 510, none, [], ty "Bool" 520,
    .mk [] (.mk (.bool true) ⟨531,535⟩) ⟨529,537⟩, ⟨505,537⟩, []⟩
  let call := Expr.mk (.call (ref "answer" 630) []) ⟨630,638⟩
  let second := Stmt.let_ (.mk (.path (path "ok" 625)) ⟨625,627⟩) none call ⟨621,639⟩
  let guard := Stmt.require (ref "ok" 650) ⟨642,653⟩
  let next := Block.mk [head,second,guard] (.mk .selfValue ⟨656,660⟩) ⟨598,661⟩
  let lit := Expr.mk (.int 7) ⟨395,396⟩
  let ann := ty "Nat" 389
  let pat := Pattern.mk .wild ⟨386,387⟩
  let bind := Stmt.let_ pat (some ann) lit ⟨382,397⟩
  let tail := Expr.mk (.bool true) ⟨399,403⟩
  let test := testPredicate (.mk [bind] tail ⟨380,404⟩)
  let g := graph (ty "Int" 45) (some (.mk (.int 1) ⟨114,115⟩)) [.fn f]
    (nextBody := some next) (predicate := some test)
  let st ← IO.ofExcept ((Check.checkModel g "demo" true).mapError (·.msg))
  let .ok rs := roots st | throw <| IO.userError "ordinary slots failed selection"
  let [pred] := rs.tests | throw <| IO.userError "lost the predicate"
  let r := rs.next
  let entry ← IO.ofExcept ((entryAt st r.key).mapError (·.msg))
  let (_,b) ← IO.ofExcept ((Check.enter.run entry).mapError (·.msg))
  let (none,z) ← IO.ofExcept (((Check.actionCallAt (checkDepth-2) rhs).run b).mapError (·.msg))
    | throw <| IO.userError "conversion probed as an action"
  let (v,u) ← IO.ofExcept (((Check.exprAt (checkDepth-2) rhs none).run z).mapError (·.msg))
  let read := (Cx.forCall st r.unit r.key r.fn.name.text).tyAtRec r.unit
  unless (scan st).isOk && !b.tyAt.contains (0,608,609) && z.tyAt.get? (0,608,609) == some .int &&
      !z.tyAt.contains (0,608,618) && v.ty == .nat && u.tyAt.get? (0,608,618) == some v.ty &&
      read ⟨608,609⟩ == some .int && read rhs.sp == some v.ty && read ⟨650,652⟩ == some .bool do
    throw <| IO.userError "receiver, method or guard lost its recording"
  let (_,m) ← IO.ofExcept (((Check.stepStmtAt (checkDepth-1) head).run b).mapError (·.msg))
  let (none,y) ← IO.ofExcept (((Check.actionCallAt (checkDepth-2) call).run m).mapError (·.msg))
    | throw <| IO.userError "function probed as an action"
  let (_,postCall) ← IO.ofExcept (((Check.exprAt (checkDepth-2) call none).run y).mapError (·.msg))
  let some (.fn k) := st.resAt.get? (0,630,636) | throw <| IO.userError "lost function resolution"
  unless k == "answer" && postCall.resAt.get? (0,630,636) == some (.fn k) do
    throw <| IO.userError "function reference resolved to a different key"
  for state in [postCall,st] do
    let some (.fn [] .bool) := state.callables.get? k
      | throw <| IO.userError "pure call lost its signature after a negative probe"
  let start ← IO.ofExcept ((entryAt st pred.val.key).mapError (·.msg))
  let (_,a) ← IO.ofExcept ((Check.enter.run start).mapError (·.msg))
  let (t,before) ← IO.ofExcept (((Check.tyAt (checkDepth-1) ann).run a).mapError (·.msg))
  let (value,post) ← IO.ofExcept
    (((Check.exprAt (checkDepth-1) lit (some t)).run before).mapError (·.msg))
  let (_,after) ← IO.ofExcept
    (((Check.letPatternAt (checkDepth-1) pat value.ty value.plain).run post).mapError (·.msg))
  let (result,last) ← IO.ofExcept
    (((Check.exprAt (checkDepth-1) tail (some .bool)).run after).mapError (·.msg))
  unless value.ty == .nat && post.tyAt.get? (0,395,396) == some value.ty &&
      st.tyAt.get? (0,395,396) == some value.ty && result.ty == .bool &&
      last.tyAt.get? (0,399,403) == some result.ty && st.tyAt.get? (0,399,403) == some result.ty do
    throw <| IO.userError "predicate lost its narrowed RHS or tail"
  IO.println "Checked receiver probe, function signature after binding, predicate RHS and tail"

-- The new and old locals have identical types and opposite tags. Reading
-- the stale local or binding the arm name both change the observed result.
private def checkWrap (action : Bool) : IO Unit := do
  let variant := Item.type ⟨ident "V" 5, [], .variant [
    ⟨ident "Wrap" 9,.none,⟨9,13⟩⟩,⟨ident "Empty" 16,.none,⟨16,21⟩⟩],⟨0,22⟩⟩
  let name (x : String) (i : Nat) := Pattern.mk (.path (path x i)) (ident x i).span
  let pat := Pattern.mk (.tuple [.mk (.tuple [name "Wrap" 522,.mk .wild ⟨528,529⟩]) ⟨521,530⟩,
    .mk .wild ⟨532,533⟩]) ⟨520,534⟩
  let rhs := Expr.mk (.tuple [.mk (.tuple [ref "actual" 539,.mk (.bool false) ⟨547,552⟩])
    ⟨538,553⟩,.mk (.bool true) ⟨555,559⟩]) ⟨537,560⟩
  let result (i : Nat) (value : Bool) :=
    let x := Expr.mk (.bool value) ⟨i+10,i+15⟩
    if action then Expr.mk (.struct (path "State" i) [] [(ident "x" (i+7),some x)] none)
      ⟨i,i+17⟩ else x
  let tail := Expr.mk (.match_ (ref "Wrap" 568)
    [.mk (name "Wrap" 575) (result 583 true) ⟨575,600⟩,
     .mk (.mk .wild ⟨602,603⟩) (result 607 false) ⟨602,624⟩]) ⟨562,626⟩
  for (actual,previous) in [("Wrap","Empty"),("Empty","Wrap")] do
    let body := Block.mk [
      .let_ (name "actual" 481) none (ref actual 490) ⟨477,496⟩,
      .let_ (name "Wrap" 501) none (ref previous 508) ⟨497,514⟩,
      .let_ pat none rhs ⟨516,561⟩] tail ⟨475,628⟩
    let g := graph (ty "Bool" 45) (some (.mk (.bool false) ⟨115,120⟩)) [variant]
      (predicate := if action then none else some (testPredicate body))
      (nextBody := if action then some body else none)
    let st ← IO.ofExcept ((Check.checkModel g "demo" true).mapError (·.msg))
    let .ok _ := roots st | throw <| IO.userError "Wrap failed selection"
    if let .error issue := scan st then throw <| IO.userError s!"Wrap scan {repr issue}"
    let model ← IO.ofExcept (Pipeline.Surface.Tr.trModel st)
    let env := TypedTLA.ValEnv.extend (fun _ => none) "self" (.bool false)
    let yes := actual == "Wrap"
    if action then
      unless model.M.evA env model.M.next == ([.bool yes],false) do
        throw <| IO.userError s!"wrong action arm after binding {actual} over {previous}"
    else
      let [inv] := model.M.invs | throw <| IO.userError "missing Wrap predicate"
      unless TypedTLA.evalM model.M.cfg .empty env inv == .ok (.bool yes) do
        throw <| IO.userError s!"wrong predicate arm after binding {actual} over {previous}"

#eval show IO Unit from do
  checkWrap false
  checkWrap true
  IO.println "Checked constructor shadowing and arm tests in predicates and actions"

private def resultType (lo : Nat) (failure := "Int") : TypeExpr :=
  .mk (.path (path "Result" lo) [ty "Bool" (lo+7),ty failure (lo+12)]) ⟨lo,lo+17⟩

-- Only the operand receives an expression write. The success binding
-- flows through a destructuring let before the tail reads its wildcard.
private def tryGraph (failure := "Int") (ok := true) : Graph :=
  let propagate := Stmt.let_ (.mk (.path (path "x" 560)) ⟨560,561⟩) none
    (.mk (.try_ (ref "r" 564)) ⟨564,566⟩) ⟨556,567⟩
  let pair := Stmt.let_ (.mk (.tuple [.mk .wild ⟨573,574⟩,
    .mk (.path (path "y" 576)) ⟨576,577⟩]) ⟨572,578⟩) none
    (.mk (.tuple [ref "x" 582,.mk (.bool false) ⟨585,590⟩]) ⟨581,591⟩) ⟨568,592⟩
  let pass : FnItem := ⟨false,.fn,ident "pass" 500,none,
    [.mk (ident "r" 506) (resultType 510 failure) ⟨506,527⟩],resultType 535,
    .mk [propagate,pair] (.mk (.call (ref "Ok" 593) [.mk none (ref "_" 596)]) ⟨593,598⟩)
      ⟨554,600⟩,⟨497,600⟩,[]⟩
  let arg := if ok then Expr.mk (.call (ref "Ok" 387) [.mk none (.mk (.bool true) ⟨390,394⟩)]) ⟨387,395⟩
    else Expr.mk (.call (ref "Err" 387) [.mk none (.mk (.int 1) ⟨391,392⟩)]) ⟨387,393⟩
  let call := Expr.mk (.call (ref "pass" 382) [.mk none arg]) ⟨382,396⟩
  let first := Arm.mk (.mk (.positional (path "Ok" 398)
    [.mk (.path (path "q" 401)) ⟨401,402⟩]) ⟨398,403⟩) (ref "q" 407) ⟨398,408⟩
  let last := Arm.mk (.mk .wild ⟨410,411⟩) (.mk (.bool false) ⟨415,420⟩) ⟨410,420⟩
  let pred := testPredicate (.mk [] (.mk (.match_ call [first,last]) ⟨380,422⟩) ⟨378,424⟩)
  graph (ty "Int" 45) (some (.mk (.int 1) ⟨115,116⟩)) [.fn pass] (predicate := some pred)

private def structMatchGraph (wildFirst := false) (explicit := false) : Graph :=
  let sub := if explicit then some (Pattern.mk (.path (path "y" 401)) ⟨401,402⟩) else none
  let pat := Pattern.mk (.named (path "State" 390) [(ident "x" 398,sub)] false)
    ⟨390,if explicit then 404 else 401⟩
  let arm := Arm.mk pat (ref (if explicit then "y" else "x") 406) ⟨390,407⟩
  let wild := Arm.mk (.mk .wild ⟨387,388⟩) (.mk (.bool true) ⟨388,389⟩) ⟨387,389⟩
  let e := Expr.mk (.match_ (.mk .selfValue ⟨383,387⟩)
    (if wildFirst then [wild,arm] else [arm])) ⟨380,409⟩
  graph (ty "Bool" 45) (some (.mk (.bool true) ⟨115,119⟩))
    (predicate := some (testPredicate (.mk [] e ⟨378,424⟩)))

-- A wildcard ends sequential dispatch, but replay still checks the later arm.
private def checkStructReplay (wildFirst : Bool) : IO Unit := do
  for explicit in [false,true] do
    let g := structMatchGraph wildFirst explicit
    let st ← IO.ofExcept ((Check.checkModel g "demo" true).mapError (·.msg))
    let .ok _ := roots st | throw <| IO.userError "struct replay failed selection"
    let child := (ident (if explicit then "y" else "x") (if explicit then 401 else 398)).span
    let slot := (none,0,child.lo,child.hi)
    let some (.bool,.binding) := st.patternRoles.get? slot
      | throw <| IO.userError "missing checked struct child binding"
    match wildFirst, scan st with
    | true, .ok () => pure ()
    | false, .error ⟨.limit .structPattern,0,"State::test",⟨390,hi⟩,_⟩ =>
      unless hi == (if explicit then 404 else 401) do
        throw <| IO.userError "wrong struct pattern end"
    | _, _ => throw <| IO.userError "intact struct replay changed dispatch"
    match scan {st with patternRoles := st.patternRoles.erase slot} with
    | .error ⟨.limit .patternReplay,0,"State::test",sp,_⟩ =>
      unless sp == child do throw <| IO.userError "replay blamed the wrong struct child"
    | .error issue => throw <| IO.userError s!"missing struct role reported {repr issue}"
    | .ok () => throw <| IO.userError "wildcard hid a missing struct role"

#eval show IO Unit from do
  checkStructReplay false
  checkStructReplay true
  IO.println "Checked explicit and shorthand struct replay with and without a leading wildcard"

private def guardedGraph : Graph :=
  let pat := Pattern.mk (.path (path "p" 390)) ⟨390,391⟩
  let first := Arm.mk pat (ref "p" 400) ⟨390,401⟩
  let last := Arm.mk (.mk .wild ⟨403,404⟩) (.mk (.bool false) ⟨408,413⟩) ⟨403,413⟩
  let e := Expr.mk (.guardedMatch (.mk (.bool true) ⟨383,387⟩)
    [(first,some (ref "p" 395)),(last,none)]) ⟨380,415⟩
  graph (ty "Int" 45) (some (.mk (.int 1) ⟨115,116⟩))
    (predicate := some (testPredicate (.mk [] e ⟨378,424⟩)))

#eval show IO Unit from do
  let .error diag := Check.checkModel (tryGraph "Bool") "demo" true
    | throw <| IO.userError "accepted an incompatible error type"
  unless diag.msg == "`?` cannot convert error type `Bool` to `Int`" do
    throw <| IO.userError diag.msg
  for (g,owner,loc,tag,yes) in [(guardedGraph,"State::test",(⟨380,415⟩ : Span),Tag.guardedMatch,true),
      (structMatchGraph,"State::test",⟨390,401⟩,.structPattern,true),
      (tryGraph,"pass",⟨564,566⟩,.resultTry,true),
      (tryGraph "Int" false,"pass",⟨564,566⟩,.resultTry,false)] do
    let st ← IO.ofExcept ((Check.checkModel g "demo" true).mapError (·.msg))
    let .ok _ := roots st | throw <| IO.userError s!"{owner} failed selection"
    let .error ⟨.limit reason,0,key,s,_⟩ := scan st
      | throw <| IO.userError s!"{owner} did not stop at a named limit"
    unless key == owner && s == loc && reason == tag do
      throw <| IO.userError s!"{owner} wrong limit {repr (key,s,reason)}"
    if tag == .resultTry then
      unless st.resAt.get? (0,564,565) == some (.local_ "r") &&
          st.tyAt.get? (0,564,566) == none && typeAt 582 583 .bool st &&
          st.resAt.get? (0,582,583) == some (.local_ "x") && typeAt 596 597 .bool st &&
          st.resAt.get? (0,596,597) == some (.local_ "_") do
        throw <| IO.userError "lost the propagated Bool or recorded the wrapper"
    else if tag == .structPattern then
      unless st.resAt.get? (0,406,407) == some (.local_ "x") do
        throw <| IO.userError "struct shorthand lost the arm binder"
    else
      unless st.resAt.get? (0,395,396) == some (.local_ "p") &&
          st.resAt.get? (0,400,401) == some (.local_ "p") do
        throw <| IO.userError "guard and arm did not share the checked binder"
    let model ← IO.ofExcept (Pipeline.Surface.Tr.trModel st)
    let [inv] := model.M.invs | throw <| IO.userError "missing test predicate"
    let state := if tag == .structPattern then TypedTLA.Val.bool true else .int 1
    let env := TypedTLA.ValEnv.extend (fun _ => none) "self" state
    unless TypedTLA.evalM model.M.cfg .empty env inv == .ok (.bool yes) do
      throw <| IO.userError s!"wrong predicate result at {owner} for {repr tag}"
  IO.println "Checked struct and guarded matches, Result continuation and incompatible error type"

private def wrapperDecl (field : String) : Item :=
  .struct ⟨ident "Wrapper" 1, [], [⟨ident "self" 10, ty field 16, ⟨10,21⟩⟩], [], ⟨0,24⟩⟩

private def wrapperLet (value : Option Expr) : Stmt :=
  let rhs := Expr.mk (.struct (path "Wrapper" 395) [] [(ident "self" 403, value)] none) ⟨395,414⟩
  .let_ (.mk (.path (path "y" 393)) ⟨393,394⟩) none rhs ⟨392,415⟩

-- In graph syntax the field can be named self. A Bool local of that
-- name has a different layout from the receiver (a one-Int record).
private def receiverWrapper (field : String) (value : Option Expr) (heads : List Stmt := []) : Graph :=
  let pred := testPredicate (.mk (heads ++ [wrapperLet value]) (.mk (.bool true) ⟨418,422⟩) ⟨378,424⟩)
  graph (ty "Int" 45) (some (.mk (.int 1) ⟨115,116⟩)) [wrapperDecl field] (predicate := some pred)

#eval show IO Unit from do
  let recorded (st : Check.St) := st.resAt.get? (0,403,407) == some (.local_ "self")
  observe "explicit receiver field" (receiverWrapper "State" (some (.mk .selfValue ⟨409,413⟩))) fun st =>
    st.stateTy.isSome && st.tyAt.get? (0,409,413) == st.stateTy
  let shadow := Stmt.let_ (.mk (.path (path "self" 380)) ⟨380,384⟩) none
    (.mk (.bool false) ⟨385,390⟩) ⟨379,391⟩
  observe "local self shadows receiver" (receiverWrapper "Bool" none [shadow]) fun st =>
    recorded st && typeAt 385 390 .bool st
  observe "receiver shorthand" (receiverWrapper "State" none) recorded
  IO.println "Checked explicit, shadowed and shorthand receiver fields"

-- Only the fairness action uses the shorthand. A successful trModel
-- alone would miss the loss of the entire fairness list.
#eval show IO Unit from do
  let keep : FnItem := ⟨false, .action, ident "keep" 350, some ⟨.move,355,359⟩, [], ty "State" 370,
    .mk [wrapperLet none] (.mk .selfValue ⟨418,422⟩) ⟨378,424⟩, ⟨340,425⟩, []⟩
  let target : Path := ⟨[ident "State" 310, ident "keep" 317], ⟨310,321⟩⟩
  let weak := Expr.mk (.call (ref "weakly_fair" 298) [.mk none (.mk (.path target) target.span)])
    ⟨298,322⟩
  let fair := ModelEntry.set (ident "fairness" 285) (.mk (.seq [weak]) ⟨297,323⟩) ⟨285,324⟩
  let g := graph (ty "Int" 45) (some (.mk (.int 1) ⟨115,116⟩)) [wrapperDecl "State"]
    (extra := [keep]) (settings := [fair])
  let st ← IO.ofExcept ((Check.checkModel g "demo" true).mapError (·.msg))
  unless st.resAt.get? (0,310,321) == some (.fn "State::keep") &&
      st.resAt.get? (0,403,407) == some (.local_ "self") do
    throw <| IO.userError "missing fairness action or receiver resolution"
  let model ← IO.ofExcept (Pipeline.Surface.Tr.trModel st)
  let [action] := model.M.fairness
    | throw <| IO.userError s!"expected one fairness action, got {model.M.fairness.length}"
  if action.strong then throw <| IO.userError "expected weak fairness for State::keep"
  let env := TypedTLA.ValEnv.extend (fun _ => none) "self" (.int 7)
  let ([.int 7], false) := model.M.evA env action.act
    | throw <| IO.userError "fair State::keep failed to return its receiver"
  IO.println "Checked weak fairness with receiver shorthand"

private def fieldX : Expr :=
  .mk (.field (.mk .selfValue ⟨390,394⟩) (ident "x" 395)) ⟨390,396⟩

private def fieldRead (b : Check.St) : Except Check.Diag Check.Ty := do
  let (v,_) ← (Check.exprAt (checkDepth-1) fieldX none).run b
  return v.ty

private def firstField (start : Check.St) : Except Check.Diag Check.Ty :=
  Check.enter.run start >>= fun p => fieldRead p.2

-- A Bool replay cannot supply the Int recording's first let, even if
-- both receivers have the same nominal ID.
example {st other : Check.St} {rs : RequestRoots st} {r : Root} {c : Pipeline.Surface.Tr.Cx}
    (retained : (entryAt st r.key >>= firstField) = .ok .int)
    (crossed : fieldRead other = .ok .bool) :
    ¬ Entry rs false r other c := by
  intro h
  obtain ⟨start,_,committed,_,_,_,_,entered,_⟩ := h.block
  rw [committed.atEntry] at retained
  change firstField start = .ok .int at retained
  unfold firstField at retained
  rw [entered] at retained
  change fieldRead other = .ok .int at retained
  rw [crossed] at retained
  cases retained

private def fieldOwner (name : String) (initial : Expr) (expected : Check.Ty) : IO Check.Ty := do
  let y := Pattern.mk (.path (path "y" 384)) ⟨384,385⟩
  let pred := testPredicate (.mk [.let_ y none fieldX ⟨380,397⟩]
    (.mk (.bool true) ⟨400,404⟩) ⟨378,406⟩)
  let g := graph (ty name 45) (some initial) (predicate := some pred)
  observe name g (typeAt 390 396 expected)
  let .ok st := Check.checkModel g "demo" true | throw <| IO.userError "missing field recording"
  let .ok start := entryAt st "State::test" | throw <| IO.userError "missing test entry"
  let .ok found := firstField start | throw <| IO.userError "failed to check self.x"
  unless start.body.hasSelf && found == expected do
    throw <| IO.userError s!"wrong receiver or field type for {name}"
  return start.body.selfTy

#eval show IO Unit from do
  let intOwner ← fieldOwner "Int" (.mk (.int 1) ⟨115,116⟩) .int
  let boolOwner ← fieldOwner "Bool" (.mk (.bool true) ⟨115,119⟩) .bool
  unless intOwner == boolOwner do throw <| IO.userError "receiver IDs must coincide"
  let pat (x : String) (i : Nat) : Pattern := .mk (.path (path x i)) (ident x i).span
  let pair := Pattern.mk (.tuple [pat "a" 387, pat "b" 390]) ⟨386,392⟩
  let rhs := Expr.mk (.tuple [.mk (.bool true) ⟨396,400⟩, .mk (.bool false) ⟨402,407⟩]) ⟨395,408⟩
  let tail := Expr.mk (.component (ref "(tuple)" 412) 0 ⟨420,421⟩) ⟨412,421⟩
  let nested := Expr.mk (.block (.mk [.let_ pair none rhs ⟨382,409⟩] tail ⟨381,423⟩)) ⟨381,423⟩
  let pred := testPredicate (.mk [] nested ⟨378,425⟩)
  let g := graph (ty "Int" 45) (some (.mk (.int 1) ⟨115,116⟩)) (predicate := some pred)
  observe "nested tuple slot" g fun st =>
    st.resAt.get? (0,412,419) == some (.local_ "(tuple)") && typeAt 412 421 .bool st
  IO.println "Checked crossed field recordings and the nested tuple slot"

#eval show IO Unit from do
  let int := ty "Int" 45
  let seq := TypeExpr.mk (.path (path "Seq" 45) [ty "Int" 49]) ⟨45, 53⟩
  let set := TypeExpr.mk (.path (path "Set" 45) [ty "Int" 49]) ⟨45, 53⟩
  let map := TypeExpr.mk (.path (path "Map" 45) [ty "Int" 49, ty "Int" 54]) ⟨45, 58⟩
  observe "set sum" (graph int (some (sum false))) (typeAt 130 140 (.set .int))
  observe "sequence sum" (graph int (some (sum true))) (typeAt 130 140 (.seq .int))
    (some (.sequenceSum, "translator: a sum's domain is not a set"))
  let decls := [Item.const ⟨ident "x" 6, ty "Int" 9, some (.mk (.int 7) ⟨15, 16⟩), ⟨0, 17⟩⟩]
  observe "explicit constant" (graph int (some (ref "x" 115)) decls) (constantAt 115)
  observe "implicit constant" (graph int none decls) (constantAt 110)
    (some (.constantShorthand, "translator: no local x for the field"))
  let emptySeq := Expr.mk (.seq []) ⟨115, 117⟩
  let emptySet := Expr.mk (.set []) ⟨115, 117⟩
  observe "empty sequence" (graph seq (some emptySeq)) (typeAt 115 117 (.seq .int))
  observe "empty sequence at Int" (graph int (some emptySeq)) (typeAt 115 117 .int)
    (some (.emptyLiteralType, "translator: a sequence literal not of a sequence type"))
  observe "empty set" (graph set (some emptySet)) (typeAt 115 117 (.set .int))
  observe "empty map" (graph map (some emptySet)) (typeAt 115 117 (.map .int .int))
  observe "empty set at Int" (graph int (some emptySet)) (typeAt 115 117 .int)
    (some (.emptyLiteralType, "translator: a set literal not of a set type"))
  observe "one binder" (graph set (some (setOf [binder false]))) (typeAt 115 160 (.set .int))
  observe "zero binders" (graph set (some (setOf []))) (typeAt 115 160 (.set .int))
    (some (.emptySetOf, "translator: a set comprehension without a binder"))
  IO.println "Checked four whole-body translation limits"

-- G::<Int>::make() is an action, including when the caller is not generic.
private def specialized (value : Expr) (extra : List Item := []) (late := false)
    (heads : List Stmt := []) (more : List FnItem := [])
    (nextBody : Option Block := none) (pred : Option FnItem := none) : Graph :=
  let make : FnItem := ⟨false, .action, ident "make" 420, none, [], ty "State" 430,
    .mk heads (.mk (.struct (path "State" 440) [] [(ident "x" 449, some value)]
      none) ⟨440, 455⟩) ⟨438, 457⟩, ⟨413, 457⟩, []⟩
  let call := Expr.mk (.genericPath (path "G" 113) [ty "Int" 117] (some (ident "make" 123))) ⟨113, 127⟩
  let setting := ModelEntry.set (ident "init" 232)
    (.mk (.genericPath (path "G" 240) [ty "Int" 244] (some (ident "make" 250))) ⟨240,254⟩) ⟨232,255⟩
  graph (ty "Int" 45) (if late then some (.mk (.int 1) ⟨115,116⟩) else none) (extra ++ [
    .struct ⟨ident "G" 350, [ident "T" 352], [⟨ident "a" 357, ty "T" 360, ⟨357, 361⟩⟩], [], ⟨343, 363⟩⟩,
    .impl { ty := ident "G" 400, typeParams := [ident "T" 397], traitPath := none, traitArgs := [],
            tyArgs := [ty "T" 402], span := ⟨392, 460⟩, items := make :: more }])
    (if late then none else some (.mk [] (.mk (.call call []) ⟨113, 129⟩) ⟨99, 174⟩))
    (initial := if late then setting else entry "init" 232)
    (nextBody := nextBody) (predicate := pred)

-- Distinguish the write after literal narrowing from the intrinsic Int.
-- Lowering schedules make and later after next and the imported helpers.
open Pipeline.Surface.Tr in
open Pipeline.Surface.Tr.Fragment.Whole.Records in
#eval show IO Unit from do
  let bind (lo hi : Nat) (name : String) (ann : Option TypeExpr) :=
    Stmt.let_ (.mk (.path (path name (hi-13))) (ident name (hi-13)).span)
      ann (.mk (.int 7) ⟨lo,hi⟩) ⟨lo-15,hi+1⟩
  let narrow (lo : Nat) := bind lo (lo+1) "n" (some (ty "Nat" (lo-7)))
  let next := Block.mk [narrow 608,bind 608 610 "i" none] (.mk .selfValue ⟨650,654⟩) ⟨589,655⟩
  let test := testPredicate (.mk [narrow 390] (.mk (.bool true) ⟨400,404⟩) ⟨380,405⟩)
  let helper (name : String) (lo : Nat) : FnItem :=
    ⟨false,.fn,ident name (lo-30),none,[],ty "Bool" (lo-8),
      .mk [] (.mk (.bool true) ⟨lo,lo+1⟩) ⟨lo-2,lo+3⟩,⟨lo-35,lo+3⟩,[]⟩
  let leaf := ident "leaf" 481
  let useLeaf := Item.use ⟨⟨[],leaf,leaf.span⟩,none,.path,[],⟨477,486⟩⟩
  let g := specialized (.mk (.int 1) ⟨452,453⟩) [useLeaf] true [narrow 700]
    [helper "later" 800] next test
  let g := { g with files := g.files ++ [⟨"leaf.spock",some "leaf",
    ⟨[.fn (helper "sameStart" 608),.fn (helper "__law_held" 710)]⟩⟩] }
  let st ← IO.ofExcept ((Check.checkModel g "demo" true).mapError (·.msg))
  let .ok rs := roots st | throw <| IO.userError "committed slots failed selection"
  if let .error p := scan st then throw <| IO.userError s!"committed slots failed scan {repr p}"
  let input ← IO.ofExcept ((BodyHistory.resolve g "demo").mapError (·.msg))
  for (key,lo,instanceWrite) in [(rs.next.key,608,false),(rs.initial.key,700,true)] do
    let q ← IO.ofExcept ((BodyHistory.pick input key).mapError (·.msg))
    let .mk (.let_ _ ann e _ :: _) _ _ := q.item.body
      | throw <| IO.userError "missing first action let"
    let (_,b) ← IO.ofExcept ((Check.enter.run q.start).mapError (·.msg))
    let (w,a) ← IO.ofExcept (((ann.mapM (Check.tyAt (checkDepth-2))).run b).mapError (·.msg))
    let (none,z) ← IO.ofExcept (((Check.actionCallAt (checkDepth-2) e).run a).mapError (·.msg))
      | throw <| IO.userError "expected a negative action probe"
    let (raw,mid) ← IO.ofExcept (((Check.exprInnerAt (checkDepth-3) e w).run z).mapError (·.msg))
    let (v,post) ← IO.ofExcept (((Check.exprAt (checkDepth-2) e w).run z).mapError (·.msg))
    let slot (s : Check.St) := if instanceWrite then s.monoTy.get? (key,0,lo,lo+1)
                              else s.tyAt.get? (0,lo,lo+1)
    let c := Cx.forCall st q.start.cur key q.item.name.text
    unless q.sig.action && post.cur == 0 && post.inMono == instanceWrite &&
        post.within == some key && e.sp == ⟨lo,lo+1⟩ && w == some .nat &&
        raw.ty == .int && slot mid == some .int && v.ty == .nat && slot post == some .nat &&
        !post.monoClash.contains (key,0,lo,lo+1) && c.tyAtRec 0 e.sp == slot post &&
        !post.monoTy.contains ("G<Int>::later",0,800,801) do
      throw <| IO.userError s!"{key} lost its post-expectedV slot"
  unless st.tyAt.get? (0,608,610) == some .int && st.tyAt.get? (1,608,609) == some .bool &&
      st.tyAt.get? (0,390,391) == some .nat && st.tyAt.get? (0,400,404) == some .bool &&
      st.monoTy.get? ("leaf::__law_held",1,710,711) == some .bool &&
      st.monoTy.get? ("G<Int>::later",0,800,801) == some .bool && st.pending.isEmpty do
    throw <| IO.userError "end offset, unit, predicate, synthetic copy or later visit disagrees"
  IO.println "Checked ordinary and instance narrowing across units, end offsets and late visits"

-- Selecting a generic initializer can create the first job of the second drain.
open Pipeline.Surface.Tr.Fragment.Whole.Records in
open Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory in
#eval show IO Unit from do
  let g := specialized (.mk (.int 1) ⟨452,453⟩) (late := true)
  let final ← IO.ofExcept ((Check.checkModel g "demo" true).mapError (·.msg))
  let .ok rs := roots final | throw <| IO.userError "generic initializer refused"
  let k := rs.initial.key
  let src ← IO.ofExcept ((resolve g "demo").mapError (·.msg))
  let ([],a) ← IO.ofExcept ((declarations.run src).mapError (·.msg))
    | throw <| IO.userError "unexpected declaration error"
  let (direct,b) ← IO.ofExcept (((ordinary (List.range a.units.size)).run a).mapError (·.msg))
  let (early,c) ← IO.ofExcept (((queue checkDepth).run b).mapError (·.msg))
  let (_,d) ← IO.ofExcept (((Check.inUnit 0 (Check.lowerModel false)).run c).mapError (·.msg))
  let (late,e) ← IO.ofExcept (((queue checkDepth).run d).mapError (·.msg))
  let .ok mid := roots d | throw <| IO.userError "expected selection before the second drain"
  unless k == "G<Int>::make" && !c.callables.contains k && !c.fnDefs.contains k &&
      !(direct ++ early).any (dispatched k) && d.pending.map (·.key) == [k] &&
      !d.monoTy.contains (k,0,452,453) && mid.initial.key == k &&
      (Cache.Same.eq (d.fnDefs.get? k) (final.fnDefs.get? k)).isSome &&
      (Cache.Same.eq (d.callables.get? k) (final.callables.get? k)).isSome do
    throw <| IO.userError "expected a selected but pending initializer"
  let [v] := late | throw <| IO.userError "expected one late visit"
  let some p := blockAt v | throw <| IO.userError "missing late block"
  unless e.pending.isEmpty && dispatched k v && p.key == k && p.start.cur == rs.initial.unit &&
      (Cache.Same.eq p.item rs.initial.fn).isSome && p.sig.action && p.sig.params.isEmpty &&
      p.sig.result == rs.state && p.start.tySubst.lookup "T" == some .int &&
      final.monoTy.get? (k,0,452,453) == some .int do
    throw <| IO.userError "late dispatch disagrees with the selected declaration"
  for input in [BodyEntry.Recording.graph g "demo", .fromState] do
    let start ← IO.ofExcept ((BodyEntry.entryAt final k input).mapError (·.msg))
    unless start.within == some k && start.cur == p.start.cur && start.record &&
        start.inMono && start.tySubst == p.start.tySubst && !start.monoTy.contains (k,0,452,453) do
      throw <| IO.userError "replay selected the wrong generic entry"
  let bad := specialized (.mk (.bool true) ⟨452,453⟩) (late := true)
  let .error err := Check.checkModel bad "demo" true
    | throw <| IO.userError "bad late initializer accepted"
  let .error replay := history bad "demo" | throw <| IO.userError "failed late visit was committed"
  unless err.span == ⟨452,453⟩ && replay.span == err.span && replay.msg == err.msg do
    throw <| IO.userError s!"wrong late initializer failure {err.msg} at {repr err.span}"
  IO.println "Checked selected generic initializer across the second drain"

#eval observe "specialized action" (specialized (.mk (.int 1) ⟨452, 453⟩)) (fun st =>
  match st.resAt.get? (0, 113, 114) with
  | some (.fn key) => key == "G<Int>::make"
  | _ => false)

#eval show IO Unit from do
  let g := specialized (.mk (.int 1) ⟨452,453⟩)
  let st ← IO.ofExcept ((Check.checkModel g "demo" true).mapError (·.msg))
  let .ok _ := roots st | throw <| IO.userError "specialized roots refused"
  for t in [{ st with callableOrder := "State::init" :: st.callableOrder },
            { st with constOrder := ["C","C"] },
            { st with monoTypes := st.monoTypes ++ st.monoTypes }] do
    let .error {kind := .limit .siteConflict, detail := "ambiguous declaration key", ..} := roots t
      | throw <| IO.userError "duplicate declaration key satisfied selection"
  unless st.callableOrder == ["G<Int>::make"] do
    throw <| IO.userError "lost the specialized declaration after draining pending"
  IO.println "Checked declaration key conflicts before root selection"

-- A generated subset binder must not shadow the Int local in the left set.
private def subset (name : String) : Graph :=
  let one := Expr.mk (.int 1) ⟨129, 130⟩
  let bind := Stmt.let_ (.mk (.path (path name 121)) (ident name 121).span) none one ⟨117, 131⟩
  let lhs := Expr.mk (.set [ref name 140]) ⟨139, 145⟩
  let rhs := Expr.mk (.set [.mk (.int 1) ⟨150, 151⟩]) ⟨149, 152⟩
  graph (ty "Bool" 45) (some (.mk (.block (.mk [bind] (.mk (.binary .le lhs rhs)
    ⟨139, 152⟩) ⟨115, 155⟩)) ⟨115, 155⟩))

#eval observe "ordinary subset" (subset "abc") (typeAt 140 143 .int)
#eval observe "subset captures __s" (subset "__s") (typeAt 140 143 .int)

private def optionGraph (braces : Bool) : Graph :=
  let opt := TypeExpr.mk (.path (path "Option" 45) [ty "Int" 52]) ⟨45, 56⟩
  let value := if braces then Expr.mk (.struct (path "None" 115) [] [] none) ⟨115, 122⟩
    else ref "None" 115
  graph opt (some value)

#eval observe "None path" (optionGraph false) (typeAt 115 119 (.option .int))
#eval observe "None with braces" (optionGraph true) (typeAt 115 122 (.option .int))
  (some (.optionStruct, "translator: a struct literal of this type"))

private def withPredicate (setting : String) (boolean : Bool) : Graph :=
  let result := if boolean then ty "Bool" 373 else ty "Int" 373
  let tail := Expr.mk (if boolean then .bool true else .int 1) ⟨380, 381⟩
  let test : FnItem := ⟨false, .fn, ident "test" 350, some ⟨.move, 355, 359⟩, [],
    result, .mk [] tail ⟨378, 384⟩, ⟨347, 384⟩, []⟩
  graph (ty "Int" 45) (some (.mk (.int 1) ⟨115, 116⟩)) (predicate := some test) (setting := setting)

-- Two request occurrences, one checker visit. Keep both paths in order
-- even when their declaration, unit and translated predicate coincide.
open Pipeline.Surface.Tr.Fragment.Whole.Records in
open Pipeline.Surface.Tr in
#eval show IO Unit from do
  let src := withPredicate "constraints" true
  let path : Surface.Path := ⟨[ident "State" 435, ident "test" 442], ⟨435,446⟩⟩
  let inv := ModelEntry.set (ident "invariants" 420)
    (.mk (.seq [.mk (.path path) path.span]) ⟨434,447⟩) ⟨420,448⟩
  let g := { src with files := src.files.map fun f =>
    { f with ast := ⟨f.ast.items.map fun
      | .model m => .model { m with entries := m.entries ++ [inv], span := ⟨219,449⟩ }
      | x => x⟩ } }
  let st ← IO.ofExcept ((Check.checkModel g "demo" true).mapError (·.msg))
  let .ok rs := roots st | throw <| IO.userError "repeated predicate failed selection"
  let [a,b] := rs.tests | throw <| IO.userError "lost a repeated predicate occurrence"
  unless a.val.key == "State::test" && a.val.key == b.val.key &&
      a.val.site == ⟨315,326⟩ && b.val.site == path.span do
    throw <| IO.userError "ordered predicate sites changed"
  let (visits,_) ← IO.ofExcept ((BodyHistory.history g "demo").mapError (·.msg))
  unless (visits.filter (BodyHistory.dispatched a.val.key)).length == 1 do
    throw <| IO.userError "expected one dispatch for both requests"
  let .ok () := scan st | throw <| IO.userError "repeated predicate failed the body scan"
  let (_,S) ← IO.ofExcept (stateOf st)
  for p in rs.tests do
    let r := p.val
    let _ ← IO.ofExcept (statePredFn st S (fun _ => none) (r.fn,r.unit,r.key))
  IO.println "Checked two ordered predicate sites against one committed dispatch"

-- Repeated successful requests must leave the first failure in order.
-- Swap two failing predicates, then repair each without reordering.
#eval show IO Unit from do
  let pred (name : String) (n : Nat) (ok : Bool) : FnItem :=
    let value : Expr := .mk (if ok then .bool true else .set []) ⟨n+40,n+44⟩
    ⟨false,.fn,ident name n,some ⟨.move,n+10,n+14⟩,[],ty "Bool" (n+20),
      .mk [] value ⟨n+38,n+46⟩,⟨n-3,n+47⟩,[]⟩
  let request (name : String) (n : Nat) : Expr :=
    let p : Path := ⟨[ident "State" n,ident name (n+7)],⟨n,n+7+name.length⟩⟩
    .mk (.path p) p.span
  for (order,a,b,expected) in [
      (["left","right"],false,false,some ("State::left",540)),
      (["right","left"],false,false,some ("State::right",640)),
      (["left","right"],true,false,some ("State::right",640)),
      (["left","right"],true,true,none)] do
    let tests := (["fine","fine"] ++ order).zipIdx.map fun (x,i) => request x (320+20*i)
    let inv := ModelEntry.set (ident "invariants" 300)
      (.mk (.seq tests) ⟨318,398⟩) ⟨300,399⟩
    let g := graph (ty "Int" 45) (some (.mk (.int 1) ⟨115,116⟩))
      (extra := [pred "fine" 400 true,pred "left" 500 a,pred "right" 600 b]) (settings := [inv])
    let st ← IO.ofExcept ((Check.checkModel g "demo" true).mapError (·.msg))
    let rs ← IO.ofExcept ((roots st).mapError (fun p => reprStr p))
    unless rs.tests.map (·.val.site.lo) == [320,340,360,380] do
      throw <| IO.userError "predicate sites lost or reordered"
    match scan st, expected with
    | .ok (), none => pure ()
    | .error ⟨.limit .emptyLiteralType,0,key,sp,_⟩, some (owner,lo) =>
      unless key == owner && sp == ⟨lo,lo+4⟩ do
        throw <| IO.userError s!"expected {owner} at {lo}, got {key} at {sp.lo}"
    | .error p, _ => throw <| IO.userError s!"unexpected predicate diagnostic {repr p}"
    | _, _ => throw <| IO.userError "skipped a failing predicate"
  IO.println "Checked first failing predicate after duplicate requests"

#eval show IO Unit from do
  for setting in ["invariants", "constraints"] do
    observe setting (withPredicate setting true) (typeAt 380 381 .bool)
    let .ok st := Check.checkModel (withPredicate setting false) "demo" true
      | throw <| IO.userError s!"expected the checker to accept an Int result in {setting}"
    let .error { kind := .predicateSignature, key := "State::test", span := ⟨315,326⟩, .. } := scan st
      | throw <| IO.userError s!"request frame admitted a non-Boolean result in {setting}"
  let bad := graph (ty "Int" 45) (some (ref "missing" 115))
  let .error diag := Check.checkModel bad "demo" true
    | throw <| IO.userError "checker accepted an unresolved name"
  let .error reported := scanModel bad "demo"
    | throw <| IO.userError "scanner discarded a checker error"
  unless reported.msg == diag.msg && reported.span == diag.span && reported.file == diag.file do
    throw <| IO.userError "scanner changed a checker diagnostic"
  IO.println "Checked recording, subset hygiene, Option syntax and predicate signatures"

-- Keep source-only limits local to the declaration that actually uses them.
private def unused : FnItem :=
  ⟨false, .fn, ident "unused" 506, none, [], ty "Int" 520,
    .mk [] (.mk (.seq []) ⟨531, 533⟩) ⟨529, 535⟩, ⟨503, 535⟩, []⟩

private def chain (count : Nat) (suffix : List Stmt := []) : Graph :=
  let stmts := (List.range count).map fun i =>
    let o := 600 + 20*i
    let p := path s!"a{i}" o
    Stmt.let_ (.mk (.path p) p.span) none (.mk (.int 1) ⟨o+8,o+9⟩) ⟨o,o+10⟩
  let tail := Expr.mk (.struct (path "State" 12000) []
    [(ident "x" 12008, some (.mk (.int 1) ⟨12011,12012⟩))] none) ⟨12000,12014⟩
  graph (ty "Int" 45) none (initBody := some (.mk (stmts ++ suffix) tail ⟨99,12016⟩))

#eval show IO Unit from do
  observe "specialized body" (specialized (.mk (.seq []) ⟨452, 454⟩))
    (fun st => st.monoTy.get? ("G<Int>::make",0,452,454) == some .int)
    (some (.emptyLiteralType, "translator: a sequence literal not of a sequence type")) "G<Int>::make"
  observe "unreached body" (graph (ty "Int" 45) (some (.mk (.int 1) ⟨115,116⟩))
    [.fn unused]) (typeAt 531 533 .int)
  observe "496 lets" (chain 496) (typeAt 12011 12012 .int)
  observe "497 lets" (chain 497) (typeAt 12011 12012 .int)
    (some (.bodyFuel, "translator: out of fuel"))
  IO.println "Checked reached bodies and the production budget"

-- The action probe misses this quantifier. The checker then checks
-- choose s in {self} { true } as a value of the model's state type.
open Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr in
#eval show IO Unit from do
  let domain := Expr.mk (.set [.mk .selfValue ⟨394,398⟩]) ⟨393,399⟩
  let s := Binder.mk (.mk (.path (path "s" 388)) ⟨388,389⟩) (.in_ domain) ⟨388,399⟩
  let choice := Expr.mk (.quant .choose [s] (.mk [] (.mk (.bool true) ⟨402,406⟩)
    ⟨400,408⟩)) ⟨381,408⟩
  let g := graph (ty "Int" 45) (some (.mk (.int 1) ⟨115,116⟩)) (nextTail := some choice)
  let st ← IO.ofExcept ((Check.checkModel g "demo" true).mapError (·.msg))
  let .ok rs := roots st | throw <| IO.userError "choose in next failed selection"
  let .mk [] tail _ := rs.next.fn.body | throw <| IO.userError "expected a bare next tail"
  unless typeAt tail.sp.lo tail.sp.hi rs.state st do
    throw <| IO.userError "choose in next lost its checked state type"
  let start ← IO.ofExcept ((entryAt st rs.next.key (.graph g "demo")).mapError (·.msg))
  let (_,b) ← IO.ofExcept ((Check.enter.run start).mapError (·.msg))
  let .ok (none,_) := (Check.actionCallAt (checkDepth-2) tail).run b
    | throw <| IO.userError "choose in next did not take the value path"
  if let .error issue := scan st then
    throw <| IO.userError s!"choose in next scan failed: {repr issue}"
  let model ← IO.ofExcept (Pipeline.Surface.Tr.trModel st)
  let env := TypedTLA.ValEnv.extend (fun _ => none) "self" (.int 7)
  let ([.int 7], false) := model.M.evA env model.M.next
    | throw <| IO.userError "choose from the singleton receiver did not return self"
  letI : Decidable (Ordinary tail) := by unfold Ordinary; split <;> infer_instance
  unless decide (Ordinary tail) do
    throw <| IO.userError "Ordinary excluded the checked choose in next"
  IO.println "Checked choose in next as an ordinary returned value"

-- The closed maps strategy spends one level per key. With 12 units left
-- at the choice, the last value set still has to fit at the deepest pick.
private def mapsChoice (hi : Int) : Graph :=
  let keys := Expr.mk (.range (.mk (.int 0) ⟨11030,11031⟩)
    (.mk (.int hi) ⟨11034,11035⟩) true) ⟨11030,11035⟩
  let vals := Expr.mk (.set [.mk (.int 1) ⟨11038,11039⟩]) ⟨11037,11040⟩
  let maps := Expr.mk (.call (ref "maps" 11025) [.mk none keys,.mk none vals]) ⟨11025,11041⟩
  let pick := Expr.mk (.call (ref "one_of" 11018) [.mk none maps]) ⟨11018,11042⟩
  chain 494 [.let_ (.mk (.path (path "m" 11014)) ⟨11014,11015⟩) none pick ⟨11010,11043⟩]

private def comprehension (literal : Bool) (elt : Expr) (decls : List Item := []) : Graph :=
  let seq := TypeExpr.mk (.path (path "Seq" 45) [ty "Int" 49]) ⟨45,53⟩
  let dom := Expr.mk (if literal then .seq [elt] else .set [elt]) ⟨134,145⟩
  let bs := [Binder.mk (.mk (.path (path "i" 130)) ⟨130,131⟩) (.in_ dom) ⟨130,145⟩]
  let bind := Stmt.let_ (.mk (.path (path "v" 117)) ⟨117,118⟩) none
    (.mk (.int 1) ⟨119,120⟩) ⟨116,121⟩
  let body := Expr.mk (.seqOf (.mk (.int 0) ⟨124,125⟩) bs none) ⟨123,146⟩
  graph seq (some (.mk (.block (.mk [bind] body ⟨115,147⟩)) ⟨115,147⟩)) decls

#eval show IO Unit from do
  observe "four map keys" (mapsChoice 3) (typeAt 11030 11035 (.set .int))
  observe "ten map keys" (mapsChoice 9) (typeAt 11030 11035 (.set .int))
    (some (.bodyFuel, "translator: out of fuel"))
#eval show IO Unit from do
  observe "literal sequence" (comprehension true (ref "v" 135)) (typeAt 134 145 (.seq .int))
  observe "closed set" (comprehension false (.mk (.int 1) ⟨135,136⟩)) (typeAt 134 145 (.set .int))
  observe "open set" (comprehension false (ref "v" 135)) (typeAt 134 145 (.set .int))
    (some (.openEnumeration, "translator: a sequence comprehension: not a closed set"))
  observe "unquotable set" (comprehension false (.mk (.bitVec "1u8") ⟨135,138⟩))
    (fun st => (st.tyAt.get? (0,135,138)).any Check.isBv)
    (some (.openEnumeration, "translator: a sequence comprehension: elements that are not literals"))
  IO.println "Checked mandatory enumeration and map choices"

private def domainCall (denom : Int) : Graph :=
  let quotient := Expr.mk (.binary .div (.mk (.int 1) ⟨530,531⟩)
    (.mk (.int denom) ⟨534,535⟩)) ⟨530,535⟩
  let f : FnItem := ⟨false, .fn, ident "div" 510, none, [], ty "Int" 520,
    .mk [] quotient ⟨528,537⟩, ⟨506,537⟩, []⟩
  let arg := Expr.mk (.call (ref "div" 135) []) ⟨135,140⟩
  comprehension false arg [.fn f]

#eval show IO Unit from do
  observe "closed function" (domainCall 1) (typeAt 134 145 (.set .int))
  observe "domain division by zero" (domainCall 0) (typeAt 134 145 (.set .int))
    (some (.openEnumeration, "translator: a sequence comprehension: not a closed set"))
#eval show IO Unit from do
  let skipped := Expr.mk (.binary .and (.mk (.bool false) ⟨135,136⟩)
    (.mk (.binary .eq (ref "v" 138) (.mk (.int 1) ⟨142,143⟩)) ⟨138,143⟩)) ⟨135,143⟩
  observe "short-circuited local" (comprehension false skipped) (typeAt 134 145 (.set .bool))
  IO.println "Checked closed domain evaluation"

-- A computed spread extends the target environment while evaluating the
-- override. If the Bool local is captured by the Int base, the guard fails.
private def spread (name : String) : Graph :=
  let bind := Stmt.let_ (.mk (.path (path name 104)) (ident name 104).span) none
    (.mk (.bool true) ⟨117,121⟩) ⟨100,122⟩
  let base := Expr.mk (.struct (path "State" 156) []
    [(ident "x" 162, some (.mk (.int 1) ⟨165,166⟩))] none) ⟨156,167⟩
  let x := Expr.mk (.if_ (ref name 135) (.mk [] (.mk (.int 7) ⟨146,147⟩) ⟨145,148⟩)
    (some (.mk (.int 0) ⟨152,153⟩))) ⟨132,153⟩
  let tail := Expr.mk (.struct (path "State" 123) [] [(ident "x" 129, some x)] (some base)) ⟨123,168⟩
  graph (ty "Int" 45) none (initBody := some (.mk [bind] tail ⟨99,174⟩))

#eval observe "spread partner" (spread "normal") (typeAt 135 141 .bool)
#eval observe "spread capture" (spread "__base") (typeAt 135 141 .bool)

private def wildcard (tuple : Bool) : Graph :=
  let p := Pattern.mk .wild ⟨118,119⟩
  let v := Expr.mk (.int 7) ⟨124,125⟩
  let pat := if tuple then Pattern.mk (.tuple [p,.mk (.path (path "a" 120)) ⟨120,121⟩]) ⟨117,122⟩ else p
  let val := if tuple then Expr.mk (.tuple [v,.mk (.int 0) ⟨126,127⟩]) ⟨123,128⟩ else v
  let bind := Stmt.let_ pat none val ⟨116,129⟩
  graph (ty "Int" 45) (some (.mk (.block (.mk [bind] (ref "_" 135) ⟨115,138⟩)) ⟨115,138⟩))

#eval observe "wildcard let" (wildcard false) (typeAt 135 136 .int)
#eval observe "tuple wildcard" (wildcard true) (typeAt 135 136 .int)

private def indexed (index : Int) : Graph :=
  let seq := Expr.mk (.seq [.mk (.int 1) ⟨136,137⟩]) ⟨135,138⟩
  comprehension false (.mk (.index seq (.mk (.int index) ⟨139,140⟩)) ⟨135,141⟩)

#eval observe "bad closed index" (indexed 1) (typeAt 134 145 (.set .int))
  (some (.openEnumeration, "translator: a sequence comprehension: not a closed set"))

-- Equal types, equal path span, distinct resolution writes. The expression
-- spans are intentionally distinct from the path spans.
private def writes (second : String) (aliasSpan := false) : Graph :=
  let bind (x : String) (o : Nat) := Stmt.let_ (.mk (.path (path x o)) ⟨o,o+1⟩)
    none (.mk (.int 1) ⟨o+2,o+3⟩) ⟨o,o+4⟩
  let lhs := Expr.mk (.path (path "a" 134)) ⟨133,135⟩
  let rhs := Expr.mk (.path (path second (if aliasSpan then 134 else 138))) ⟨138,140⟩
  let body := Block.mk [bind "a" 117,bind "b" 123] (.mk (.binary .add lhs rhs) ⟨133,140⟩) ⟨115,142⟩
  graph (ty "Int" 45) (some (.mk (.block body) ⟨115,142⟩))

#eval observe "same resolution twice" (writes "a") (typeAt 133 135 .int)
#eval show IO Unit from do
  let .ok st := Check.checkModel (writes "b" true) "demo" true
    | throw <| IO.userError "expected same-typed resolution collision to pass recording"
  let .error {kind := .limit .siteConflict, unit := 0, span := ⟨134,135⟩, ..} := scan st
    | throw <| IO.userError "ordinary resolution collision went undetected"
  IO.println "Checked computed spreads, wildcards, mandatory domains and resolution writes"

#eval observe "valid closed index" (indexed 0) (typeAt 134 145 (.set .int))

-- A projection translates, but its value is outside the scanner's evaluator.
-- The unknown must propagate even if a later let would discard that value.
#eval show IO Unit from do
  let pair := Expr.mk (.tuple [.mk (.int 1) ⟨136,137⟩, .mk (.int 2) ⟨138,139⟩]) ⟨135,140⟩
  let x := Expr.mk (.component pair 0 ⟨141,142⟩) ⟨135,142⟩
  let bind := Stmt.let_ (.mk (.path (path "j" 131)) ⟨131,132⟩) none x ⟨130,143⟩
  let discardX := Expr.mk (.block (.mk [bind] (.mk (.int 1) ⟨143,144⟩) ⟨130,145⟩)) ⟨130,145⟩
  for v in [x, discardX] do
    let .ok st := Check.checkModel (comprehension false v) "demo" true
      | throw <| IO.userError "expected checked projection"
    let .ok _ := Pipeline.Surface.Tr.trModel st
      | throw <| IO.userError "expected translatable projection"
    let .error {kind := .limit .openEnumeration, ..} := scan st
      | throw <| IO.userError "unknown closed value passed enumeration"
  IO.println "Checked unknown enumerations"

#eval show IO Unit from do
  let .ok st := Check.checkModel (writes "a") "demo" true
    | throw <| IO.userError "expected ordinary recording"
  let put (s : Check.St) (x : String) := (Check.noteRes ⟨134,135⟩ (.local_ x)).run s
  for synthetic in [false,true] do
    let ctx := { st with cur := 0, within := some "State::init", synthetic, inMono := !synthetic }
    let .ok (_, a) := put ctx "b" | throw <| IO.userError "first write"
    let .ok (_, b) := put a "b" | throw <| IO.userError "same write"
    let .ok (_, c) := put { b with within := some "other" } "a" | throw <| IO.userError "other owner"
    let .ok (_, d) := put { c with within := ctx.within, cur := 1 } "a"
      | throw <| IO.userError "other unit"
    let .ok () := scan d | throw <| IO.userError "unrelated keys collided"
    let .ok (_, clash) := put { d with cur := 0 } "a" | throw <| IO.userError "conflict"
    let .ok (_, restored) := put clash "b" | throw <| IO.userError "repeat first value"
    let .error {kind := .limit .siteConflict, span := ⟨134,135⟩, ..} := scan restored
      | throw <| IO.userError "missed conflicting instance writes"
  let .ok (_, clash) := (Check.noteRes ⟨240,251⟩ (.fn "State::next")).run { st with cur := 0 }
    | throw <| IO.userError "root write"
  let .ok (_, restored) := (Check.noteRes ⟨240,251⟩ (.fn "State::init")).run clash
    | throw <| IO.userError "root restore"
  let .error {kind := .limit .siteConflict, span := ⟨240,251⟩, ..} := roots restored
    | throw <| IO.userError "a conflicting request satisfied the selected premise"
  let .error {kind := .limit .siteConflict, span := ⟨240,251⟩, ..} := scan restored
    | throw <| IO.userError "restoring the ordinary root erased the collision"
  IO.println "Checked instance resolution collisions"

#eval show IO Unit from do
  let seq := Expr.mk (.seq [.mk (.int 1) ⟨116,117⟩]) ⟨115,118⟩
  let len := Expr.mk (.method seq (ident "len" 119) []) ⟨115,124⟩
  observe "known intrinsic" (graph (ty "Int" 45) (some len)) (typeAt 115 124 .int)
  -- Mutate a recorded call to test the failure boundary, without claiming
  -- that the current checker ever emits such a table.
  let .ok st := Check.checkModel (domainCall 1) "demo" true
    | throw <| IO.userError "missing checked call"
  let .error {kind := .limit .unclassifiedIntrinsic, ..} :=
      scan { st with resAt := st.resAt.erase (0,135,138) }
    | throw <| IO.userError "unclassified call treated as an intrinsic"
  IO.println "Checked intrinsic classification"

-- Graph spans are independent. Resolution uses the path, while typing
-- uses the enclosing expression. Neither requires a parse round trip.
#eval show IO Unit from do
  let decls := [Item.const ⟨ident "x" 6, ty "Int" 9, some (.mk (.int 7) ⟨15,16⟩), ⟨0,17⟩⟩]
  let wide := Expr.mk (.path (path "x" 115)) ⟨114,117⟩
  observe "wide constant" (graph (ty "Int" 45) (some wide) decls) fun st =>
    constantAt 115 st && typeAt 114 117 .int st && !st.tyAt.contains (0,115,116)

#eval observe "receiver path" (graph (ty "Int" 45) (some (.mk (.int 1) ⟨115,116⟩))
  (nextTail := some (ref "self" 210))) fun st =>
    let cx := Pipeline.Surface.Tr.Cx.forCall st 0 "State::next" "next" (self := some "self")
    st.resAt.get? (0,210,214) == some (.local_ "self") &&
      Pipeline.Surface.Tr.stateRecv cx (ref "self" 210) &&
      !Pipeline.Surface.Tr.stateRecv cx (ref "other" 210)

private def naturalDomain (i : Int) : Graph :=
  let bind := Stmt.let_ (.mk (.path (path "x" 532)) ⟨532,533⟩) none
    (.mk (.int i) ⟨536,538⟩) ⟨528,539⟩
  let f : FnItem := ⟨false, .fn, ident "f" 510, none, [], ty "Nat" 520,
    .mk [bind] (ref "x" 540) ⟨526,542⟩, ⟨506,542⟩, []⟩
  comprehension false (.mk (.call (ref "f" 135) []) ⟨135,138⟩) [.fn f]

#eval show IO Unit from do
  let converted := fun (st : Check.St) => st.wantAt.get? (0,540,541) == some .nat
  observe "nonnegative conversion" (naturalDomain 1) converted
  observe "negative conversion" (naturalDomain (-1)) converted
    (some (.openEnumeration, "translator: a sequence comprehension: not a closed set"))

private def conflicting (label : String) (g : Graph) (sp : Span) : IO Unit := do
  match Check.checkModel g "demo" true with
  | .error d => throw <| IO.userError s!"{label} checker rejected {d.msg}"
  | .ok st =>
    let .error (.alias 0 (_,lo,hi)) := checkSpans st
      | throw <| IO.userError s!"{label} expected aliased occurrence keys"
    let .error {kind := .limit .siteConflict, unit := 0, span := bad, ..} := roots st
      | throw <| IO.userError s!"{label} expected selection to reject the alias"
    unless sp == bad && lo == sp.lo && hi == sp.hi do
      throw <| IO.userError s!"{label} wrong occurrence at {repr bad}"
    let .error {kind := .limit .siteConflict, unit := 0, span, ..} := scan st
      | throw <| IO.userError s!"{label} missed SiteConflict at {repr sp}"
    unless span == sp do throw <| IO.userError s!"{label} wrong conflict at {repr span}"

private def methods (aliasSpan reverse : Bool) : Graph :=
  let len : FnItem := ⟨false, .fn, ident "len" 510, some ⟨.move, 516, 520⟩, [],
    ty "Bool" 524, .mk [] (.mk (.bool true) ⟨531,535⟩) ⟨529,537⟩, ⟨506,537⟩, []⟩
  let declared := Expr.mk (.method (.mk .selfValue ⟨600,604⟩) (ident "len" 605) []) ⟨600,610⟩
  let seq := Expr.mk (.seq [.mk (.int 1) ⟨621,622⟩]) ⟨620,623⟩
  let builtin := Expr.mk (.method seq (ident "len" (if aliasSpan then 605 else 624)) []) ⟨620,629⟩
  let bind (v : Expr) (x : String) (lo : Nat) :=
    Stmt.let_ (.mk (.path (path x lo)) ⟨lo,lo+1⟩) none v ⟨lo,lo+15⟩
  let lets := [bind declared "a" 596, bind builtin "b" 616]
  let tail := Expr.mk (.block (.mk (if reverse then lets.reverse else lets)
    (.mk .selfValue ⟨632,636⟩) ⟨594,638⟩)) ⟨594,638⟩
  graph (ty "Int" 45) (some (.mk (.int 1) ⟨115,116⟩)) (nextTail := some tail) (extra := [len])

#eval show IO Unit from do
  observe "distinct methods" (methods false false) fun st =>
    typeAt 600 610 .bool st && typeAt 620 629 .int st
  for reverse in [false,true] do
    conflicting "intrinsic and declared method" (methods true reverse) ⟨605,608⟩

private def patterns (aliasSpan : Bool) : Graph :=
  let seq := TypeExpr.mk (.path (path "Seq" 45) [ty "Int" 49]) ⟨45,53⟩
  let bind (x : String) (lo pos : Nat) (v : ExprKind) :=
    let p := Pattern.mk (.path (path x lo)) ⟨lo,lo+1⟩
    let d := Expr.mk (.seq [.mk v ⟨pos+1,pos+2⟩]) ⟨pos,pos+3⟩
    Binder.mk p (.in_ d) ⟨pos-4,pos+3⟩
  let bs := [bind "i" 130 134 (.int 1), bind "j" (if aliasSpan then 130 else 146) 150 (.bool true)]
  graph seq (some (.mk (.seqOf (.mk (.int 0) ⟨124,125⟩) bs none) ⟨123,155⟩))

#eval show IO Unit from do
  observe "distinct pattern sites" (patterns false) fun st =>
    st.patTy.get? (0,130,131) == some .int && st.patTy.get? (0,146,147) == some .bool
  conflicting "binder types" (patterns true) ⟨130,131⟩
  IO.println "Checked graph keys, receiver, Nat conversion, intrinsic and pattern collisions"

-- Distinct callees, only one resolution. The enclosing expression spans
-- differ even when the inner paths are made to share their lookup key.
private def binding (name : String) (pos : Nat) (v : Expr) (nat := false) : Stmt :=
  let p := path name pos
  .let_ (.mk (.path p) p.span) (if nat then some (ty "Nat" (pos+2)) else none) v ⟨pos,pos+18⟩

private def inferred (qualified reverse aliasSpan : Bool) : Graph :=
  let f : FnItem := ⟨false, .fn, ident "f" 510, none, [], ty "Int" 520,
    .mk [] (.mk (.int 1) ⟨531,532⟩) ⟨529,535⟩, ⟨506,535⟩, []⟩
  let a := binding "a" 600 (.mk (.call (ref "f" 608) []) ⟨608,611⟩)
  let p := if qualified then Path.mk [ident "Option" 628, ident "Some" 636] ⟨628,640⟩
    else path "Some" 628
  let b := binding "b" 620 (.mk (.call (.mk (.path
    (if aliasSpan then { p with span := ⟨608,609⟩ } else p)) p.span)
    [.mk none (.mk (.int 1) ⟨641,642⟩)]) ⟨628,643⟩)
  graph (ty "Int" 45) (some (.mk (.block (.mk (if reverse then [b,a] else [a,b])
    (.mk (.int 0) ⟨648,649⟩) ⟨595,651⟩)) ⟨595,651⟩)) [.fn f]

#eval show IO Unit from do
  for reverse in [false,true] do
    observe "inferred Some" (inferred false reverse false) (typeAt 628 643 (.option .int))
    observe "qualified Some" (inferred true reverse false) (typeAt 628 643 (.option .int))
      (some (.inferredQualifiedSome, "translator: not yet the call Option::Some"))
    for qualified in [false,true] do
      conflicting "inherited callee" (inferred qualified reverse true) ⟨608,609⟩

private def conversionBody (aliasSpan : Bool) : Expr :=
  let i := binding "i" 600 (.mk (.int 1) ⟨608,609⟩)
  let n := binding "n" 620 (ref "i" 628) true
  let v := Expr.mk (.int (-1)) (if aliasSpan then ⟨628,629⟩ else ⟨648,650⟩)
  .mk (.block (.mk [i,n] v ⟨595,651⟩)) ⟨595,651⟩

#eval show IO Unit from do
  let ordinary := fun e => graph (ty "Int" 45) (some e)
  observe "ordinary conversion" (ordinary (conversionBody false)) fun st =>
    st.wantAt.get? (0,628,629) == some .nat && !st.wantAt.contains (0,648,650)
  observe "instance conversion" (specialized (conversionBody false)) fun st =>
    st.monoWant.get? ("G<Int>::make",0,628,629) == some .nat &&
    !st.monoWant.contains ("G<Int>::make",0,648,650)
  conflicting "inherited conversion" (ordinary (conversionBody true)) ⟨628,629⟩
  conflicting "inherited instance conversion" (specialized (conversionBody true)) ⟨628,629⟩
  -- An unused ordinary declaration writes a key that the instance can
  -- fall back to. There is no second write in either table.
  let f := { unused with body := .mk [] (conversionBody false) ⟨590,655⟩ }
  let fallback := fun sp => specialized (.mk (.int (-1)) sp) [.fn f]
  observe "distinct fallback" (fallback ⟨452,454⟩) fun st =>
    st.wantAt.get? (0,628,629) == some .nat &&
    !st.monoWant.contains ("G<Int>::make",0,628,629)
  conflicting "ordinary fallback" (fallback ⟨628,629⟩) ⟨628,629⟩

private def narrowed (aliasSpan : Bool) : Graph :=
  let a := binding "a" 600 (.mk (.method (.mk (.int 1) ⟨608,609⟩)
    (ident "to_nat" 610) []) ⟨608,618⟩)
  let b := binding "b" 620 (.mk (.int 2) (if aliasSpan then ⟨608,609⟩ else ⟨628,629⟩)) true
  graph (ty "Int" 45) (some (.mk (.block (.mk [a,b] (.mk (.int 0) ⟨648,649⟩)
    ⟨595,651⟩)) ⟨595,651⟩))

#eval show IO Unit from do
  observe "separate literal" (narrowed false) fun st =>
    typeAt 608 609 .int st && typeAt 628 629 .nat st
  conflicting "narrowed receiver" (narrowed true) ⟨608,609⟩
  conflicting "identical resolution" (writes "a" true) ⟨134,135⟩
  let some good := (writes "a").files.head? | throw <| IO.userError "missing unit"
  let some bad := (writes "a" true).files.head? | throw <| IO.userError "missing mutation"
  let .ok () := Occurrence.check [good.ast,good.ast] 0
    | throw <| IO.userError "ranges in distinct units collided"
  let .error (.alias 1 (.resolution,134,135)) := Occurrence.check [good.ast,bad.ast] 0
    | throw <| IO.userError "alias in a later unit escaped"
  IO.println "Checked occurrence keys before resolution, coercion and literal narrowing"

-- Put each generated role between a live local and its read. Equal types
-- force us to check the actual value rather than just successful typing.
open Pipeline.Surface.Tr TypedTLA in
#eval show IO Unit from do
  let cx : Cx := { st := { units := #[], model := default }, unit := 0, fn := "a.b%$" }
  let roles := [
    ("natElement1","__c1"), ("natOption1","__d1"), ("natValue1","__m1"),
    ("natTuple1","__t1"), ("natMap","__nm"), ("minX","__x"), ("minY","__y"),
    ("minSet","__s"), ("sumChoice","__c"), ("base","__base"), ("mapKey","__k"),
    ("mapDomain","__d"), ("seq","__a"), ("seqIndex","__i"), ("removeKey","__x"),
    ("removeMap","__m"), ("updateSeq","__q"), ("updateIndex","__i"), ("pick0","x#0"),
    ("receiver","self"), ("args","__args"), ("n","__n"), ("sum","__sum"), ("sa","__sa"),
    ("ms","__ms"), ("subsetX","__x"), ("subsetS","__s"), ("l","__l0"), ("keys","__keys"),
    ("q","__q"), ("t","__t"), ("r","__r"), ("p","__p"), ("b","__b")]
  let slots := roles.map (fun (role,x) => (cx.temp role,x)) ++ [
    (generated "s","__s"), (generated "p","__p"), (generated "m","__m"),
    (generated "bounds","__bounds"), (generated "range","__range"), (generated "ignore","_"),
    (generated "type" "1","1"), (generated "typeSeq" "1","s1"),
    (generated "typeIndex" "1","i1"), (generated "typePayload" "1","p1"),
    (generated "typeMatch" "1","m1")]
  unless (slots.map Prod.fst).eraseDups.length == slots.length do
    throw <| IO.userError "temporary roles overlap"
  for (slot,old) in slots do
    for x in [cx.name old, cx.name slot, "type_ok." ++ old, "self", "next"] do
      let env := TyEnv.extend (fun _ => none) x .int
      let .ok read := varAt (Φ := .empty) (Γ := env.extend slot .int) x .int
        | throw <| IO.userError s!"lost local {x} under {slot}"
      let term := Tm.letIn slot (Tm.intLit 0) read
      let .ok (.int 7) := evalM {ints := .checked64} .empty (ValEnv.extend (fun _ => none) x (.int 7)) term.e
        | throw <| IO.userError s!"captured local {x} under {slot}"
  IO.println s!"Checked {slots.length} generated binder roles"

-- Range keys have to survive both unit lookup and endpoint adjustment.
private def rangeField (lo hi : Expr) (inclusive := true) : TypeExpr :=
  .mk (.range lo hi inclusive) ⟨lo.sp.lo,hi.sp.hi⟩

private def rangeLit (n : Int) (pos : Nat) : Expr := .mk (.int n) ⟨pos,pos+1⟩

private def twoRanges (state other : TypeExpr) (first imported : Bool) : Graph :=
  let extra := Item.struct ⟨ident "Unused" 350, [],
    [⟨ident "y" 360,other,⟨360,390⟩⟩], [], ⟨342,392⟩⟩
  let g := graph state (some (rangeLit 1 115))
  let entry := g.files.headD ⟨"limits.spock",none,⟨[]⟩⟩
  let items := entry.ast.items
  if imported then
    let leaf := ident "leaf" 401
    let useLeaf := Item.use ⟨⟨[],leaf,leaf.span⟩,none,.path,[],⟨397,406⟩⟩
    { g with files := [{ entry with ast := ⟨useLeaf :: items⟩ },
        ⟨"leaf.spock", some "leaf", ⟨[extra]⟩⟩] }
  else { g with files := [{entry with ast := ⟨if first then extra :: items else items ++ [extra]⟩}] }

private def rangeIndex (n : Int) (offset : Nat) : Expr :=
  let seq := Expr.mk (.seq [rangeLit n (offset+2)]) ⟨offset+1,offset+4⟩
  .mk (.index seq (rangeLit 0 (offset+5))) ⟨600,offset+7⟩

-- Exercise both the actual invariant installed by trModel and the binder
-- domain, including the otherwise unused declaration in its own unit.
private def checkRanges (label : String) (g : Graph) (otherLo : Int) : IO Unit := do
  let st ← IO.ofExcept ((Check.checkModel g "demo" true).mapError fun d => s!"{label} checker {d.msg}")
  if let .error p := scan st then throw <| IO.userError s!"{label} scan {repr p}"
  let model ← IO.ofExcept (Pipeline.Surface.Tr.trModel st)
  let [inv] := model.M.invs | throw <| IO.userError s!"{label} expected generated invariant"
  for i in [-1,0,1,2] do
    let env := TypedTLA.ValEnv.extend (fun _ => none) "self" (.int i)
    let .ok (.bool accepted) := TypedTLA.evalM model.M.cfg .empty env inv
      | throw <| IO.userError s!"{label} invariant failed to evaluate on {i}"
    unless accepted == (i == 1) do
      throw <| IO.userError s!"{label} invariant on {i} returned {accepted}, expected {i == 1}"
  for (decl,j) in st.types.toList.zipIdx do
    let .struct [⟨field,t⟩] := decl.kind | throw <| IO.userError s!"{label} field layout"
    let some unit := st.typeUnits[j]? | throw <| IO.userError s!"{label} missing declaration unit"
    let cx : Pipeline.Surface.Tr.Cx := { st, unit, fn := "domain" }
    let dom ← IO.ofExcept (Pipeline.Surface.Tr.tyDom 1000 .empty (fun _ => none) cx t)
    let .ok (.set xs) := TypedTLA.evalM model.M.cfg .empty (fun _ => none) dom.tm.e
      | throw <| IO.userError s!"{label} domain failed to evaluate"
    let expected := if field == "x" || otherLo == 1 then [TypedTLA.Val.int 1] else [.int 0,.int 1]
    unless xs == expected do
      throw <| IO.userError s!"{label} {decl.name} wrong domain {repr xs}"
    let .range lo hi := t | throw <| IO.userError s!"{label} missing range"
    unless boundValue cx lo == some (if field == "x" then 1 else otherLo) && boundValue cx hi == some 1 do
      throw <| IO.userError s!"{label} {decl.name} scanner and generated domain disagree"

#eval show IO Unit from do
  let state := rangeField (rangeLit 1 45) (rangeLit 1 49)
  let unusedRange := rangeField (rangeLit 0 364) (rangeLit 2 367) false
  let equal := rangeField (rangeLit 1 364) (rangeLit 1 367)
  for first in [false,true] do
    checkRanges s!"equal bounds, unused first = {first}" (twoRanges state equal first false) 1
    checkRanges s!"exclusive upper, unused first = {first}" (twoRanges state unusedRange first false) 0

#eval show IO Unit from do
  let state := rangeField (rangeIndex 1 610) (rangeLit 1 625)
  let other := rangeField (rangeIndex 0 640) (rangeLit 1 655)
  let equal := rangeField (rangeIndex 1 640) (rangeLit 1 655)
  let exclusive := rangeField (rangeLit 0 635) (rangeIndex 2 640) false
  for first in [true,false] do
    checkRanges s!"different ends, unused first = {first}" (twoRanges state other first false) 0
    checkRanges s!"equal indexed bounds, unused first = {first}" (twoRanges state equal first false) 1
    checkRanges s!"exclusive index, unused first = {first}" (twoRanges state exclusive first false) 0

#eval show IO Unit from do
  let state := rangeField (rangeIndex 1 610) (rangeLit 1 625)
  let other := rangeField (rangeIndex 0 610) (rangeLit 1 625)
  checkRanges "same positions in different units" (twoRanges state other false true) 0
  IO.println "Checked generated range invariants and binder domains across declaration orders and units"

-- An unqualified helper can share its spelling with a method. Check the
-- resolved edges before comparing the scan with the selected action.
private def freeHelper (name result : String) (body : Expr) : FnItem :=
  ⟨false, .fn, ident name 510, none, [], ty result 520, .mk [] body ⟨528,538⟩, ⟨506,538⟩, []⟩

private def helperAtInit (name result : String) (body : Expr)
    (expected : Option (Tag × String) := none) : IO Unit := do
  let f := freeHelper name result body
  let call := Expr.mk (.call (ref name 135) []) ⟨135,141⟩
  let g := graph (ty result 45) (some call) [.fn f]
  let .ok st := Check.checkModel g "demo" true
    | throw <| IO.userError s!"{name} rejected by checker"
  let .ok rs := roots st | throw <| IO.userError s!"{name} failed selection"
  let root := rs.initial
  let recursive := expected.map Prod.fst == some .natRecursion
  unless root.key == "State::init" && st.resAt.get? (0,135,139) == some (.fn name) &&
      st.refs.getD root.key [] == [name] && st.refs.getD name [] == (if recursive then [name] else []) &&
      (!recursive || st.resAt.get? (0,531,535) == some (.fn name)) do
    throw <| IO.userError s!"wrong call graph for State::init → {name}"
  let observed ← match scan st with
    | .ok () => pure none
    | .error {kind := .limit t, key, span, ..} => pure (some (t, key, span))
    | .error issue => throw <| IO.userError s!"unexpected problem {repr issue}"
  let .ok (_, S) := Pipeline.Surface.Tr.stateOf st
    | throw <| IO.userError "no state layout"
  let init := Pipeline.Surface.Tr.stepActOf st S (root.fn, root.unit, root.key) (fun _ => none) false
  let reason := match init with | .ok _ => none | .error msg => some msg
  let site := if recursive then (ref name 531).sp else body.sp
  let want := expected.map fun (t, _) => (t, name, site)
  unless observed == want && reason == expected.map Prod.snd do
    throw <| IO.userError s!"{name}() → {result}, got {repr (observed,reason)}, expected {repr (want,expected.map Prod.snd)}"

#eval helperAtInit "seed" "Nat" (rangeLit 1 531)
#eval helperAtInit "init" "Nat" (rangeLit 1 531)
-- A checked bit-vector not is a limit at the operator, before trAt
-- requests Bool for the operand. Boolean not uses the same call edge.
#eval helperAtInit "seed" "Bool" (.mk (.unary .not (.mk (.bool true) ⟨532,536⟩)) ⟨531,536⟩)
#eval helperAtInit "seed" "u8" (.mk (.unary .not (.mk (.bitVec "1u8") ⟨532,535⟩)) ⟨531,535⟩)
  (some (.bitNot, "translator: an expression has the wrong type"))
#eval helperAtInit "seed" "u64" (.mk (.int 9223372036854775807) ⟨531,550⟩)
#eval helperAtInit "seed" "u64" (.mk (.int 9223372036854775808) ⟨531,550⟩)
  (some (.bitDigits, "translator: Int literal out of range: 9223372036854775808"))
#eval helperAtInit "seed" "i8" (.mk (.unary .neg (.mk (.int 128) ⟨532,535⟩)) ⟨531,535⟩)
#eval helperAtInit "seed" "u8" (.mk (.bitVec "255u8") ⟨531,536⟩)
#eval helperAtInit "seed" "u8" (.mk (.bitVec "256u8") ⟨531,536⟩)
  (some (.bitDigits, "translator: fixed-width literal out of range: 256u8"))
#eval helperAtInit "seed" "u8" (.mk (.bitVec "1__2u8") ⟨531,537⟩)
  (some (.bitDigits, "translator: invalid digit separator in 1__2u8"))
#eval helperAtInit "seed" "u8" (.mk (.bitVec "u8") ⟨531,533⟩)
  (some (.bitDigits, "translator: the literal u8"))
#eval helperAtInit "init" "u8" (.mk (.bitVec "u8") ⟨531,533⟩)
  (some (.bitDigits, "translator: the literal u8"))
#eval helperAtInit "init" "Nat" (.mk (.call (ref "init" 531) []) ⟨531,537⟩)
  (some (.natRecursion, "translator: not yet the recursive function init over Nat"))

#eval show IO Unit from do
  let call := Expr.mk (.call (ref "test" 380) []) ⟨380,386⟩
  let cond := Expr.mk (.binary .eq call (rangeLit 1 390)) ⟨380,391⟩
  let pred : FnItem := ⟨false, .fn, ident "test" 350, some ⟨.move,355,359⟩, [], ty "Bool" 373,
    .mk [] cond ⟨378,393⟩, ⟨347,393⟩, []⟩
  let helper := freeHelper "test" "Nat" (rangeLit 1 531)
  let g := graph (ty "Int" 45) (some (rangeLit 1 115)) [.fn helper] (predicate := some pred)
  observe "predicate and free helper" g fun st =>
    st.refs.getD "State::test" [] == ["test"] && st.resAt.get? (0,380,384) == some (.fn "test")
  -- A root may carry a display name, as in trRefine. Only the resolved
  -- declaration key identifies that frame when translating a nested call.
  let .ok st := Check.checkModel g "demo" true | throw <| IO.userError "predicate lost"
  let .ok (_, S) := Pipeline.Surface.Tr.stateOf st | throw <| IO.userError "no state layout"
  let cx : Pipeline.Surface.Tr.Cx :=
    { st, unit := 0, key := "State::test", fn := "test", self := some "self", stack := ["test"] }
  if let .error msg := Pipeline.Surface.Tr.trBlockAt 1000 .empty (Pipeline.Model.selfTy S)
      cx .bool [] cond then
    throw <| IO.userError s!"a display name triggered recursion in a mapping body, {msg}"

#eval show IO Unit from do
  let x := Expr.mk (.call (ref "make" 452) []) ⟨452,458⟩
  let maker : FnItem := ⟨false, .action, ident "make" 420, none, [], ty "State" 430,
    .mk [] (.mk (.struct (path "State" 440) [] [(ident "x" 449, some x)] none)
      ⟨440,460⟩) ⟨438,462⟩, ⟨413,462⟩, []⟩
  let p : Path := ⟨[ident "State" 115, ident "make" 122], ⟨115,126⟩⟩
  let call := Expr.mk (.call (.mk (.path p) p.span) []) ⟨115,128⟩
  let helper := freeHelper "make" "Nat" (rangeLit 1 531)
  let g := graph (ty "Nat" 45) none [.fn helper] (some (.mk [] call ⟨99,174⟩)) (extra := [maker])
  observe "nested action and free helper" g fun st =>
    st.refs.getD "State::init" [] == ["State::make"] && st.refs.getD "State::make" [] == ["make"] &&
      st.resAt.get? (0,452,456) == some (.fn "make")
  IO.println "Checked active declaration keys at roots, nested actions and recursive calls"

-- E₀ is self.test(). Each false && Eᵢ costs three units, including
-- the expected-type wrapper on the right. All occurrence spans are fresh.
private def recursivePredicate (depth : Nat) (exhausts : Bool) : IO Unit := do
  let start := 380 + 9 * depth
  let hi := start + 11
  let key := "State::test"
  let m := ident "test" (start+5)
  let recv := Expr.mk .selfValue ⟨start,start+4⟩
  let call := Expr.mk (.method recv m []) ⟨start,hi⟩
  let tail := (List.range depth).foldr (fun i rhs =>
    let lo := 380 + 9 * i
    Expr.mk (.binary .and (.mk (.bool false) ⟨lo,lo+5⟩) rhs) ⟨lo,hi⟩) call
  let f : FnItem := ⟨false, .fn, ident "test" 350, some ⟨.move,355,359⟩, [], ty "Bool" 373,
    .mk [] tail ⟨378,hi+2⟩, ⟨347,hi+2⟩, []⟩
  let g := graph (ty "Int" 45) (some (rangeLit 1 115)) (predicate := some f)
  let recorded := fun (st : Check.St) => st.refs.getD key [] == [key] &&
    st.resAt.get? (0,m.span.lo,m.span.hi) == some (.fn key)
  let expected := if exhausts then some (Tag.bodyFuel, "translator: out of fuel") else none
  observe s!"recursive invariant at depth {depth}" g recorded expected key

#eval recursivePredicate 200 true
#eval recursivePredicate 1 false
#eval recursivePredicate 164 false
#eval recursivePredicate 165 true

-- A second letRec inside the first must retain the first signature.
#eval show IO Unit from do
  let call := Expr.mk (.call (ref "via" 380) [.mk none (.mk .selfValue ⟨384,388⟩)]) ⟨380,389⟩
  let pred : FnItem := ⟨false, .fn, ident "test" 350, some ⟨.move,355,359⟩, [], ty "Bool" 373,
    .mk [] call ⟨378,391⟩, ⟨347,391⟩, []⟩
  let back := Expr.mk (.method (ref "s" 540) (ident "test" 542) []) ⟨540,548⟩
  let via : FnItem := ⟨false, .fn, ident "via" 510, none,
    [.mk (ident "s" 514) (ty "State" 517) ⟨514,522⟩], ty "Bool" 528,
    .mk [] back ⟨538,550⟩, ⟨506,550⟩, []⟩
  let g := graph (ty "Int" 45) (some (rangeLit 1 115)) [.fn via] (predicate := some pred)
  observe "mutual predicate recursion" g fun st =>
    st.refs.getD "State::test" [] == ["via"] && st.refs.getD "via" [] == ["State::test"]
  IO.println "Checked recursive predicate fuel at depths 1, 164, 165 and 200 and mutual calls"

-- A bound can be interned by a specialization the model never calls.
private def scopedSum (o : Nat) : Expr :=
  let dom := rangeField (rangeLit 0 (o+8)) (ref "N" (o+12))
  let b := Binder.mk (.mk (.path (path "i" (o+4))) ⟨o+4,o+5⟩) (.type dom) ⟨o+4,o+13⟩
  .mk (.quant .sum [b] (.mk [] (ref "i" (o+16)) ⟨o+14,o+19⟩)) ⟨o,o+19⟩

private def twoMethods (first : Bool) : Graph :=
  let n := Item.const ⟨ident "N" 6, ty "Int" 9, some (rangeLit 1 15), ⟨0,17⟩⟩
  let g := specialized (scopedSum 600) [n]
  let other : FnItem := ⟨false,.action,ident "first" 510,none,[],ty "State" 520,
    .mk [] (.mk (.struct (path "State" 530) [] [(ident "x" 539, some (scopedSum 550))]
      none) ⟨530,571⟩) ⟨528,573⟩, ⟨500,574⟩, []⟩
  { g with files := g.files.map fun file => { file with ast := ⟨file.ast.items.map fun
    | .impl i => if i.ty.text == "G" then
        .impl {i with items := if first then other :: i.items else i.items ++ [other]}
      else .impl i
    | item => item⟩ } }

open Pipeline.Surface.Tr.Fragment.Whole.Records in
#eval show IO Unit from do
  for first in [false,true] do
    let g := twoMethods first
    let st ← IO.ofExcept ((Check.checkModel g "demo" true).mapError (·.msg))
    unless st.monoRes.get? ("G<Int>::first",0,562,563) == some (.const "N") &&
        st.monoRes.get? ("G<Int>::make",0,612,613) == some (.const "N") &&
        !st.resAt.contains (0,562,563) && !st.resAt.contains (0,612,613) do
      throw <| IO.userError "expected two different specialized recordings of N"
    let some bound := (Joint.layout g st).find? (·.pos.group == "bound:N")
      | throw <| IO.userError "missing N in the joint layout walk"
    let key : Joint.Key := if first then (some "G<Int>::first",0,562,563)
                          else (some "G<Int>::make",0,612,613)
    let clash := {st with resClash := st.resClash.insert key}
    unless Joint.query st bound == some key && Joint.resolve st bound == some (.const "N") &&
        !Joint.clashing st bound && Joint.clashing clash bound do
      throw <| IO.userError s!"first = {first}: joint bound lookup {repr (Joint.query st bound)}"
    let scanned := scan st
    let translated := Pipeline.Surface.Tr.trModel st
    unless scanned.isOk && translated.isOk do
      throw <| IO.userError s!"first = {first}: bound owner lost, scan {repr scanned}, translation {translated.toOption.isSome}"
  IO.println "Checked shared bounds under both specialized recording owners"

private def cell (p : Nat) (rhs : Int) : TypeExpr :=
  let hi := Expr.mk (.binary .add (rangeLit 1 (p+9)) (rangeLit rhs (p+13))) ⟨p+9,p+14⟩
  applied "Cell" p (rangeField (rangeLit 0 (p+5)) hi)

private def keep (reverse : Bool) (rhs : Int) : Graph :=
  let decl := Item.struct ⟨ident "Cell" 408,[ident "T" 413],
    [⟨ident "v" 420,ty "T" 423,⟨420,424⟩⟩],[],⟨400,426⟩⟩
  let (src,dst) := if reverse then (480,450) else (450,480)
  let f : FnItem := ⟨false,.fn,ident "keep" 442,none,
    [.mk (ident "x" 447) (cell src 1) ⟨447,466⟩], cell dst rhs,
    .mk [] (ref "x" 500) ⟨498,503⟩,⟨430,503⟩,[]⟩
  graph (ty "Int" 45) (some (rangeLit 1 115)) (if reverse then [.fn f,decl] else [decl,.fn f])

#eval show IO Unit from do
  for reverse in [false,true] do
    observe "equal Cell<0..=1 + 1>" (keep reverse 1) fun st =>
      match st.callables.get? "keep", st.monoTypes with
      | some (.fn [.def_ a] (.def_ b)), [(("Cell",[_]),.def_ c)] => a == b && b == c
      | _, _ => false
    let .error d := Check.checkModel (keep reverse 2) "demo" true
      | throw <| IO.userError "different computed ranges collapsed"
    unless d.span == ⟨500,501⟩ do throw <| IO.userError s!"unexpected Cell failure {d.msg}"
  IO.println "Checked computed range equality at generic instantiation"

private def shadow (constant first : Bool) (x : String) : Graph :=
  let outer := Item.type ⟨ident "X" 410,[],.alias (ty x 414),⟨405,420⟩⟩
  let bound := fun o => rangeField (rangeLit 0 o) (ref "N" (o+4))
  let gen := Item.struct ⟨ident "G" 430,[ident "X" 432],
    [⟨ident "tag" 438,ty "X" 443,⟨438,444⟩⟩,
     ⟨ident "v" 446,if constant then bound 449 else ty "A" 449,⟨446,455⟩⟩],[],⟨424,457⟩⟩
  let force := Item.struct ⟨ident "Force" 470,[],
    [⟨ident "g" 478,applied "G" 481 (ty "Int" 483),⟨478,488⟩⟩],[],⟨463,490⟩⟩
  let plain := if constant then Item.struct ⟨ident "Use" 510,[],
      [⟨ident "y" 518,bound 521,⟨518,527⟩⟩],[],⟨503,529⟩⟩
    else Item.type ⟨ident "A" 508,[],.alias (applied "Set" 512 (ty "X" 516)),⟨503,520⟩⟩
  let n := Item.const ⟨ident "N" 550,ty "X" 553,some (rangeLit 1 557),⟨544,559⟩⟩
  graph (ty "Int" 45) (some (rangeLit 1 115)) ([outer,gen] ++
    (if first then [force,plain] else [plain,force]) ++ (if constant then [n] else []))

#eval show IO Unit from do
  for first in [false,true] do
    observe s!"G<Int> before alias = {first}" (shadow false first "Bool") fun st =>
      st.aliasTys.get? "A" == some (.set .bool) && st.types.any fun t =>
        match t.kind with
        | .struct [⟨"tag",.int⟩, ⟨"v",.set .bool⟩] => true
        | _ => false
  IO.println "Checked declaration scope for alias cache in both orders"

#eval show IO Unit from do
  for first in [false,true] do
    observe s!"G<Int> before constant = {first}" (shadow true first "Nat") fun st =>
      st.constTys.get? "N" == some .nat
    let .error d := Check.checkModel (shadow true first "Bool") "demo" true
      | throw <| IO.userError "G<Int> made a Bool constant into an Int"
    unless d.span == ⟨449,454⟩ || d.span == ⟨453,454⟩ || d.span == ⟨525,526⟩ do
      throw <| IO.userError s!"unexpected constant failure at {repr d.span}: {d.msg}"
  IO.println "Checked declaration scope for constant cache in both orders"

-- The two aliases are reversed in the caller's substitution. The unused
-- ordinary function forces H<Int> before G<Int, Bool>::make is checked.
private def pickImpl (ordinaryFirst : Bool) : Graph × FnItem :=
  let pick (o : Nat) (n : Int) : FnItem :=
    ⟨false,.fn,ident "pick" (o+14),none,[],ty "Int" (o+24),
      .mk [] (rangeLit n (o+30)) ⟨o+28,o+33⟩,⟨o+11,o+33⟩,[]⟩
  let candidate (x : String) (o : Nat) (f : FnItem) := Item.impl {
    ty := ident "H" (o+5), typeParams := [], traitPath := none, traitArgs := [],
    tyArgs := [ty x (o+7)], items := [f], span := ⟨o,o+35⟩ }
  let expected := pick 460 1
  let call (o : Nat) := Expr.mk (.call (.mk (.genericPath (path "H" o) [ty "Int" (o+4)]
    (some (ident "pick" (o+10)))) ⟨o,o+14⟩) []) ⟨o,o+16⟩
  let make : FnItem := ⟨false,.action,ident "make" 580,none,[],ty "State" 590,
    .mk [] (.mk (.struct (path "State" 600) [] [(ident "x" 608,some (call 611))]
      none) ⟨600,629⟩) ⟨598,631⟩,⟨573,631⟩,[]⟩
  let decls : List Item := [
    .type ⟨ident "X" 345,[],.alias (ty "Bool" 349),⟨340,354⟩⟩,
    .type ⟨ident "Y" 360,[],.alias (ty "Int" 364),⟨355,368⟩⟩,
    .struct ⟨ident "H" 380,[ident "T" 382],[⟨ident "v" 387,ty "T" 390,⟨387,391⟩⟩],[],⟨373,393⟩⟩,
    candidate "X" 410 (pick 410 0), candidate "Y" 460 expected,
    .struct ⟨ident "G" 510,[ident "X" 512,ident "Y" 515],
      [⟨ident "a" 520,ty "X" 523,⟨520,524⟩⟩,⟨ident "b" 526,ty "Y" 529,⟨526,530⟩⟩],[],⟨503,532⟩⟩,
    .impl {
      ty := ident "G" 551, typeParams := [ident "X" 545,ident "Y" 548],
      traitPath := none, traitArgs := [], tyArgs := [ty "X" 553,ty "Y" 556],
      items := [make], span := ⟨540,633⟩ }]
  let warm := Item.fn ⟨false,.fn,ident "warm" 650,none,[],ty "Int" 660,
    .mk [] (call 666) ⟨664,684⟩,⟨647,684⟩,[]⟩
  let initial := ModelEntry.set (ident "init" 232)
    (.mk (.genericPath (path "G" 239) [ty "Int" 243,ty "Bool" 248]
      (some (ident "make" 255))) ⟨239,259⟩) ⟨232,260⟩
  (graph (ty "Int" 45) (some (rangeLit 7 115))
    (if ordinaryFirst then warm :: decls else decls) (initial := initial), expected)

#eval show IO Unit from do
  for ordinaryFirst in [true,false] do
    let (g, expected) := pickImpl ordinaryFirst
    let st ← IO.ofExcept ((Check.checkModel g "demo" true).mapError (·.msg))
    let .ok rs := roots st | throw <| IO.userError "impl selection refused"
    let key := "H<Int>::pick"
    unless rs.initial.key == "G<Int, Bool>::make" &&
        st.monoRes.get? (rs.initial.key,0,611,612) == some (.fn key) &&
        (st.resAt.get? (0,666,667) == some (.fn key)) == ordinaryFirst do
      throw <| IO.userError "expected the specialized caller and the optional ordinary call"
    if let .error issue := scan st then throw <| IO.userError s!"impl scan failed {repr issue}"
    let model ← IO.ofExcept (Pipeline.Surface.Tr.trModel st)
    let ([.int n],false) := TypedTLA.evalActionM model.M.cfg (fun _ => none) model.M.init
      | throw <| IO.userError "expected a single initial integer without errors"
    let some (chosen,u) := st.fnDefs.get? key | throw <| IO.userError "missing H<Int>::pick"
    unless u == 0 && (Cache.Same.eq chosen expected).isSome && n == 1 do
      throw <| IO.userError s!"ordinary first = {ordinaryFirst}, {key} at {chosen.span.lo} gave {n}, expected H<Y> at {expected.span.lo} giving 1"
  IO.println "Checked concrete impl identity and initializer result in both first-use orders"

-- Declaration uniqueness cannot catch a different observation at the same key.
private def acceptsRoots (label : String) (g : Graph) : IO Check.St := do
  let st ← IO.ofExcept ((Check.checkModel g "demo" true).mapError (·.msg))
  unless (roots st).isOk do throw <| IO.userError s!"{label}: original roots refused"
  return st

private def corrupt (label : String) (st : Check.St) : IO Unit := do
  unless Declaration.check st && (checkSpans st).isOk do
    throw <| IO.userError s!"{label}: mutation failed an earlier premise"
  let .error { kind := .limit .siteConflict, detail, .. } := roots st
    | throw <| IO.userError s!"{label}: corrupt cache reached root selection"
  unless detail == "incoherent semantic cache" do
    throw <| IO.userError s!"{label}: wrong refusal {detail}"
  let some ref := Cache.fresh (Cache.source st) | throw <| IO.userError s!"{label}: replay failed"
  let failed := (Cache.inventory.filter (!·.agrees st ref)).map (·.name)
  unless failed == [label] do throw <| IO.userError s!"{label}: wrong cache failed {failed}"

#eval show IO Unit from do
  for first in [true,false] do
    let a ← acceptsRoots "alias" (shadow false first "Bool")
    let n ← acceptsRoots "constant" (shadow true first "Nat")
    let b ← acceptsRoots "bound" (twoMethods first)
    let some info := b.boundNames.get? "N" | throw <| IO.userError "missing N"
    let k ← acceptsRoots "generic instance" (keep first 1)
    let [(origin,.def_ id)] := k.monoTypes | throw <| IO.userError "missing generic instance"
    let some (f,u) := k.fnDefs.get? "keep" | throw <| IO.userError "missing keep"
    let changed := {f with body := .mk [] (rangeLit 9 500) ⟨498,503⟩}
    let z : TypeItem := ⟨ident "Z" 700,[ident "T" 702],.alias (ty "T" 705),default⟩
    let mutations : List (String × Check.St) := [
      ("aliasTys", {a with aliasTys := a.aliasTys.insert "A" (.set .int)}),
      ("constTys", {n with constTys := n.constTys.insert "N" .int}),
      ("boundNames", {b with boundNames := b.boundNames.insert "N" {info with owner := "unrelated"}}),
      ("boundExprs", {b with boundExprs := b.boundExprs.insert "N" (rangeLit 7 612,0,false)}),
      ("monoTypes", {k with monoTypes := [(origin,.int)]}),
      ("monoOrigin", {k with monoOrigin := k.monoOrigin.erase id}),
      ("fnDefs", {k with fnDefs := k.fnDefs.insert "keep" (changed,u)}),
      ("refs", {k with refs := k.refs.insert "keep" ["keep"]}),
      ("callables", {k with callables := k.callables.erase "keep"}),
      ("names", {a with names := a.names.erase "A"}),
      ("consts", {b with consts := b.consts.erase "N"}),
      ("specs", {b with specs := b.specs.insert "Extra" (⟨ident "Extra" 700,[],default⟩,0)}),
      ("genericTypes", {b with genericTypes := b.genericTypes.insert "Z" (z,0)}),
      ("genericStructs", {b with genericStructs := b.genericStructs.erase "G"}),
      ("plainFields", {k with plainFields := k.plainFields.insert (id,"v") (.iface "Other")}),
      ("plainReturns", {k with plainReturns := k.plainReturns.insert "keep" (.iface "Other")}),
      ("stepped", {b with stepped := b.stepped.insert "extra" ["State::next"]}),
      ("ctors", {k with ctors := k.ctors.insert "extra" [(id,0)]}),
      ("atoms", {k with atoms := k.atoms.insert "extra" [(id,0)]}),
      ("genericImpls", {b with genericImpls := b.genericImpls.erase "G"}),
      ("types", {k with types := k.types.modify id fun t => {t with kind := .abstract}}),
      ("typeUnits", {k with typeUnits := k.typeUnits.modify id (·+1)}),
      ("stateTy", {k with stateTy := none}),
      ("derived", {k with derived := [(id,"extra","keep",.int)]}),
      ("constOrder", {b with constOrder := []}),
      ("callableOrder", {b with callableOrder := []})]
    for i in Cache.inventory do
      unless (mutations.map Prod.fst).count i.name == 1 do
        throw <| IO.userError s!"missing independent mutation of {i.name}"
    for (label,bad) in mutations do corrupt label bad
    let shuffled := {a with
      aliasTys := .ofList a.aliasTys.toList.reverse,
      names := .ofList a.names.toList.reverse, fnDefs := .ofList a.fnDefs.toList.reverse}
    unless (roots shuffled).isOk do throw <| IO.userError "cache insertion order changed selection"
  IO.println "Checked fresh cache resolution, mutations and reordered maps"

-- This cache lives in a list. Reversing it preserves lookup, while
-- reversing only the results exchanges two different substitutions.
#eval show IO Unit from do
  let alias := Item.type ⟨ident "Bucket" 401,[ident "T" 408],
    .alias (applied "Set" 413 (ty "T" 417)),⟨396,420⟩⟩
  let ints : FieldDecl := ⟨ident "xs" 440,applied "Bucket" 444 (ty "Int" 451),⟨440,455⟩⟩
  let bools : FieldDecl := ⟨ident "ys" 460,applied "Bucket" 464 (ty "Bool" 471),⟨460,476⟩⟩
  for fields in [[ints,bools],[bools,ints]] do
    let store := Item.struct ⟨ident "Store" 432,[],fields,[],⟨425,478⟩⟩
    let st ← acceptsRoots "generic alias" (graph (ty "Int" 45) (some (rangeLit 1 115)) [alias,store])
    let [(p,u),(q,v)] := st.monoTypes | throw <| IO.userError "expected two generic aliases"
    unless st.monoTypes.lookup ("Bucket",[.int]) == some (.set .int) &&
        st.monoTypes.lookup ("Bucket",[.bool]) == some (.set .bool) &&
        (roots {st with monoTypes := st.monoTypes.reverse}).isOk do
      throw <| IO.userError "generic aliases depended on insertion order"
    corrupt "monoTypes" {st with monoTypes := [(p,v),(q,u)]}
  IO.println "Checked generic alias substitutions in both orders"

-- Inspect the real recording inputs, including the writes made by
-- preceding bodies. No independently initialised checker state is used.
open Pipeline.Surface.Tr.Fragment.Whole.Records in
#eval show IO Unit from do
  let g := withPredicate "invariants" true
  let st ← IO.ofExcept ((Check.checkModel g "demo" true).mapError (·.msg))
  let .ok rs := roots st | throw <| IO.userError "expected selected roots"
  let [test] := rs.tests | throw <| IO.userError "missing predicate"
  let (visits,_) ← IO.ofExcept ((BodyHistory.history g "demo").mapError (·.msg))
  let keys := visits.filterMap fun v => (BodyHistory.blockAt v).map (·.key)
  unless keys == [rs.initial.key,rs.next.key,test.val.key] do
    throw <| IO.userError s!"wrong committed visit order {keys}"
  for p in visits.filterMap BodyHistory.blockAt do
    let expected := if p.key == rs.initial.key then [] else [rs.state]
    unless BodyStmt.rootArguments p.item expected p.sig.params do
      throw <| IO.userError s!"wrong argument list for {p.key}"
    if BodyStmt.rootArguments {p.item with params := [.mk (ident "x" 355) (ty "State" 363)
        ⟨355,368⟩]} expected p.sig.params then
      throw <| IO.userError s!"accepted an extra parameter for {p.key}"
  for key in keys do
    for input in [BodyEntry.Recording.graph g "demo", .fromState] do
      let b ← IO.ofExcept ((BodyEntry.entryAt st key input).mapError (·.msg))
      let recv := key != rs.initial.key
      unless b.record && b.within == some key && b.cur == 0 && b.body.hasSelf == recv &&
          (!recv || (b.body.selfTy == rs.state && typeAt 115 116 .int b)) &&
          (key != test.val.key || typeAt 210 214 rs.state b) &&
          !b.tyAt.contains (0,380,381) do
        throw <| IO.userError s!"wrong recording prefix at {key}"
  let arg := ident "(tuple)" 355
  let named : FnItem := ⟨false,.fn,ident "test" 350,none,
    [.mk arg (ty "State" 363) ⟨355,368⟩],ty "Bool" 373,
    .mk [] (.mk (.bool true) ⟨380,384⟩) ⟨378,386⟩,⟨347,386⟩,[]⟩
  let fixture := fun f => graph (ty "Int" 45) (some (.mk (.int 1) ⟨115,116⟩))
    (predicate := some f) (namedNext := true)
  let n := fixture named
  let ns ← IO.ofExcept ((Check.checkModel n "demo" true).mapError (·.msg))
  let .ok namedRoots := roots ns | throw <| IO.userError "named roots rejected"
  let [namedTest] := namedRoots.tests | throw <| IO.userError "missing named predicate"
  let (namedVisits,_) ← IO.ofExcept ((BodyHistory.history n "demo").mapError (·.msg))
  let blocks := namedVisits.filterMap BodyHistory.blockAt
  let some next := blocks.find? (·.key == namedRoots.next.key)
    | throw <| IO.userError "missing receiver-free next action"
  unless next.item.selfParam.isNone && next.sig.action &&
      BodyStmt.rootArguments next.item [namedRoots.state] next.sig.params do
    throw <| IO.userError "named next action lost its state parameter"
  let some namedBlock := blocks.find? (·.key == namedTest.val.key)
    | throw <| IO.userError "missing named visit"
  let some (.fn args .bool) := ns.callables.get? namedTest.val.key
    | throw <| IO.userError "wrong selected predicate signature"
  let agrees := BodyStmt.rootArguments namedBlock.item args
  unless args == [namedRoots.state] && agrees namedBlock.sig.params do
    throw <| IO.userError "named predicate lost its checked state argument"
  if agrees [] || agrees [.bool] || agrees (args ++ args) then
    throw <| IO.userError "named predicate accepted a missing, mistyped or extra argument"
  if BodyStmt.rootArguments {namedBlock.item with params := []} args args ||
      BodyStmt.rootArguments {namedBlock.item with selfParam := some ⟨.move,355,359⟩} args args then
    throw <| IO.userError "named predicate accepted a missing parameter or an extra receiver"
  let nb ← IO.ofExcept ((BodyEntry.entryAt ns namedTest.val.key (.graph n "demo")).mapError (·.msg))
  let [[("(tuple)",actual,_)]] := nb.body.scopes
    | throw <| IO.userError "lost a source parameter named like a tuple slot"
  unless !nb.body.hasSelf && some actual == ns.stateTy do
    throw <| IO.userError "named parameter became a receiver"
  let mono := specialized (.mk (.int 1) ⟨452,453⟩)
  let ms ← IO.ofExcept ((Check.checkModel mono "demo" true).mapError (·.msg))
  let mb ← IO.ofExcept ((BodyEntry.entryAt ms "G<Int>::make" (.graph mono "demo")).mapError (·.msg))
  unless mb.inMono && mb.within == some "G<Int>::make" && mb.tySubst.lookup "T" == some .int &&
      !mb.monoTy.contains ("G<Int>::make",0,452,453) &&
      ms.monoTy.get? ("G<Int>::make",0,452,453) == some .int do
    throw <| IO.userError "wrong instance recording state"
  let bad := fixture { named with body := .mk [] (ref "missing" 380) ⟨378,390⟩ }
  let .error err := Check.checkModel bad "demo" true
    | throw <| IO.userError "unresolved name in later callable accepted"
  let source ← IO.ofExcept ((BodyHistory.resolve bad "demo").mapError (·.msg))
  let .error replay := BodyEntry.entryAt source rs.initial.key
    | throw <| IO.userError "accepted an early entry before a failed body"
  unless replay.span == err.span && replay.msg == err.msg do
    throw <| IO.userError s!"wrong failure from replay {replay.msg}"
  IO.println "Checked committed entries, named parameters and queued instances"

-- Annotation replay must agree with the checked binding both at a selected
-- generic root and when that same body is reached through a bound call.
private def annotationGraph (outer : String) (direct : Bool)
    (rhs : Expr := .mk (.bool true) ⟨449,453⟩) (arg := "Bool") : Graph :=
  let alias := Item.type ⟨ident "T" 375, [], .alias (ty outer 379), ⟨370,385⟩⟩
  let head := Stmt.let_ (.mk (.path (path "a" 442)) ⟨442,443⟩) (some (ty "T" 445))
    rhs ⟨438,460⟩
  let make : FnItem := ⟨false, .action, ident "make" 420, none, [], ty "State" 430,
    .mk [head] (.mk (.struct (path "State" 460) [] [(ident "x" 469, some (.mk (.int 1) ⟨472,473⟩))]
      none) ⟨460,475⟩) ⟨437,477⟩, ⟨413,477⟩, []⟩
  let setting := ModelEntry.set (ident "init" 232)
    (.mk (.genericPath (path "G" 240) [ty arg 244] (some (ident "make" 251))) ⟨240,255⟩) ⟨232,256⟩
  let fn := Expr.mk (.genericPath (path "G" 113) [ty arg 117] (some (ident "make" 124))) ⟨113,128⟩
  let call := Stmt.let_ (.mk (.path (path "v" 106)) ⟨106,107⟩) none
    (.mk (.call fn []) ⟨113,130⟩) ⟨102,131⟩
  let body : Block := .mk [call] (ref "v" 134) ⟨99,174⟩
  graph (ty "Int" 45) (some (.mk (.int 1) ⟨115,116⟩)) [
    .struct ⟨ident "G" 350,[ident "T" 352],[⟨ident "a" 357,ty "T" 360,⟨357,361⟩⟩],[],⟨343,363⟩⟩,
    alias,
    .impl { ty := ident "G" 400, typeParams := [ident "T" 397], traitPath := none, traitArgs := [],
            tyArgs := [ty "T" 402], span := ⟨392,480⟩, items := [make] }]
    (initBody := if direct then none else some body)
    (initial := if direct then setting else entry "init" 232)

open Pipeline.Surface.Tr.Fragment.Whole.Records in
#eval show IO Unit from do
  let mut missed := []
  for direct in [true, false] do
    for outer in ["Bool", "Nat"] do
      let g := annotationGraph outer direct
      let st ← IO.ofExcept ((Check.checkModel g "demo" true).mapError (·.msg))
      let .ok rs := roots st | throw <| IO.userError "generic annotation failed selection"
      let r := rs.initial
      let start ← IO.ofExcept ((BodyEntry.entryAt st "G<Bool>::make" (.graph g "demo")).mapError (·.msg))
      unless r.key == (if direct then "G<Bool>::make" else "State::init") &&
          start.record && start.tySubst.lookup "T" == some .bool do
        throw <| IO.userError "wrong generic annotation entry"
      let (_, layout) ← IO.ofExcept (Pipeline.Surface.Tr.stateOf st)
      let step := Pipeline.Surface.Tr.stepActOf st layout (r.fn, r.unit, r.key) (fun _ => none) false
      match outer, scan st, step with
      | "Bool", .ok (), .ok _ => pure ()
      | "Nat", .error ⟨.limit .annotationScope, 0, "G<Bool>::make", ⟨445,446⟩, _⟩,
          .error "translator: an expression has the wrong type" => pure ()
      | "Nat", .ok (), .error "translator: an expression has the wrong type" =>
        missed := r.key :: missed
      | _, _, _ => throw <| IO.userError s!"unexpected annotation outcome for {r.key}, T = {outer}"
  unless missed.isEmpty do
    throw <| IO.userError s!"scan accepted wrong-type Nat replay from {missed.reverse}"
  -- Both step forms would report NatChoice if the scanner inspected
  -- the replayed type before checking it against the source.
  let draw := Expr.mk (.call (ref "one_of" 447)
    [.mk none (.mk (.set [.mk (.bool true) ⟨455,456⟩]) ⟨454,457⟩)]) ⟨447,458⟩
  let init : Path := ⟨[ident "State" 447, ident "init" 454], ⟨447,458⟩⟩
  let bound := Expr.mk (.call (.mk (.path init) init.span) []) ⟨447,460⟩
  -- Int and Nat have the same target layout but distinct source types.
  for (arg,e) in [("Bool",draw), ("State",bound), ("Int",Expr.mk (.int 1) ⟨449,450⟩)] do
    let result ← IO.ofExcept ((scanModel (annotationGraph "Nat" true e arg) "demo").mapError (·.msg))
    let .error ⟨.limit .annotationScope, 0, key, ⟨445,446⟩, _⟩ := result
      | throw <| IO.userError s!"expected annotation disagreement before Nat handling for {arg}"
    unless key == s!"G<{arg}>::make" do throw <| IO.userError s!"wrong annotation owner {key}"
  -- A static initializer has an impl owner even without a receiver.
  let state := Expr.mk (.struct (path "State" 115) []
    [(ident "x" 124, some (.mk (.int 1) ⟨127,128⟩))] none) ⟨115,130⟩
  let bind := Stmt.let_ (.mk (.path (path "s" 104)) ⟨104,105⟩) (some (ty "Self" 107)) state ⟨100,131⟩
  let g := graph (ty "Int" 45) none (initBody := some (.mk [bind] (ref "s" 132) ⟨99,134⟩))
  let st ← IO.ofExcept ((Check.checkModel g "demo" true).mapError (·.msg))
  let .ok () := scan st | throw <| IO.userError "lost bare struct Self recovery"
  let _ ← IO.ofExcept (Pipeline.Surface.Tr.trModel st)
  IO.println "Checked annotation scope at generic roots and bound calls"

-- The final comparison gets 994 - count units in the first unannotated
-- let of a predicate. Check the nominal types before inspecting the layout.
private def recordComparison (op : BinaryOp) (field : String) (count : Nat)
    (lhs rhs : Expr) (expected : Option Span) : IO Unit := do
  let label := s!"State({field}), {repr op}, {994-count} fuel"
  let heads := (List.range count).map fun i =>
    let p := 410 + 6*i
    Expr.mk (.bool true) ⟨p,p+4⟩
  let eq := Expr.mk (.binary op lhs rhs) ⟨6400,6422⟩
  let seq := Expr.mk (.seq (heads ++ [eq])) ⟨409,6423⟩
  let bind := Stmt.let_ (.mk (.path (path "xs" 400)) ⟨400,402⟩) none seq ⟨396,6424⟩
  let pred := testPredicate (.mk [bind] (.mk (.bool true) ⟨6426,6430⟩) ⟨378,6432⟩)
  let init := if field == "u8" then Expr.mk (.bitVec "1u8") ⟨115,118⟩ else .mk (.int 1) ⟨115,116⟩
  let g := graph (ty field 45) (some init) (predicate := some { pred with span := ⟨347,6432⟩ })
  let st ← IO.ofExcept ((Check.checkModel g "demo" true).mapError (·.msg))
  let .ok rs := roots st | throw <| IO.userError s!"{label} failed selection"
  let [r] := rs.tests | throw <| IO.userError s!"{label} missing predicate"
  let right := if op == .in_ then Check.Ty.set rs.state else rs.state
  unless r.val.key == "State::test" && !Check.isBv rs.state &&
      typeAt lhs.sp.lo lhs.sp.hi rs.state st && typeAt rhs.sp.lo rhs.sp.hi right st do
    throw <| IO.userError s!"{label} lost the recorded State operands"
  let report := scan st
  let translated := Pipeline.Surface.Tr.trModel st
  let err := match translated with | .ok _ => none | .error msg => some msg
  unless err == expected.map (fun _ => Pipeline.Surface.Tr.exhausted) do
    throw <| IO.userError s!"{label} unexpected translation result {repr err}"
  match report, expected with
  | .ok (), none => pure ()
  | .error ⟨.limit .bodyFuel, 0, "State::test", sp, _⟩, some target =>
    unless sp == target do throw <| IO.userError s!"{label} wrong fuel site {repr sp}"
  | .ok (), some _ => throw <| IO.userError s!"{label} scan accepted, translation exhausted"
  | .error issue, _ => throw <| IO.userError s!"{label} unexpected limit {repr issue}"

private def recordEquality (op : BinaryOp) (field : String) (count : Nat) : IO Unit :=
  let last := Expr.mk (.bool true) ⟨6407,6411⟩
  let pair := Expr.mk (.tuple [.mk .selfValue ⟨6401,6405⟩, last]) ⟨6400,6412⟩
  let lhs := Expr.mk (.component pair 0 ⟨6413,6414⟩) ⟨6400,6414⟩
  let rhs := Expr.mk .selfValue ⟨6418,6422⟩
  recordComparison op field count lhs rhs (if field == "u8" && count == 986 then some last.sp else none)

#eval show IO Unit from do
  recordEquality .eq "Int" 986
  recordEquality .eq "u8" 985
  recordEquality .eq "u8" 986
  IO.println "Checked record equality at eight and nine fuel"

#eval show IO Unit from do
  recordEquality .ne "Int" 986
  recordEquality .ne "u8" 985
  recordEquality .ne "u8" 986
  IO.println "Checked record inequality at eight and nine fuel"

#eval show IO Unit from do
  let lhs := Expr.mk .selfValue ⟨6400,6404⟩
  let item := Expr.mk .selfValue ⟨6409,6413⟩
  let rhs := Expr.mk (.set [item]) ⟨6408,6414⟩
  recordComparison .in_ "u8" 988 lhs rhs none
  recordComparison .in_ "u8" 989 lhs rhs (some item.sp)
  IO.println "Checked record membership at five and six fuel"

#eval show IO Unit from do
  let lhs := Expr.mk .selfValue ⟨6400,6404⟩
  let rhs := Expr.mk (.set []) ⟨6408,6410⟩
  recordComparison .in_ "u8" 989 lhs rhs none
  recordComparison .in_ "u8" 990 lhs rhs (some rhs.sp)
  IO.println "Checked empty record set membership at four and five fuel"

-- Reach the record update after both kinds of guard. Changing just the
-- Boolean pattern switches which source state can take the step.
#eval show IO Unit from do
  let field (i : Nat) := Expr.mk (.field (.mk .selfValue ⟨i,i+4⟩) (ident "x" (i+5))) ⟨i,i+6⟩
  let below (i : Nat) (n : Int) := Expr.mk (.binary .lt (field i) (rangeLit n (i+9))) ⟨i,i+10⟩
  let pred := testPredicate (.mk [] (below 385 3) ⟨378,397⟩)
  let plus := Expr.mk (.binary .add (field 562) (rangeLit 1 571)) ⟨562,572⟩
  let update := Expr.mk (.struct (path "State" 551) [] [(ident "x" 559,some plus)]
    (some (.mk .selfValue ⟨576,580⟩))) ⟨551,582⟩
  for pat in [true,false] do
    let next := Block.mk [.require (below 509 3) ⟨501,520⟩,
      .requireLet (.mk (.bool pat) ⟨533,538⟩) (below 540 2) ⟨521,551⟩] update ⟨500,583⟩
    let g := graph (ty "Int" 45) (some (rangeLit 1 115)) (predicate := some pred) (nextBody := some next)
    let st ← IO.ofExcept ((Check.checkModel g "demo" true).mapError (·.msg))
    let .ok rs := roots st | throw <| IO.userError "guarded update failed selection"
    unless rs.tests.map (·.val.key) == ["State::test"] && typeAt 562 568 .int st &&
        typeAt 551 582 rs.state st do
      throw <| IO.userError "missing predicate or record update observations"
    if let .error problem := scan st then throw <| IO.userError s!"guarded update {repr problem}"
    let model ← IO.ofExcept (Pipeline.Surface.Tr.trModel st)
    let [inv] := model.M.invs | throw <| IO.userError "expected the checked predicate"
    let ([.int 1],false) := TypedTLA.evalActionM model.M.cfg (fun _ => none) model.M.init
      | throw <| IO.userError "wrong initial field"
    for i in [1,2,3] do
      let env := TypedTLA.ValEnv.extend (fun _ => none) "self" (.int i)
      let .ok (.bool holds) := TypedTLA.evalM model.M.cfg .empty env inv
        | throw <| IO.userError "predicate evaluation failed"
      let step := TypedTLA.evalActionM model.M.cfg env model.M.next
      let enabled := i < 3 && (pat == (i < 2))
      unless holds == (i < 3) && step == (if enabled then [.int (i+1)] else [], false) do
        throw <| IO.userError s!"pattern {pat}, x = {i}, predicate {holds}, step {repr step}"
  IO.println "Checked both guard outcomes before a record update"

-- Ident.text can itself contain "::". Re-parsing a string would erase the
-- distinction between the two checked graphs in ICR #4.
private def leafPath (x : String) (o : Nat) : Path :=
  ⟨[ident "leaf" o, ident x (o+6)],⟨o,o+7⟩⟩

private def useLeaf : Item :=
  let leaf := ident "leaf" 401
  .use ⟨⟨[],leaf,leaf.span⟩,none,.path,[],⟨397,406⟩⟩

private def withLeaf (g : Graph) (extra : List Item := [])
    (second : CtorDecl := ⟨ident "B" 13,.none,⟨13,14⟩⟩) : Graph :=
  let variant := Item.type ⟨ident "V" 5, [], .variant [
    ⟨ident "A" 9,.none,⟨9,10⟩⟩,second],⟨0,second.span.hi⟩⟩
  { g with files := g.files ++ [⟨"leaf.spock",some "leaf",⟨variant :: extra⟩⟩] }

private def endpointCtorGraph (other : String) (p : Path) (bare : Bool) : Graph :=
  let tag := Item.type ⟨ident "Tag" 2, [], .variant [
    ⟨ident "leaf::A" 9,.none,⟨9,16⟩⟩],⟨0,17⟩⟩
  let pat := Pattern.mk (if bare then .path p else .positional p []) ⟨520,if bare then 527 else 529⟩
  let arm := Arm.mk pat (.mk (.int 2) ⟨533,534⟩) ⟨520,534⟩
  let hi := Expr.mk (.match_ (ref "leaf::A" 510) [arm]) ⟨504,536⟩
  let field := TypeExpr.mk (.range (.mk (.int 0) ⟨500,501⟩) hi true) ⟨500,536⟩
  let g := graph field (some (.mk (.int 1) ⟨115,116⟩)) [useLeaf,tag]
  let v := Item.type ⟨ident "V" 5, [], .variant [
    ⟨ident other 9,.none,⟨9,10⟩⟩],⟨0,11⟩⟩
  { g with files := g.files ++ [⟨"leaf.spock",some "leaf",⟨[v]⟩⟩] }

-- Check the original constructor index even when replay loses the global singleton.
open Pipeline.Surface.Tr in
private def checkEndpointCtor (other : String) (joined bare : Bool) : IO Unit := do
  let p := if joined then path "leaf::A" 520 else leafPath "A" 520
  let g := endpointCtorGraph other p bare
  let st ← IO.ofExcept ((Check.checkModel g "demo" true).mapError (·.msg))
  let .ok rs := roots st | throw <| IO.userError "endpoint constructor selection failed"
  let some (.action [] t) := st.callables.get? rs.initial.key
    | throw <| IO.userError "wrong endpoint initial signature"
  let some (.action [u] v) := st.callables.get? rs.next.key
    | throw <| IO.userError "wrong endpoint next signature"
  let (state,S) ← IO.ofExcept (stateOf st)
  let owners := if other == "A" then [(0,0),(2,0)] else [(0,0)]
  unless st.patternRoles.get? (none,0,520,if bare then 527 else 529) ==
      some (.def_ 0,.ctor (.def_ 0) 0) && st.ctors.get? "leaf::A" == some owners &&
      st.resAt.get? (0,510,517) == some (.ctor (.def_ 0) 0) &&
      st.tyAt.get? (0,510,517) == some (.def_ 0) && state == .def_ 1 && rs.state == state &&
      rs.initial.key == "State::init" && rs.next.key == "State::next" && rs.tests.isEmpty &&
      t == state && u == state && v == state && st.effects.isEmpty && st.opaqueTys.isEmpty &&
      st.wantAt.isEmpty && st.monoWant.isEmpty do
    throw <| IO.userError "unexpected endpoint recording or action frame"
  let .ok () := scanRoot st true rs.initial | throw <| IO.userError "endpoint init failed"
  let .ok () := scanRoot st true rs.next | throw <| IO.userError "endpoint next failed"
  let drift := other == "A" && !joined
  match scan st with
  | .error ⟨.limit .patternReplay,0,"",⟨520,hi⟩,_⟩ =>
    unless drift && hi == (if bare then 527 else 529) do
      throw <| IO.userError "wrong constructor replay site"
  | .ok () => if drift then throw <| IO.userError "lost constructor disagreement"
  | .error e => throw <| IO.userError s!"unexpected endpoint failure {repr e}"
  match typeOkOf st state S rs.initial.unit, trModel st with
  | .error "translator: pattern: unknown constructor", .error "translator: pattern: unknown constructor" =>
    unless drift do throw <| IO.userError "stable endpoint lost constructor"
  | .ok (some _), .ok _ => if drift then throw <| IO.userError "constructor drift disappeared"
  | _, _ => throw <| IO.userError "unexpected endpoint translation result"
  if drift then
    -- Change only the global candidates. Leave the final nominal types in place.
    let prior := { st with ctors := st.ctors.insert "leaf::A" [(0,0)] }
    let .ok (some (.def_ 0,0),_) := (Check.resolveCtor p (some (.def_ 0))).run { prior with cur := 0 }
      | throw <| IO.userError "earlier singleton did not resolve to Tag"
    let .error _ := (Check.resolveCtor p (some (.def_ 0))).run { st with cur := 0 }
      | throw <| IO.userError "final constructor key should be ambiguous"
    -- Mutating a declaration also invalidates cache coherence. Isolate the
    -- bound scan here, using the unmodified selection from above.
    let .ok () := bounds boundVisit (stateScope prior rs.initial.unit) rs.initial.site 400 rs.state
      | throw <| IO.userError "restoring the singleton did not restore the bound scan"
    let _ ← IO.ofExcept (trModel prior)

#eval show IO Unit from do
  for bare in [true,false] do
    for (other,joined) in [("B",false),("A",true),("A",false)] do
      checkEndpointCtor other joined bare
  IO.println "Checked endpoint constructor replay in both pattern forms"

-- A bound can see an empty reservation while a later declaration fills it.
private inductive LiteralCase where
  | forward | early | supplied | empty | spread
  deriving BEq, Repr

open Pipeline.Surface.Tr in
private def checkEndpointLiteral (test : LiteralCase) : IO Unit := do
  let early := test == .early || test == .supplied
  let decl := Item.struct ⟨ident "Later" 610, [],
    if test == .empty then [] else [⟨ident "y" 620,ty "Int" 623,⟨620,626⟩⟩], [],⟨603,628⟩⟩
  let supplied := [(ident "y" 518,some (Expr.mk (.int 1) ⟨521,522⟩))]
  let lit := Expr.mk (.struct (path "Later" 510) [] (if test == .supplied then supplied else [])
    (if test == .spread then some (ref "K" 520) else none)) ⟨510,524⟩
  let pair := Expr.mk (.tuple [lit,.mk (.int 2) ⟨526,527⟩]) ⟨509,528⟩
  let hi := Expr.mk (.component pair 1 ⟨529,530⟩) ⟨509,530⟩
  let field := TypeExpr.mk (.range (.mk (.int 0) ⟨500,501⟩) hi true) ⟨500,530⟩
  let k := Item.const ⟨ident "K" 650,ty "Later" 653,
    some (.mk (.struct (path "Later" 665) [] [(ident "y" 674,some (.mk (.int 0) ⟨677,678⟩))]
      none) ⟨665,680⟩),⟨644,681⟩⟩
  let g := graph field (some (.mk (.int 1) ⟨115,116⟩))
    (if test == .spread then [k] else if early then [decl] else [])
  let g := if early then g else { g with files := g.files.map fun f =>
    { f with ast := ⟨f.ast.items ++ [decl]⟩ } }
  let checked := Check.checkModel g "demo" true
  if test == .early then
    let .error err := checked | throw <| IO.userError "completed row accepted absent y"
    unless err.span == lit.sp && err.msg.startsWith "Later needs field y" do
      throw <| IO.userError s!"unexpected rejection {repr err.span} {err.msg}"
    return
  let st ← IO.ofExcept (checked.mapError (·.msg))
  let .ok rs := roots st | throw <| IO.userError s!"literal selection failed {repr test}"
  let (state,S) ← IO.ofExcept (stateOf st)
  let id : Nat := if early then 0 else 1
  let some ⟨"Later",.struct fs⟩ := (st.types[id]? : Option Check.TypeDef) | throw <| IO.userError "lost Later row"
  let some (.action [] init) := st.callables.get? rs.initial.key | throw <| IO.userError "lost init"
  let some (.action [next] out) := st.callables.get? rs.next.key | throw <| IO.userError "lost next"
  let key := (Check.boundId st (hi,0,false)).key
  let some (stored,0,false) := st.boundExprs.get? key | throw <| IO.userError "lost upper endpoint"
  unless stored.sp == hi.sp && st.boundOwner key == "" && state == .def_ (if early then 1 else 0) &&
      fs.map (·.name) == (if test == .empty then [] else ["y"]) &&
      st.tyAt.get? (0,510,524) == some (.def_ id) && st.tyAt.get? (0,509,530) == some .int &&
      st.effects.isEmpty && st.opaqueTys.isEmpty && st.wantAt.isEmpty && st.monoWant.isEmpty &&
      rs.tests.isEmpty && rs.initial.key == "State::init" && rs.next.key == "State::next" &&
      rs.state == state && init == state && next == state && out == state do
    throw <| IO.userError s!"unexpected literal recording {repr test}"
  let .ok () := scanRoot st true rs.initial | throw <| IO.userError "initializer scan failed"
  let .ok () := scanRoot st true rs.next | throw <| IO.userError "successor scan failed"
  match scan st with
  | .error ⟨.limit .literalFields,0,"",⟨510,524⟩,"y"⟩ =>
    unless test == .forward do throw <| IO.userError s!"unexpected missing y {repr test}"
  | .error e => throw <| IO.userError s!"literal scan {repr test}: {repr e}"
  | .ok () =>
    if test == .forward then throw <| IO.userError "forward literal missing y passed scanning"
  match typeOkOf st state S rs.initial.unit, trModel st with
  | .error "translator: no value for the field y", .error "translator: no value for the field y" =>
    unless test == .forward do throw <| IO.userError s!"lost valid field {repr test}"
  | .ok (some _), .ok _ =>
    if test == .forward then throw <| IO.userError "missing field discrepancy disappeared"
  | _, _ => throw <| IO.userError s!"unexpected literal translation {repr test}"

#eval show IO Unit from do
  for test in [.forward,.early,.supplied,.empty,.spread] do checkEndpointLiteral test
  IO.println "Checked range endpoint literals across record reservation and completion"

private def forwardEndpointGraph (binder : String) (early : Bool) (unused := false) : Graph :=
  let tag := Item.type ⟨ident "Tag" 2, [], .variant [
    ⟨ident "A" 9,.none,⟨9,10⟩⟩,⟨ident "B" 13,.none,⟨13,14⟩⟩],⟨0,17⟩⟩
  let k := Item.const ⟨ident "K" 460, ty "Tag" 470, some (ref "B" 490), ⟨450,505⟩⟩
  let p := path binder 520
  let cond := Expr.mk (.binary .eq (ref binder 540) (ref binder 545)) ⟨540,546⟩
  let tail := Expr.mk (.if_ cond (.mk [] (.mk (.int 2) ⟨550,551⟩) ⟨549,552⟩)
    (some (.mk (.int 1) ⟨560,561⟩))) ⟨537,561⟩
  let tail := if unused then Expr.mk (.int 2) ⟨550,551⟩ else tail
  let arm := Arm.mk (.mk (.path p) ⟨520,521⟩) tail ⟨520,561⟩
  let hi := Expr.mk (.match_ (ref "K" 510) [arm]) ⟨504,565⟩
  let field := TypeExpr.mk (.range (.mk (.int 0) ⟨500,501⟩) hi true) ⟨500,565⟩
  let g := graph field (some (.mk (.int 1) ⟨115,116⟩)) (if early then [k,tag] else [k])
  if early then g else { g with files := g.files.map fun f => { f with ast := ⟨f.ast.items ++ [tag]⟩ } }

open Pipeline.Surface.Tr in
private def checkForwardEndpoint (binder : String) (unused := false) : IO Unit := do
  let g := forwardEndpointGraph binder false unused
  let st ← IO.ofExcept ((Check.checkModel g "demo" true).mapError (·.msg))
  let .ok rs := roots st | throw <| IO.userError "forward endpoint selection failed"
  match scan st with
  | .error ⟨.limit .patternReplay,0,"",⟨520,521⟩,_⟩ =>
    unless binder == "A" do throw <| IO.userError "stable binder refused"
  | .ok () => if binder == "A" then throw <| IO.userError "binder reinterpreted as constructor"
  | .error e => throw <| IO.userError s!"unexpected forward endpoint failure {repr e}"
  let (state,S) ← IO.ofExcept (stateOf st)
  let read := if unused then none else some (Check.Res.local_ binder)
  unless st.patternRoles.get? (none,0,520,521) == some (.def_ 1,.binding) &&
      st.resAt.get? (0,540,541) == read && st.resAt.get? (0,545,546) == read &&
      st.tyAt.get? (0,510,511) == some (.def_ 1) && st.ctors.get? "A" == some [(1,0)] &&
      st.effects.isEmpty && st.opaqueTys.isEmpty && st.wantAt.isEmpty && st.monoWant.isEmpty do
    throw <| IO.userError "lost forward endpoint binder or completed variant"
  match typeOkOf st state S rs.initial.unit, trModel st with
  | .error "translator: no local A", .error "translator: no local A" =>
    unless binder == "A" && !unused do throw <| IO.userError "unrelated binder disappeared"
  | .ok (some _), .ok _ => unless binder == "y" || unused do throw <| IO.userError "lost forward drift"
  | _, _ => throw <| IO.userError "unexpected forward endpoint translation result"

#eval show IO Unit from do
  checkForwardEndpoint "y"
  checkForwardEndpoint "A"
  checkForwardEndpoint "A" true
  let .error e := Check.checkModel (forwardEndpointGraph "A" true) "demo" true
    | throw <| IO.userError "early variant failed to distinguish a constructor from a binder"
  unless e.msg.contains "doesn't cover `B`" do throw <| IO.userError e.msg
  IO.println "Checked endpoint binder replay with used and unused locals"

-- A tuple binder precedes the generic constructor. Its first field binds
-- by shorthand, the second forces an alias in the imported unit. The
-- following let allocates a second, unrelated instance.
private def wrapPath : Path :=
  ⟨[ident "leaf" 17013,ident "Box" 17019,ident "Wrap" 17024],⟨17013,17028⟩⟩

private def aliasPath : Path :=
  ⟨[ident "leaf" 17038,ident "Alias" 17044,ident "A" 17051],⟨17038,17052⟩⟩

private def orderedGraph : Graph :=
  let alias := Item.type ⟨ident "Alias" 21, [], .alias (ty "V" 30), ⟨16,31⟩⟩
  let box := Item.type ⟨ident "Box" 40,[ident "T" 44],.variant [
    ⟨ident "Empty" 47,.none,⟨47,52⟩⟩,
    ⟨ident "Wrap" 55,.named [⟨ident "y" 62,ty "Bool" 65,⟨62,69⟩⟩,
      ⟨ident "z" 71,ty "T" 74,⟨71,75⟩⟩],⟨55,77⟩⟩],⟨34,78⟩⟩
  let boxTy (n : Nat) (arg : TypeExpr) := TypeExpr.mk
    (.path ⟨[ident "leaf" n,ident "Box" (n+6)],⟨n,n+9⟩⟩ [arg]) ⟨n,arg.sp.hi+1⟩
  let ann := boxTy 521 (.mk (.path (leafPath "V" 532) []) ⟨532,539⟩)
  let named := Pattern.mk (.named wrapPath [(ident "y" 17031,none),
    (ident "z" 17034,some (.mk (.path aliasPath) aliasPath.span))] false) ⟨17013,17054⟩
  let pat := Pattern.mk (.tuple [.mk (.path (path "a" 17010)) ⟨17010,17011⟩,named]) ⟨17009,17055⟩
  let arg := Expr.mk (.tuple [.mk (.bool true) ⟨17060,17064⟩,ref "x" 17066]) ⟨17059,17068⟩
  let last := Stmt.let_ (.mk (.path (path "later" 17076)) ⟨17076,17081⟩)
    (some (boxTy 17083 (ty "Bool" 17093))) (ref "Empty" 17104) ⟨17072,17110⟩
  withLeaf (guardedNext 0 ann [.requireLet pat arg ⟨17002,17069⟩,last] (decls := [useLeaf])
    (initial := ref "Empty" 550)) [alias,box]

open Pipeline.Surface.Tr Pipeline.Surface.Tr.Fragment.Whole.Records in
private theorem checkedSecond {g : Graph} {st start entered b u z : Check.St}
    {rs : RequestRoots st} {head p e sp xs tail blockSpan v pat}
    (hc : Check.checkModel g "demo" true = .ok st) (selected : roots st = .ok rs)
    (sig : st.callables.get? rs.next.key = some (.action [rs.state] rs.state))
    (body : rs.next.fn.body = .mk (head :: .requireLet p e sp :: xs) tail blockSpan)
    (entry : entryAt st rs.next.key = .ok start)
    (enter : Check.enter.run start = .ok ((),entered))
    (prev : (Check.stepStmtAt (checkDepth-1) head).run entered = .ok ((),b))
    (expr : (Check.exprAt (checkDepth-2) e none).run b = .ok (v,u))
    (checked : (Check.patternAt (checkDepth-2) p v.ty none).run u = .ok (pat,z)) :
    BodyStmt.Guard.Prefixes (Cx.forCall st rs.next.unit rs.next.key rs.next.fn.name.text)
      (checkDepth-2) u p v.ty := by
  let a := Cx.forCall st rs.next.unit rs.next.key rs.next.fn.name.text
  have request : BodyEntry.Requested rs true rs.next (a.bindState rs.next.fn) :=
    Or.inr ⟨rfl,sig,rfl⟩
  obtain ⟨w⟩ := BodyHistory.checkedHistory hc
  obtain ⟨s,_,replay,_⟩ := BodyStmt.selectedEntries hc selected request
  obtain ⟨_,q,pos,act,item,beg⟩ := BodyStmt.actionEntry w selected replay
  rw [← item] at body
  obtain ⟨r,_,commit,cur,_,_,_,enter',_⟩ := replay.block
  have same := Except.ok.inj (entry.symm.trans commit.atEntry)
  subst r
  have eq := (Prod.mk.inj (Except.ok.inj (enter.symm.trans enter'))).2
  subst s
  have unit : a.unit = q.start.cur := by
    have s₁ : entered.cur = start.cur := by cases enter; rfl
    have s₂ : entered.cur = q.start.cur := by cases beg; rfl
    exact cur.symm.trans (s₁.symm.trans s₂)
  exact (BodyHistory.committedConstructorTables (a := a) w selected pos act
    body beg (.next .here prev) expr checked rfl unit).2.2

run_elab
  for ax in ← Lean.collectAxioms ``checkedSecond do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "checkedSecond depends on {ax}"

open Pipeline.Surface.Tr Pipeline.Surface.Tr.Fragment.Whole.Records in
private structure GuardRun where
  final : Check.St
  home : Nat
  key : String
  name : String
  before : Check.St
  after : Check.St
  pat : Pattern
  checkedType : Check.Ty
  prefixes : BodyStmt.Guard.Prefixes (Cx.forCall final home key name)
    (checkDepth-2) before pat checkedType

open Pipeline.Surface.Tr Pipeline.Surface.Tr.Fragment.Whole.Records in
private def checkOrdered (g : Graph) : Except String GuardRun :=
  match hc : Check.checkModel g "demo" true with
  | .error d => .error d.msg
  | .ok st =>
    match selected : roots st with
    | .error issue => .error s!"selection {repr issue}"
    | .ok rs => do
      let .ok () := scan st | throw "ordered guard did not scan"
      match sig : st.callables.get? rs.next.key with
      | some (.action [t] r) =>
        if same : (t == rs.state && r == rs.state) = true then
          have eq := Bool.and_eq_true_iff.mp same
          match body : rs.next.fn.body, entry : entryAt st rs.next.key with
          | .mk (head :: .requireLet p e sp :: xs) tail site, .ok start =>
            match enter : Check.enter.run start with
            | .ok ((),before) =>
              match prev : (Check.stepStmtAt (checkDepth-1) head).run before with
              | .ok ((),b) =>
                match expr : (Check.exprAt (checkDepth-2) e none).run b with
                | .ok (v,u) =>
                  match checked : (Check.patternAt (checkDepth-2) p v.ty none).run u with
                  | .ok (_,z) =>
                    have probes := checkedSecond hc selected (by rw [sig,beq_iff_eq.mp eq.1,beq_iff_eq.mp eq.2])
                      body entry enter prev expr checked
                    return ⟨st,rs.next.unit,rs.next.key,rs.next.fn.name.text,u,z,p,v.ty,probes⟩
                  | .error d => throw d.msg
                | .error d => throw d.msg
              | .error d => throw d.msg
            | .error d => throw d.msg
          | _, _ => throw "expected a committed guard after the binding"
        else throw "wrong state type"
      | _ => throw "expected a self action"

open Pipeline.Surface.Tr in
#eval show IO Unit from do
  let run ← IO.ofExcept (checkOrdered orderedGraph)
  let st := run.final
  let lookup (s : Check.St) (t : Check.Ty) (p : Path) :=
    ((Cx.forCall s run.home run.key run.name).lookupCtor t p).map fun (i,name,fs) =>
      (i,name,fs.map fun f => (f.name,f.ty))
  let row := some (1,"Wrap",[("y",Check.Ty.bool),("z",.def_ 1)])
  let hit := some (0,"A",([] : List (String × Check.Ty)))
  let joined := path "leaf::A" 518
  let binds (x : String) :=
    match (Check.lookup x).run run.after with
    | .ok (some (.bool,_),_) => true
    | _ => false
  unless run.checkedType == .tuple [.bool,.def_ 2] && binds "a" && binds "y" &&
      run.before.types.size == 3 && run.after.types.size == 3 && st.types.size == 4 &&
      st.monoOrigin.get? 3 == some ("leaf::Box",[.bool]) &&
      run.before.aliasTys.get? "leaf::Alias" == some (.def_ 1) &&
      run.after.aliasTys.get? "leaf::Alias" == some (.def_ 1) do
    throw <| IO.userError "missing sibling binding, alias target or later generic allocation"
  -- Force a cold resolution as well. Only unit 1 has an unqualified V.
  let cold := { run.before with aliasTys := {} }
  let .ok (some (.def_ 1,0),warm) :=
      (Check.resolveCtorAt checkDepth aliasPath (some (.def_ 1))).run cold
    | throw <| IO.userError "could not resolve the alias in its declaration unit"
  unless warm.cur == run.home && warm.aliasTys.get? "leaf::Alias" == some (.def_ 1) do
    throw <| IO.userError "alias replay lost the caller or the checked type"
  for s in [cold,run.before,run.after,st] do
    unless lookup s (.def_ 2) wrapPath == row && lookup s (.def_ 1) aliasPath == hit &&
        lookup s (.def_ 1) joined == hit && lookup s (.def_ 1) (leafPath "A" 518) == hit &&
        (lookup s (.def_ 1) (path "y" 17031)).isNone do
      throw <| IO.userError "constructor observations changed across the ordered guard"
  for (label,ids) in [("owner",[(0,0)]),("index",[(1,1)]),("ambiguous",[(1,0),(1,1)])] do
    let other := { st with ctors := st.ctors.insert "leaf::A" ids }
    let actual := lookup other (.def_ 1) joined
    let expected := if label == "index" then some (1,"B",[]) else none
    unless actual == expected do throw <| IO.userError s!"ignored {label} mutation"
  let changed := Check.DefKind.variant [⟨"Empty",[]⟩,⟨"Wrap",[⟨"y",.bool⟩,⟨"z",.bool⟩]⟩]
  let fields := { st with types := st.types.modify 2 fun d => {d with kind := changed} }
  let origin := { st with monoOrigin := st.monoOrigin.insert 2 ("other",[.def_ 1]) }
  let target := { cold with names := cold.names.insert "leaf::Alias" (.alias (ty "Bool" 30) 1) }
  unless lookup fields (.def_ 2) wrapPath == some (1,"Wrap",[("y",.bool),("z",.bool)]) &&
      (lookup origin (.def_ 2) wrapPath).isNone && (lookup target (.def_ 1) aliasPath).isNone do
    throw <| IO.userError "ignored payload, generic origin or alias target mutation"
  IO.println "Verified ordered constructor probes and six registry mutations"

private def qualifiedGuard (p : Path) (bare := false) (tag := "A") (literal := false) : Graph :=
  let scrutinee := Expr.mk (if literal then .struct (path "leaf::A" 540) [] [] none
    else .path (leafPath tag 540)) ⟨540,547⟩
  let pat := Pattern.mk (if bare then .path p else .positional p []) ⟨518,527⟩
  let body := Block.mk [.requireLet pat scrutinee ⟨506,548⟩] (.mk .selfValue ⟨550,554⟩) ⟨500,556⟩
  withLeaf (graph (ty "Int" 45) (some (.mk (.int 1) ⟨115,116⟩)) [useLeaf] (nextBody := some body))

open Pipeline.Surface.Tr in
private def checkGuard (p : Path) (bare := false) (tag := "A") (literal := false) : IO Unit := do
  let g := qualifiedGuard p bare tag literal
  let st ← IO.ofExcept ((Check.checkModel g "demo" true).mapError (·.msg))
  let .ok rs := roots st | throw <| IO.userError "missing selected roots"
  let r := rs.next
  let _ ← IO.ofExcept ((entryAt st r.key (.graph g "demo")).mapError (·.msg))
  unless r.key == "State::next" && r.unit == 0 && typeAt 540 547 (.def_ 1) st &&
      st.ctors.get? "leaf::A" == some [(1,0)] &&
      st.resAt.get? (0,540,547) == some (.ctor (.def_ 1) (if tag == "A" then 0 else 1)) do
    throw <| IO.userError "wrong selected guard or scrutinee recording"
  if let .error issue := scan st then throw <| IO.userError s!"guard scan {repr issue}"
  let (_,layout) ← IO.ofExcept (stateOf st)
  let act ← IO.ofExcept (stepActOf st layout (r.fn,r.unit,r.key) (Pipeline.Model.selfTy layout) true)
  let model ← IO.ofExcept (trModel st)
  let env := TypedTLA.ValEnv.extend (fun _ => none) "self" (.int 1)
  let step := TypedTLA.evalActionM model.M.cfg env act.a
  unless step == (if tag == "A" then [.int 1] else [],false) do
    throw <| IO.userError s!"guard leaf::A on {tag} returned {repr step}"
  let cx : Cx := { st, unit := r.unit, fn := r.key }
  let some (0,[],_) ← IO.ofExcept (ctorOf cx (.def_ 1) p)
    | throw <| IO.userError "expected nullary constructor zero"

#eval show IO Unit from do
  for p in [leafPath "A" 518, path "leaf::A" 518] do checkGuard p
  IO.println "Checked both spellings of the imported positional guard"

#eval show IO Unit from do
  for p in [leafPath "A" 518, path "leaf::A" 518] do
    for tag in ["B","A"] do checkGuard p true tag
  IO.println "Checked imported bare guards enable only A"

#eval show IO Unit from do
  checkGuard (leafPath "A" 518) false "A" true
  IO.println "Checked the singleton imported variant literal"

-- Global leaf::A denotes V's A. With an expected V, the same singleton
-- identifier denotes the second constructor, whose declared name is "leaf::A".
open Pipeline.Surface.Tr in
private def literalGuard (payload annotated : Bool) : IO Unit := do
  let second : CtorDecl := ⟨ident "leaf::A" 13,
    if payload then .named [⟨ident "y" 23,ty "Bool" 26,⟨23,30⟩⟩] else .none,⟨13,32⟩⟩
  let p := path "leaf::A" 540
  let args := if annotated then [(ident "y" 550, some (Expr.mk (.bool true) ⟨553,557⟩))] else []
  let lit := Expr.mk (.struct p [] args none) ⟨540,559⟩
  let ss : List Stmt := if annotated then
    [.let_ (.mk (.path (path "v" 506)) ⟨506,507⟩)
        (some (.mk (.path (leafPath "V" 510) []) ⟨510,517⟩)) lit ⟨502,560⟩,
     .requireLet (.mk (.named (path "leaf::A" 573)
       [(ident "y" 583,some (.mk .wild ⟨586,587⟩))] false) ⟨573,589⟩) (ref "v" 592) ⟨561,594⟩]
    else [.requireLet (.mk (.positional (leafPath "A" 518) []) ⟨518,527⟩) lit ⟨506,560⟩]
  let body := Block.mk ss (.mk .selfValue ⟨596,600⟩) ⟨500,602⟩
  let g := withLeaf (graph (ty "Int" 45) (some (.mk (.int 1) ⟨115,116⟩)) [useLeaf]
    (nextBody := some body)) (second := second)
  let st ← IO.ofExcept ((Check.checkModel g "demo" true).mapError (·.msg))
  let .ok rs := roots st | throw <| IO.userError "literal guard selection failed"
  let r := rs.next
  let _ ← IO.ofExcept ((entryAt st r.key (.graph g "demo")).mapError (·.msg))
  unless r.key == "State::next" && r.unit == 0 && typeAt 540 559 (.def_ 1) st &&
      st.ctors.get? "leaf::A" == some [(1,0)] do
    throw <| IO.userError "wrong literal owner or global constructor"
  if let .error issue := scan st then throw <| IO.userError s!"literal scan {repr issue}"
  let model ← IO.ofExcept (trModel st)
  let env := TypedTLA.ValEnv.extend (fun _ => none) "self" (.int 1)
  let step := TypedTLA.evalActionM model.M.cfg env model.M.next
  unless step == ([.int 1],false) do
    throw <| IO.userError s!"literal guard disabled (annotated={annotated}): {repr step}"
  let idx := if annotated then 1 else 0
  let site := (r.unit,p.span.lo,p.span.hi)
  unless st.resAt.get? site == some (.ctor (.def_ 1) idx) do
    throw <| IO.userError s!"missing checked leaf::V constructor {idx} at literal path"
  -- Neither consumer may reconstruct a missing or invalid recording by name.
  for table in [st.resAt.erase site, st.resAt.insert site (.ctor (.def_ 0) idx),
                st.resAt.insert site (.ctor (.def_ 1) 2)] do
    let bad := {st with resAt := table}
    let .error ⟨.missingRecord,0,"State::next",⟨540,547⟩,_⟩ := scan bad
      | throw <| IO.userError "scan missed an invalid literal constructor"
    let .error "translator: no recorded constructor for leaf::A" := trModel bad
      | throw <| IO.userError "translation missed an invalid literal constructor"
  let clash := {st with resClash := st.resClash.insert (none,site)}
  let .error ⟨.limit .siteConflict,0,"State::next",⟨540,547⟩,_⟩ := scan clash
    | throw <| IO.userError "scan ignored conflicting literal resolutions"
  if annotated then
    let wrong := {st with resAt := st.resAt.insert site (.ctor (.def_ 1) 0)}
    let .error ⟨.missingRecord,0,"State::next",⟨550,551⟩,"y"⟩ := scan wrong
      | throw <| IO.userError "scan took y from the spelling instead of the recorded payload"

#eval show IO Unit from do
  literalGuard true false
  IO.println "Checked inferred global literal beside a named payload"

#eval show IO Unit from do
  literalGuard false false
  IO.println "Checked inferred global literal with two nullary constructors"

#eval show IO Unit from do
  literalGuard true true
  IO.println "Checked annotated literal selects the exact declared constructor"

#eval show IO Unit from do
  let p := path "leaf::A" 540
  let guardAt (n : Nat) := Stmt.requireLet (.mk (.positional (leafPath "A" n) []) ⟨n,n+9⟩)
    (.mk (.struct p [] [] none) ⟨n+12,n+23⟩) ⟨n-12,n+24⟩
  let body := Block.mk [guardAt 528,guardAt 568] (.mk .selfValue ⟨600,604⟩) ⟨500,606⟩
  let g := withLeaf (graph (ty "Int" 45) (some (.mk (.int 1) ⟨115,116⟩)) [useLeaf]
    (nextBody := some body))
  conflicting "two literals sharing only a constructor path span" g p.span
  IO.println "Rejected aliased literal constructor paths"

open Pipeline.Surface.Tr in
#eval show IO Unit from do
  let g := qualifiedGuard (leafPath "A" 518)
  let st ← IO.ofExcept ((Check.checkModel g "demo" true).mapError (·.msg))
  let p := path "leaf::A" 518
  let check (s : Check.St) (u : Nat) (expected : Option Nat) : IO Unit := do
    let cx : Cx := { st := s, unit := u, fn := "next" }
    let hit := (Check.resolveCtor p (some (.def_ 1))).run { s with cur := u }
    let index := match hit with
      | .ok (some (.def_ 1,i),_) => some i
      | _ => none
    let actual := (← IO.ofExcept (ctorOf cx (.def_ 1) p)).map Prod.fst
    unless index == expected && actual == expected do
      throw <| IO.userError s!"unit {u}, expected {expected}, checker {index}, translator {actual}"
  -- The same bytes resolve differently under the prefix of unit 1.
  let localKey := "leaf::leaf::A"
  let table := st.ctors.insert localKey [(1,1)]
  check { st with ctors := table.insert localKey [(1,1),(1,0)] } 1 none
  check { st with ctors := table.insert localKey [(0,0)] } 1 none
  let names := Check.DefKind.variant [⟨"A",[]⟩,⟨"leaf::A",[]⟩]
  check { st with types := st.types.set! 1 ⟨"leaf::V",names⟩ } 0 (some 1)
  check { st with ctors := table } 1 (some 1)
  check { st with ctors := table } 0 (some 0)
  IO.println "Checked scoped fallback, ambiguity, declaration precedence and type identity"

#eval show IO Unit from do
  let ann := TypeExpr.mk (.path (path "Option" 520) [.mk (.path (leafPath "V" 530) []) ⟨530,537⟩]) ⟨520,538⟩
  let run (p : Path) (n : Nat) :=
    let pat := Pattern.mk (.positional (path "Some" 17019) [.mk (.path p) p.span]) ⟨17019,p.span.hi+1⟩
    let last := Stmt.requireLet pat (ref "x" 17050) ⟨17002,17052⟩
    withLeaf (guardedNext n ann [last] (decls := [useLeaf]))
  checkPatternFuel "Some(y), imported field" (run (path "y" 17024) 992) none
  for p in [leafPath "A" 17024, path "leaf::A" 17024] do
    checkPatternFuel "Some(leaf::A), six fuel" (run p 991) none
    checkPatternFuel "Some(leaf::A), five fuel" (run p 992) (some p.span)
  IO.println "Checked imported constructor and binder at five and six fuel"

-- Both levels of resolution matter. The outer singleton is a global
-- constructor with a field, and the inner singleton tests that field.
#eval show IO Unit from do
  for generic in [false,true] do
    let box := Item.type ⟨ident "Box" 25, if generic then [ident "T" 29] else [], .variant [
      ⟨ident "Empty" 34,.none,⟨34,39⟩⟩,
      ⟨ident "Wrap" 42,.named [⟨ident "leaf::A" 49,ty (if generic then "T" else "V") 58,
        ⟨49,59⟩⟩],⟨42,61⟩⟩],⟨20,62⟩⟩
    let args := if generic then [TypeExpr.mk (.path (leafPath "V" 532) []) ⟨532,539⟩] else []
    let ann := TypeExpr.mk (.path ⟨[ident "leaf" 521,ident "Box" 527],⟨521,530⟩⟩ args) ⟨521,540⟩
    let wrap := if generic then Path.mk [ident "leaf" 17008, ident "Box" 17014, ident "Wrap" 17019]
      ⟨17008,17023⟩ else path "leaf::Wrap" 17013
    let x := ident "leaf::A" 17025
    let nested := Pattern.mk (.path ⟨[x],x.span⟩) x.span
    let run (kind : PatternKind) (n : Nat) :=
      let last := Stmt.requireLet (.mk kind ⟨17008,17033⟩) (ref "x" 17050) ⟨17002,17052⟩
      withLeaf (guardedNext n ann [last] (decls := [useLeaf]) (initial := ref "Empty" 550)) [box]
    for kind in [PatternKind.positional wrap [nested], .named wrap [(x,some nested)] false,
        .named wrap [(x,none)] false] do
      checkPatternFuel "Wrap at six fuel" (run kind 991) none
      checkPatternFuel "Wrap at five fuel" (run kind 992) (some x.span)
  IO.println "Checked imported and generic payload fields in all three pattern forms"

-- A miss must not look like a constructor with an empty payload.
open Pipeline.Surface.Tr in
#eval show IO Unit from do
  let g := qualifiedGuard (leafPath "A" 518)
  let st ← IO.ofExcept ((Check.checkModel g "demo" true).mapError (·.msg))
  let cx : Cx := { st, unit := 0, fn := "next" }
  let p := path "leaf::Missing" 518
  for kind in [PatternKind.positional p [], .named p [] false] do
    let .error ⟨.missingRecord,0,_,sp,_⟩ := pattern cx false 6 (.def_ 1) (.mk kind p.span)
      | throw <| IO.userError "missing constructor scanned as a nullary hit"
    unless sp == p.span do throw <| IO.userError "wrong missing constructor span"
  IO.println "Checked missing constructors are distinct from nullary hits"

-- The fallback must participate in first-arm selection even when a later
-- wildcard could make an incorrect flat dispatch appear exhaustive.
private def qualifiedDispatch (action : Bool) : IO Unit := do
  let p := path "leaf::A" 510
  for kind in [PatternKind.positional p [], .named p [] false, .path p] do
    for tag in ["A","B"] do
      let scrutinee := Expr.mk (.path (leafPath tag 490)) ⟨490,497⟩
      let result (i : Nat) (v : Bool) :=
        let e := Expr.mk (.bool v) ⟨i+9,i+14⟩
        if action then Expr.mk (.struct (path "State" i) [] [(ident "x" (i+7),some e)] none)
          ⟨i,i+15⟩ else e
      let arms := [Arm.mk (.mk kind p.span) (result 520 true) ⟨510,535⟩,
        .mk (.mk .wild ⟨540,541⟩) (result 545 false) ⟨540,560⟩]
      let body := Block.mk [] (.mk (.match_ scrutinee arms) ⟨484,561⟩) ⟨480,562⟩
      let g := withLeaf (graph (ty "Bool" 45) (some (.mk (.bool false) ⟨115,120⟩)) [useLeaf]
        (predicate := if action then none else some (testPredicate body))
        (nextBody := if action then some body else none))
      let st ← IO.ofExcept ((Check.checkModel g "demo" true).mapError (·.msg))
      let .ok _ := roots st | throw <| IO.userError "dispatch failed selection"
      if let .error issue := scan st then throw <| IO.userError s!"dispatch scan {repr issue}"
      let model ← IO.ofExcept (Pipeline.Surface.Tr.trModel st)
      let env := TypedTLA.ValEnv.extend (fun _ => none) "self" (.bool false)
      let yes := tag == "A"
      if action then
        unless model.M.evA env model.M.next == ([.bool yes],false) do
          throw <| IO.userError s!"imported action arm skipped or captured on {tag}"
      else
        let [inv] := model.M.invs | throw <| IO.userError "missing imported predicate"
        let .ok (.bool actual) := TypedTLA.evalM model.M.cfg .empty env inv
          | throw <| IO.userError "imported match evaluation failed"
        unless actual == yes do throw <| IO.userError s!"wrong imported value arm on {tag}"
  IO.println s!"Checked imported constructor dispatch with action={action}"

#eval qualifiedDispatch false
#eval qualifiedDispatch true

private inductive PayloadForm where
  | positional | named | shorthand
  deriving BEq, Repr

-- With an Option payload, None is a test and the body reads the outer
-- Boolean. With a Bool payload it binds the field and covers the last arm.
private def payloadMatch (form : PayloadForm) (action nested bad : Bool) (imported := false) : Graph :=
  let name := if imported then "leaf::A" else "None"
  let named := form != .positional
  let i := if named then 480 else 530
  let field := if nested && imported then TypeExpr.mk (.path (leafPath "V" i) []) ⟨i,i+7⟩
    else if nested then TypeExpr.mk (.path (path "Option" i) [ty "Bool" (i+7)]) ⟨i,i+12⟩
    else ty "Bool" i
  let box := Item.type ⟨ident "Box" 440, [], .variant [
    ⟨ident "Empty" 450, .none, ⟨450,455⟩⟩,
    ⟨ident "Wrap" 460, .named [⟨ident name 470,field,⟨470,493⟩⟩], ⟨460,494⟩⟩], ⟨435,495⟩⟩
  let ann := if named then ty "Box" 520 else TypeExpr.mk (.path (path "Option" 520) [field]) ⟨520,543⟩
  let empty := if named then "Empty" else "None"
  let opt := Stmt.let_ (.mk (.path (path "opt" 510)) ⟨510,513⟩) (some ann) (ref empty 550) ⟨506,556⟩
  let localNone := Stmt.let_ (.mk (.path (path name 561)) (ident name 561).span) none
    (.mk (.bool true) ⟨568,572⟩) ⟨557,573⟩
  let result (i : Nat) (e : Expr) := if action then
    Expr.mk (.struct (path "State" i) [] [(ident "x" (i+7),some e)] none) ⟨i,e.sp.hi+1⟩ else e
  let child := Pattern.mk (.path (path name 622)) (ident name 622).span
  let wrap (i : Nat) (p : Pattern) := Pattern.mk (match form,p with
    | .positional,_ => .positional (path "Some" i) [p]
    | .shorthand,.mk (.path _) _ => .named (path "Wrap" i) [(ident name (i+5),none)] false
    | _,_ => .named (path "Wrap" i) [(ident name (i+5),some p)] false) ⟨i,p.sp.hi+1⟩
  let last := Expr.mk (if bad then .set [] else .bool false) ⟨680,685⟩
  let arms := [Arm.mk (.mk (.path (path empty 586)) (ident empty 586).span)
      (result 594 (.mk (.bool true) ⟨604,608⟩)) ⟨586,610⟩,
    .mk (wrap 611 child) (result 631 (ref name 641)) ⟨611,649⟩,
    .mk (wrap 650 (.mk .wild ⟨661,662⟩)) (result 670 last) ⟨650,687⟩]
  let body := Block.mk [opt,localNone] (.mk (.match_ (ref "opt" 580) arms) ⟨574,688⟩) ⟨505,689⟩
  let decls := if named then [box] else []
  let g := graph (ty "Bool" 45) (some (.mk (.bool true) ⟨115,119⟩)) (if imported then useLeaf :: decls else decls)
    (predicate := if action then none else some (testPredicate body))
    (nextBody := if action then some body else none)
  if imported then withLeaf g else g

private def checkPayload (action : Bool) (imported := false) : IO Unit := do
  let key := if action then "State::next" else "State::test"
  let name := if imported then "leaf::A" else "None"
  let hi := (ident name 641).span.hi
  for form in [PayloadForm.positional,.named,.shorthand] do
    for (nested,bad) in [(false,true),(true,false),(true,true)] do
      let label := s!"{key}, {repr form}, nested={nested}, empty={bad}"
      let g := payloadMatch form action nested bad imported
      let st ← IO.ofExcept ((Check.checkModel g "demo" true).mapError fun d => s!"{label}: {d.msg}")
      let .ok rs := roots st | throw <| IO.userError s!"{label} failed selection"
      unless (if action then rs.next.key == key else rs.tests.map (·.val.key) == [key]) &&
          st.resAt.get? (0,641,hi) == some (.local_ name) &&
          typeAt 641 hi .bool st && typeAt 680 685 .bool st do
        throw <| IO.userError s!"{label} missing selected root or arm recordings"
      if nested && !bad then
        let lo := if form == .shorthand then 616 else 622
        let child := (ident name lo).span
        let slot := (none,0,lo,child.hi)
        let some (ty,.ctor owner i) := st.patternRoles.get? slot
          | throw <| IO.userError s!"{label} missing payload decision"
        for wrong in [(ty,Check.PatternRole.binding),(.bool,.ctor owner i),
            (ty,.ctor .bool i),(ty,.ctor owner (i+1))] do
          let .error ⟨.limit .patternReplay,0,k,sp,_⟩ :=
              scan { st with patternRoles := st.patternRoles.insert slot wrong }
            | throw <| IO.userError s!"{label} lost replay disagreement"
          unless k == key && sp == child do
            throw <| IO.userError s!"{label} wrong payload replay location"
      let report := scan st
      let result := Pipeline.Surface.Tr.trModel st
      match nested && bad, report, result with
      | true, .error ⟨.limit .emptyLiteralType,0,owner,⟨680,685⟩,_⟩,
          .error "translator: a set literal not of a set type" => if owner == key then continue
      | false, .ok (), .ok _ => continue
      | _, _, _ => pure ()
      let reason := match result with | .ok _ => none | .error msg => some msg
      throw <| IO.userError s!"{label}, scan {repr report}, translation {repr reason}"
  if imported then IO.println s!"Checked leaf::V payload tests and bindings in {key}"
  else IO.println s!"Checked constructor tests and payload bindings in {key}"

#eval checkPayload false
#eval checkPayload true
#eval checkPayload false true
#eval checkPayload true true

-- Two map binders are live when the payload check reads its parent.
-- The first constructor contributes no test and must retain its index.
#eval show IO Unit from do
  let bucket := Item.type ⟨ident "Bucket" 410,[],.variant [
    ⟨ident "Empty" 421,.none,⟨421,426⟩⟩,
    ⟨ident "Slot" 428,.positional [rangeField (rangeLit 8 435) (rangeLit 10 439) false],
      ⟨428,442⟩⟩],⟨405,444⟩⟩
  let inner := TypeExpr.mk (.path (path "Map" 360)
    [rangeField (rangeLit 5 364) (rangeLit 6 368),ty "Bucket" 371]) ⟨360,378⟩
  let outer := TypeExpr.mk (.path (path "Map" 345)
    [rangeField (rangeLit 1 349) (rangeLit 2 353),inner]) ⟨345,379⟩
  let g := graph outer (some (.mk (.map []) ⟨115,117⟩)) [bucket]
  let st ← IO.ofExcept ((Check.checkModel g "demo" true).mapError (·.msg))
  let .ok rs := roots st | throw <| IO.userError "nested map failed selection"
  if let .error issue := scan st then throw <| IO.userError s!"nested map scan {repr issue}"
  let c := stateScope st rs.initial.unit
  let seen := bounds boundVisit c rs.initial.site
  unless (seen 5 rs.state).isOk do throw <| IO.userError "five checks should reach the payload"
  let .error ⟨.limit .typeCheckDepth,_,_,_,_⟩ := seen 4 rs.state
    | throw <| IO.userError "payload did not cost a check at depth four"
  let model ← IO.ofExcept (Pipeline.Surface.Tr.trModel st)
  let [inv] := model.M.invs | throw <| IO.userError "missing nested invariant"
  let entry (a b : Int) (v : TypedTLA.Val) : TypedTLA.Val := .map [(.int a,.map [(.int b,v)])]
  for (value,yes) in [(entry 1 5 (.inl (.bool false)),true),
      (entry 2 6 (.inr (.int 9)),true),(entry 0 5 (.inr (.int 8)),false),
      (entry 2 7 (.inr (.int 8)),false),(entry 1 6 (.inr (.int 7)),false),
      (entry 1 6 (.inr (.int 10)),false)] do
    let env := TypedTLA.ValEnv.extend (fun _ => none) "self" value
    unless TypedTLA.evalM model.M.cfg .empty env inv == .ok (.bool yes) do
      throw <| IO.userError s!"wrong generated check on {repr value}, expected {yes}"
  IO.println "Checked both map keys, variant payload bounds and generated check depth"
end WholeBodyLimits
