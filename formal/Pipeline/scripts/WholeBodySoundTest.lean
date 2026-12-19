import Lean.CoreM
import Lean.Util.CollectAxioms
import Pipeline.Surface.Tr.Whole.Records.BodyStmtFamily
import Pipeline.Surface.Tr.Whole.Records.BodyStmtProjectionUnion
import Pipeline.Surface.Tr.Whole.Records.Layout

/-! F0019, #440. Exercise the existing layout family and check the
ordered request identity against the actual input predicate. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodySound
open _root_.Surface
open Whole2 (Ref)
open BodyLimits (RequestRoots)

/-- The mixed and counter layout proofs already supply the first projection. -/
theorem withLayouts
    (mutualIH : ∀ {p : Input} {rs : RequestRoots p.st}, Layout p → Selected p rs →
      BodyStmt.RhsChildren rs .empty ∧
      BodyStmt.ValueChildren rs .empty ∧ BodyStmt.ActionLetChildren rs (Alg.act .empty p.S) ∧
      BodyStmt.ActionChildren rs (Alg.act .empty p.S) (Out.top p.S)) :
    Sound (checkedBodies Layout) := by
  apply checkedSoundOf recordingAtEntry Layout.sound
  intro p rs layout selected
  obtain ⟨rhs,value,binding,action⟩ := mutualIH layout selected
  exact BodyStmt.children selected.selected rhs value binding action

/-- Use the expression induction at every ordinary return, including
struct construction. The statement obligations contain no predicate tail,
scrutinee translation, translated guard pattern or enclosing step. -/
theorem withFamilyLayouts
    (families : ∀ {p : Input} {rs : RequestRoots p.st}, Layout p → Selected p rs →
      Expressions rs ∧ BodyStmt.RhsChildren rs .empty ∧
      BodyStmt.ActionLetChildren rs (Alg.act .empty p.S) ∧
      BodyStmt.PendingChildren rs p.S) :
    Sound (checkedBodies Layout) := by
  apply familySound checkedModes Layout.sound
  intro p rs layout selected
  obtain ⟨expr,rhs,binding,step⟩ := families layout selected
  exact ⟨expr,BodyStmt.remainder selected.selected expr rhs binding step⟩

/-- Static checking admits extra literals. A suffix in that mode cannot
be reached from any selected recording, even after a successful head. -/
theorem noStaticSuffix {g model st} {b : Check.St} {rs : RequestRoots st} {tail step d ss n Γ c}
    (hc : Check.checkModel g model true = .ok st) (selected : BodyLimits.roots st = .ok rs)
    (wide : b.staticOnly = true) : ¬ BodyStmt.StmtPath rs tail step d b ss n Γ c := by
  intro path
  have ordinary := checkedModes.onPath ⟨g,model,hc⟩ selected path
  rw [wide] at ordinary
  contradiction

/-- Changing only a path span must fail, even for two occurrences of the
same declaration. A key lookup or unordered membership would lose this. -/
theorem rejectMovedTest {p : Input} {rs : RequestRoots p.st} {r : Ref} {q} {i : Nat}
    (input : p.predicates[i]? = some r) (selected : rs.tests[i]? = some q)
    (changed : r.pathSpan ≠ q.val.site) : ¬ InputFor p rs := by
  intro h
  obtain ⟨a,hit,same⟩ := h.occurrence input
  obtain rfl := Option.some.inj (hit.symm.trans selected)
  exact changed (congrArg BodyLimits.Root.site same)

/-- A collapsed duplicate is also a different request list. -/
theorem rejectMissingTest {p : Input} {rs : RequestRoots p.st} {r : Ref} {i : Nat}
    (input : p.predicates[i]? = some r) (missing : rs.tests[i]? = none) :
    ¬ InputFor p rs := by
  intro h
  obtain ⟨_,hit,_⟩ := h.occurrence input
  rw [missing] at hit
  contradiction

/- The checker reads the suffix alone. The scanner must exclude an
empty magnitude before the translator consumes the recorded width. -/
#eval show IO Unit from do
  let start : Check.St :=
    { units := #[default], model := default, record := true, within := some "test" }
  for (raw,valid) in [("-1_2i8",true),("-__i8",false)] do
    let e : SExpr := .mk (.bitVec raw) ⟨4,10⟩
    let .ok (_,st) := (Check.exprAt 8 e none).run start
      | throw <| IO.userError s!"bit literal did not reach the scanner {raw}"
    let c := Cx.forCall st 0 "test" "test"
    let a : BodyLimits.ScanCx := ⟨BodyStmt.scanCx c,Thunk.mk fun _ => some start⟩
    let scan := BodyLimits.Failure.visit 1000 a 1 (.value e)
    let term := tr 1 .empty (fun _ => none) c e
    if valid then
      let .ok () := scan | throw <| IO.userError "scanner rejected signed digits"
      let .ok ⟨.bv sign width,_⟩ := term | throw <| IO.userError "signed digits failed to translate"
      let .ok i := bvLitValue sign width raw | throw <| IO.userError "signed digits failed to parse"
      unless i == -12 do throw <| IO.userError "signed magnitude changed"
    else
      let .error ⟨.limit .bitDigits,_,_,_,_⟩ := scan
        | throw <| IO.userError "missing bitDigits rejection"
      let .error _ := term | throw <| IO.userError "an empty magnitude translated"
  IO.println "Checked signed bit digits and empty magnitude exclusion"

/- A nonliteral Int meeting Nat gets a recorded conversion. The
destination takes two steps, then the conversion and receiver one each. -/
#eval show IO Unit from do
  let e : SExpr := .mk .selfValue ⟨7,11⟩
  for mono in [false,true] do
    for (src,dst,ty) in [(Check.Ty.int,Check.Ty.nat,TypedTLA.Ty.int),
        (.set .int,.set .nat,.set .int)] do
      let start : Check.St :=
        { units := #[default], model := default, record := true, within := some "test",
          inMono := mono, body := { ctx := .action, hasSelf := true, selfTy := src } }
      let .ok (_,st) := (Check.exprAt 12 e (some dst)).run start
        | throw <| IO.userError "receiver failed the destination check"
      let c := Cx.forCall st 0 "test" "test" (self := some "self")
      let env := fun x => if x == "self" then some ty else none
      unless c.tyAtRec 0 e.sp == some src && c.wantAtRec 0 e.sp == some dst do
        throw <| IO.userError "recorded conversion lost its source or target"
      let owner := if mono then some c.key else none
      let written := BodyQuant.wantAddress c e.sp owner
      let other := BodyQuant.wantAddress c ⟨12,16⟩ owner
      let fallback := BodyQuant.wantAddress c e.sp (if mono then none else some c.key)
      unless BodyQuant.wantSlot written start == none &&
          BodyQuant.wantSlot written st == some dst &&
          BodyQuant.wantSlot other st == BodyQuant.wantSlot other start &&
          BodyQuant.wantSlot fallback st == BodyQuant.wantSlot fallback start do
        throw <| IO.userError "conversion did not change exactly the expected destination slot"
      -- Replay the same occurrence with its source type. This is a
      -- checker-level control for inheritance, not a selected graph.
      let .ok (_,again) := (Check.exprAt 12 e (some src)).run st
        | throw <| IO.userError "checking the unconverted receiver failed"
      unless BodyStmt.Want.atState c e.sp start == none &&
          BodyStmt.Want.atState c e.sp again == some dst do
        throw <| IO.userError "an unconverted read lost the earlier destination"
      let .error "translator: out of fuel" := trDest 3 .empty env c dst ty e
        | throw <| IO.userError "destination skipped the conversion charge"
      let .ok converted := trDest 4 .empty env c dst ty e
        | throw <| IO.userError "destination repeated the conversion"
      let .ok raw := tr 1 .empty env { c with met := some (0,7,11) } e
        | throw <| IO.userError "marked receiver failed to translate"
      if converted.e == raw.tm.e then
        throw <| IO.userError "conversion left the receiver unchecked"
      -- The enclosing marker must not suppress a different site's
      -- recorded conversion. Reuse the destination as a local control.
      let subjectMatch : SExpr := .mk (.match_ e
        [.mk (.mk .wild ⟨12,13⟩) (.mk (.bool true) ⟨17,21⟩) ⟨12,21⟩]) ⟨1,22⟩
      let .ok (_,post) := (Check.exprAt 32 subjectMatch none).run again
        | throw <| IO.userError "receiver scrutinee failed to check"
      let parent := { c with st := post, met := some (0,1,22) }
      let .error "translator: out of fuel" := tr 1 .empty env parent e
        | throw <| IO.userError "parent marker suppressed the scrutinee conversion"
      let .ok actual := tr 2 .empty env parent e
        | throw <| IO.userError "scrutinee conversion needed more than two fuel"
      let .ok skipped := tr 1 .empty env { parent with met := some (0,7,11) } e
        | throw <| IO.userError "same-site marker repeated the scrutinee conversion"
      unless actual.tm.e == converted.e && skipped.tm.e == raw.tm.e do
        throw <| IO.userError "match scrutinee used the wrong conversion marker"
  IO.println "Checked same-site and inherited conversion markers on match scrutinee leaves"
  IO.println "Checked scalar and set receiver conversions at three and four fuel"
  let access := fun (sp : Span) =>
    let key : SExpr := .mk (.range (.mk (.int 1) ⟨24,25⟩) (.mk (.int 3) ⟨27,28⟩) true) sp
    _root_.Surface.Expr.mk (.index (.mk .selfValue ⟨19,23⟩) key) ⟨19,29⟩
  for mono in [false,true] do
    let start : Check.St :=
      { units := #[default], model := default, record := true, within := some "test",
        inMono := mono, body := { ctx := .action, hasSelf := true, selfTy := .map (.set .nat) .bool } }
    for aliasing in [false,true] do
      let site : Span := if aliasing then ⟨19,29⟩ else ⟨24,28⟩
      let idx := access site
      let .ok (_,mid) := (Check.exprBodyAt 32 idx none).run start
        | throw <| IO.userError "range key did not check at a Nat-set domain"
      let cx := Cx.forCall mid 0 "test" "test" (self := some "self")
      unless cx.wantAtRec 0 site == some (.set .nat) &&
          (cx.wantAtRec 0 idx.sp).isSome == aliasing do
        throw <| IO.userError "range key conversion did not follow its source address"
  IO.println "Checked interior range key conversion with distinct and aliased parent addresses"
  for mono in [false,true] do
    let start : Check.St :=
      { units := #[default], model := default, record := true, within := some "test",
        inMono := mono, body := { ctx := .action, hasSelf := true, selfTy := .map (.set .nat) .bool } }
    let key : Span := ⟨24,28⟩
    let arg := access key
    let outer : Span := ⟨19,43⟩
    let member : _root_.Surface.Ident := ⟨"missing",⟨30,37⟩⟩
    let method : SExpr := .mk (.method arg member []) outer
    let .ok (none,received) := (Check.actionCallAt 32 method).run start
      | throw <| IO.userError "receiver miss failed before dispatch"
    let caller := Cx.forCall received 0 "test" "test"
    unless caller.wantAtRec 0 key == some (.set .nat) && (caller.wantAtRec 0 outer).isNone do
      throw <| IO.userError "negative method probe lost or misplaced the receiver conversion"
    let box : _root_.Surface.StructItem :=
      ⟨⟨"Box",default⟩,[⟨"T",default⟩],[],[],default⟩
    let initial := { start with genericStructs := start.genericStructs.insert "Box" (box,0) }
    let path : _root_.Surface.Path := ⟨[⟨"Box",⟨1,4⟩⟩],⟨1,4⟩⟩
    let ty : _root_.Surface.TypeExpr :=
      .mk (.path ⟨[⟨"Int",⟨5,8⟩⟩],⟨5,8⟩⟩ []) ⟨5,8⟩
    let fn : SExpr := .mk (.genericPath path [ty] (some ⟨"absent",⟨11,17⟩⟩)) ⟨1,17⟩
    let generic : SExpr := .mk (.call fn [.mk none arg]) ⟨1,30⟩
    let .ok (none,instantiated) := (Check.actionCallAt 32 generic).run initial
      | throw <| IO.userError "generic probe failed before dispatch"
    let cx := Cx.forCall instantiated 0 "test" "test"
    unless instantiated.types.size == initial.types.size + 1 && (cx.tyAtRec 0 arg.sp).isNone &&
        (cx.wantAtRec 0 key).isNone && (cx.wantAtRec 0 generic.sp).isNone do
      throw <| IO.userError "generic miss skipped instantiation or checked a value argument"
  IO.println "Checked conversion placement on negative method and generic action probes"


/- Vary only the impl classification. A spelling that denotes a formula
in a direct signature can name a type parameter in the queued method. -/
#eval show IO Unit from do
  for name in ["T","Temporal","Fairness"] do
    let id : _root_.Surface.Ident := ⟨name,⟨2,10⟩⟩
    let ret : _root_.Surface.TypeExpr := .mk (.path ⟨[id],id.span⟩ []) id.span
    let value : SExpr := .mk (.int 1) ⟨40,41⟩
    let fn : _root_.Surface.FnItem := ⟨false,.fn,⟨"value",⟨20,25⟩⟩,none,[],ret,
      .mk [] value ⟨39,42⟩,⟨19,42⟩,[]⟩
    for queued in [false,true] do
      let imp : ImplItem :=
        { ty := ⟨"Box",⟨12,15⟩⟩, typeParams := if queued then [id] else [],
          traitPath := none, tyArgs := [], traitArgs := [], items := [fn], span := ⟨0,43⟩ }
      let unit : Check.SrcUnit := { (default : Check.SrcUnit) with file := ⟨[.impl imp]⟩ }
      let st : Check.St := { units := #[unit], model := default }
      let .ok (stamped,_) := (Check.monoImpl imp).run st
        | throw <| IO.userError "method classification failed"
      let .ok (headers,_) := Check.fnItems.run st
        | throw <| IO.userError "method header pass failed"
      unless stamped == queued && headers.length == (if queued then 0 else 1) do
        throw <| IO.userError s!"unexpected ordinary header set for {name}"
  IO.println "Checked ordinary header exclusion for queued methods and formula spellings"

#eval show IO Unit from do
  let name : Span := ⟨44,48⟩
  let receiver : SExpr := .mk .selfValue ⟨49,53⟩
  let target : SExpr := .mk (.path ⟨[⟨"take",name⟩],name⟩) name
  let call : SExpr := .mk (.call target [.mk none receiver]) ⟨44,54⟩
  for mono in [false,true] do
    let start : Check.St :=
      { units := #[default], model := default, record := true, within := some "test",
        inMono := mono, body := { ctx := .action, hasSelf := true, selfTy := .int } }
    let input := { start with callables := start.callables.insert "take" (.action [.nat] .int) }
    let .ok (some action,after) := (Check.actionCallAt 16 call).run input
      | throw <| IO.userError "bound action probe failed on a converted argument"
    let c := Cx.forCall after 0 "test" "test"
    unless action.key == "take" && c.resAtRec 0 name == some (.fn "take") &&
        c.wantAtRec 0 receiver.sp == some .nat && (c.wantAtRec 0 call.sp).isNone do
      throw <| IO.userError "action resolution displaced the argument conversion"
  IO.println "Checked action argument conversion through resolution"

#eval show IO Unit from do
  let start : Check.St :=
    { units := #[default], model := default, record := true, within := some "test" }
  for (k,t) in [(ExprKind.tuple [],Check.Ty.tuple []),(.seq [],.seq .bool),
      (.set [],.set .int),(.set [],.map .int .bool),(.map [],.map .int .bool)] do
    let e : SExpr := .mk k ⟨12,14⟩
    let .ok (_,st) := (Check.exprAt 12 e (some t)).run start
      | throw <| IO.userError "empty initializer failed its declared type"
    let c := Cx.forCall st 0 "test" "test"
    let a : BodyLimits.ScanCx := ⟨BodyStmt.scanCx c,Thunk.mk fun _ => some start⟩
    let .error ⟨.limit .bodyFuel,_,_,_,_⟩ := BodyLimits.Failure.visit 1000 a 1 (.value e)
      | throw <| IO.userError "scan skipped the list terminator"
    let .ok () := BodyLimits.Failure.visit 1000 a 2 (.value e)
      | throw <| IO.userError "empty literal scan needed more than two steps"
    let .ok term := tr 2 .empty (fun _ => none) c e
      | throw <| IO.userError "empty initializer failed to translate"
    unless some term.ty == Front.lay st Front.layDepth t do
      throw <| IO.userError "empty initializer used the wrong destination layout"
  IO.println "Checked empty initializer layouts and list terminator fuel"

#eval show IO Unit from do
  let start : Check.St :=
    { units := #[default], model := default, record := true, within := some "test" }
  let e : SExpr := .mk (.tuple [.mk (.bool true) ⟨21,25⟩,.mk (.int 42) ⟨26,28⟩]) ⟨20,29⟩
  let ty := Check.Ty.tuple [.bool,.int]
  let .ok (_,st) := (Check.exprAt 12 e (some ty)).run start
    | throw <| IO.userError "mixed tuple failed to check"
  let c := Cx.forCall st 0 "test" "test"
  let a : BodyLimits.ScanCx := ⟨BodyStmt.scanCx c,Thunk.mk fun _ => some start⟩
  let .error ⟨.limit .bodyFuel,_,_,_,_⟩ := BodyLimits.Failure.visit 1000 a 3 (.value e)
    | throw <| IO.userError "mixed tuple scan skipped the terminator"
  let .error "translator: out of fuel" := tr 3 .empty (fun _ => none) c e
    | throw <| IO.userError "mixed tuple should run out of fuel at three steps"
  let .ok () := BodyLimits.Failure.visit 1000 a 4 (.value e)
    | throw <| IO.userError "mixed tuple scan failed at four steps"
  let .ok term := tr 4 .empty (fun _ => none) c e
    | throw <| IO.userError "mixed tuple failed to translate at four steps"
  unless some term.ty == Front.lay st Front.layDepth ty do
    throw <| IO.userError "tuple changed element order or layout"
  IO.println "Checked mixed tuple initializer at three and four fuel"

#eval show IO Unit from do
  let start : Check.St :=
    { units := #[default], model := default, record := true, within := some "test" }
  let empty : SExpr := .mk (.set []) ⟨31,33⟩
  let full : SExpr := .mk (.set [.mk (.int 1) ⟨35,36⟩]) ⟨34,37⟩
  let .error _ := (Check.exprAt 20 empty none).run start
    | throw <| IO.userError "untyped empty set unexpectedly checked alone"
  for (k,t) in [(ExprKind.seq [empty,full],Check.Ty.seq (.set .int)),
      (.set [empty,full],.set (.set .int))] do
    let e : SExpr := .mk k ⟨30,38⟩
    for want in [none,some t] do
      let .ok (_,st) := (Check.exprAt 20 e want).run start
        | throw <| IO.userError "collection failed sibling inference or declared typing"
      let c := Cx.forCall st 0 "test" "test"
      unless c.tyAtRec 0 empty.sp == some (.set .int) do
        throw <| IO.userError "first set lost the later sibling's layout"
      let a : BodyLimits.ScanCx := ⟨BodyStmt.scanCx c,Thunk.mk fun _ => some start⟩
      let .error ⟨.limit .bodyFuel,_,_,_,_⟩ := BodyLimits.Failure.visit 1000 a 7 (.value e)
        | throw <| IO.userError "the second sibling escaped its fuel charge"
      let .ok () := BodyLimits.Failure.visit 1000 a 8 (.value e)
        | throw <| IO.userError "the second sibling was charged twice"
      let .ok term := tr 8 .empty (fun _ => none) c e
        | throw <| IO.userError "nonempty literal failed to translate"
      unless some term.ty == Front.lay st Front.layDepth t do
        throw <| IO.userError "collection translation lost the inferred layout"
  IO.println "Checked direct and later sibling inference for sets and sequences"

#eval show IO Unit from do
  let start : Check.St :=
    { units := #[default], model := default, record := true, within := some "test" }
  for key in [1,2] do
    let e : SExpr := .mk (.map [(.mk (.int 1) ⟨41,42⟩,.mk (.bool true) ⟨43,47⟩),
        (.mk (.int key) ⟨48,49⟩,.mk (.bool false) ⟨50,55⟩)]) ⟨40,56⟩
    for want in [none,some (Check.Ty.map .int .bool)] do
      let .ok (_,st) := (Check.exprAt 20 e want).run start
        | throw <| IO.userError "map rows failed to check"
      let c := Cx.forCall st 0 "test" "test"
      let a : BodyLimits.ScanCx := ⟨BodyStmt.scanCx c,Thunk.mk fun _ => some start⟩
      let .error ⟨.limit .bodyFuel,_,_,_,_⟩ := BodyLimits.Failure.visit 1000 a 4 (.value e)
        | throw <| IO.userError "second map row escaped its charge"
      let .ok () := BodyLimits.Failure.visit 1000 a 5 (.value e)
        | throw <| IO.userError "key and value did not share the row budget"
      let .ok ⟨.map .int .bool,term⟩ := tr 5 .empty (fun _ => none) c e
        | throw <| IO.userError "map translation failed at its scanned type"
      match key, TypedTLA.evalM elabCfg .empty (fun _ => none) term.e with
      | 1, .err => pure ()
      | 2, .ok (.map rows) =>
        unless rows.length == 2 && rows.contains (.int 1,.bool true) &&
            rows.contains (.int 2,.bool false) do
          throw <| IO.userError "distinct map entries lost their values"
      | _, _ => throw <| IO.userError "duplicate and distinct map keys were confused"
  IO.println "Checked guarded and direct map initializers at five fuel"

#eval show IO Unit from do
  let start : Check.St :=
    { units := #[default], model := default, record := true, within := some "test" }
  for closed in [false,true] do
    let e : SExpr := .mk (.range (.mk (.int 1) ⟨60,61⟩) (.mk (.int 2) ⟨64,65⟩) closed) ⟨60,65⟩
    let .ok (_,st) := (Check.exprAt 12 e none).run start
      | throw <| IO.userError "range failed to check"
    let c := Cx.forCall st 0 "test" "test"
    let a : BodyLimits.ScanCx := ⟨BodyStmt.scanCx c,Thunk.mk fun _ => some start⟩
    let .error ⟨.limit .bodyFuel,_,_,_,_⟩ := BodyLimits.Failure.visit 1000 a 2 (.value e)
      | throw <| IO.userError "range scan skipped a typed operand"
    let .ok () := BodyLimits.Failure.visit 1000 a 3 (.value e)
      | throw <| IO.userError "range operands were charged cumulatively"
    let .ok ⟨.set .int,term⟩ := tr 3 .empty (fun _ => none) c e
      | throw <| IO.userError "range failed to translate at three fuel"
    let .ok (.set items) := TypedTLA.evalM elabCfg .empty (fun _ => none) term.e
      | throw <| IO.userError "range failed to evaluate"
    unless items.contains (.int 1) && items.contains (.int 2) == closed &&
        items.length == (if closed then 2 else 1) do
      throw <| IO.userError "translated range changed its endpoint convention"
  IO.println "Checked inclusive and exclusive range initializers at three fuel"

#eval show IO Unit from do
  let start : Check.St :=
    { units := #[default], model := default, record := true, within := some "test" }
  let pos : Span := ⟨70,74⟩
  let x : SExpr := .mk (.bool true) pos
  let .ok _ := (Check.exprAt 20 (.mk (.if_ x (.mk [] x pos) (some x)) pos) none).run start
    | throw <| IO.userError "complete conditional did not check"
  let box := { start with
    types := #[⟨"Box",.struct [⟨"flag",.bool⟩]⟩]
    typeUnits := #[0]
    names := start.names.insert "Box" (.def_ 0) }
  let path := _root_.Surface.Path.mk [⟨"Box",61,64⟩] ⟨61,64⟩
  let field := fun rhs => _root_.Surface.Expr.mk
    (.struct path [] [(⟨"flag",65,69⟩,some rhs)] none) ⟨61,75⟩
  let spread := fun base => _root_.Surface.Expr.mk
    (.struct ⟨[⟨"Box",52,55⟩],⟨52,55⟩⟩ [] [] (some base)) ⟨52,80⟩
  let complete := fun result => _root_.Surface.Expr.mk
    (.if_ x (.mk [] result ⟨76,77⟩) (some result)) ⟨60,79⟩
  for good in [field (complete x),spread (complete (field x))] do
    let .ok _ := (Check.exprAt 20 good none).run box
      | throw <| IO.userError "a complete conditional failed inside a record"
  let blk := _root_.Surface.Block.mk [] x pos
  for k in [ExprKind.hole, .if_ x blk none, .genericPath ⟨[⟨"G",pos⟩],pos⟩ [] none,
      .any [] (.arms [x]), .random ⟨"pick",pos⟩ x blk, .within 1 blk,
      .closure [] x, .lambda .fn [] none x] do
    let .error _ := (Check.exprAt 20 (.mk k pos) none).run start
      | throw <| IO.userError "an incomplete or non-value initializer checked as a value"
    for bad in [field (.mk k pos),spread (.mk k pos)] do
      let .error _ := (Check.exprAt 20 bad none).run box
        | throw <| IO.userError "a non-value checked inside a record"
  let .error _ := (Check.exprAt 20 (spread (.mk
      (.if_ x (.mk [] (field x) ⟨76,77⟩) none) ⟨60,79⟩)) none).run box
    | throw <| IO.userError "spread accepted an incomplete conditional with a record branch"
  IO.println "Checked incomplete and non-value initializer exclusions"
  IO.println "Checked incomplete and non-value expressions in fields and spread bases"

#eval show IO Unit from do
  let start : Check.St :=
    { units := #[default], model := default, record := true, within := some "test" }
  for bits in [false,true] do
    let x : SExpr := .mk (if bits then .bitVec "1i8" else .bool true) ⟨71,75⟩
    let e : SExpr := .mk (.unary .not x) ⟨70,75⟩
    let .ok (_,st) := (Check.exprAt 12 e none).run start
      | throw <| IO.userError "not failed before scanning"
    let c := Cx.forCall st 0 "test" "test"
    let a : BodyLimits.ScanCx := ⟨BodyStmt.scanCx c,Thunk.mk fun _ => some start⟩
    unless (c.wantAtRec 0 e.sp).isNone && (c.wantAtRec 0 x.sp).isNone do
      throw <| IO.userError "not wrote an unexpected conversion on the parent or operand"
    let scan := BodyLimits.Failure.visit 1000 a 3 (.value e)
    if bits then
      let .error ⟨.limit .bitNot,_,_,_,_⟩ := scan
        | throw <| IO.userError "bit-vector not escaped its scanner limit"
    else
      let .ok () := scan | throw <| IO.userError "Boolean not rejected at three fuel"
      let .ok ⟨.bool,term⟩ := tr 3 .empty (fun _ => none) c e
        | throw <| IO.userError "Boolean not failed at three fuel"
      let .ok (.bool false) := TypedTLA.evalM elabCfg .empty (fun _ => none) term.e
        | throw <| IO.userError "not true did not evaluate to false"
  IO.println "Checked Boolean negation and the bit-vector not limit"

#eval show IO Unit from do
  let start : Check.St :=
    { units := #[default], model := default, record := true, within := some "test" }
  let magnitude : SExpr := .mk (.int 2) ⟨83,84⟩
  let inner : SExpr := .mk (.unary .neg magnitude) ⟨81,85⟩
  for signed in [false,true] do
    let want := if signed then some (Check.Ty.bv true 8) else none
    let .ok (_,after) := (Check.exprAt 12 inner want).run start
      | throw <| IO.userError "negative integer literal did not check"
    let ctx := Cx.forCall after 0 "test" "test"
    unless (ctx.tyAtRec 0 magnitude.sp).isNone == signed &&
        ctx.tyAtRec 0 inner.sp == some (want.getD .int) &&
        (ctx.wantAtRec 0 inner.sp).isNone && (ctx.wantAtRec 0 magnitude.sp).isNone do
      throw <| IO.userError "minus lost its signed shortcut or recorded a spurious conversion"
  let nested : SExpr := .mk (.unary .neg inner) ⟨80,86⟩
  let .ok (_,st) := (Check.exprAt 16 nested none).run start
    | throw <| IO.userError "nested minus did not check"
  let c := Cx.forCall st 0 "test" "test"
  let a : BodyLimits.ScanCx := ⟨BodyStmt.scanCx c,Thunk.mk fun _ => some start⟩
  let .error ⟨.limit .bodyFuel,_,_,_,_⟩ := BodyLimits.Failure.visit 1000 a 2 (.value nested)
    | throw <| IO.userError "nested minus skipped its expected-type charge"
  let .ok () := BodyLimits.Failure.visit 1000 a 3 (.value nested)
    | throw <| IO.userError "nested minus rejected at three fuel"
  let .ok ⟨.int,term⟩ := tr 3 .empty (fun _ => none) c nested
    | throw <| IO.userError "nested minus did not translate at three fuel"
  let .ok (.int 2) := TypedTLA.evalM elabCfg .empty (fun _ => none) term.e
    | throw <| IO.userError "double negation changed the integer"
  for (raw,valid) in [("1i8",true),("__i8",false)] do
    let e : SExpr := .mk (.unary .neg (.mk (.bitVec raw) ⟨91,95⟩)) ⟨90,95⟩
    let .ok (_,st) := (Check.exprAt 12 e none).run start
      | throw <| IO.userError "negative bit literal failed before scanning"
    let c := Cx.forCall st 0 "test" "test"
    let a : BodyLimits.ScanCx := ⟨BodyStmt.scanCx c,Thunk.mk fun _ => some start⟩
    let scan := BodyLimits.Failure.visit 1000 a 2 (.value e)
    let result := tr 2 .empty (fun _ => none) c e
    if valid then
      let .ok () := scan | throw <| IO.userError "negative bit literal needed extra fuel"
      let .ok ⟨.bv .signed .w8,_⟩ := result
        | throw <| IO.userError "negative bit literal lost its signed width"
    else
      let .error ⟨.limit .bitDigits,_,_,_,_⟩ := scan
        | throw <| IO.userError "minus hid a missing magnitude"
      let .error _ := result | throw <| IO.userError "minus translated a missing magnitude"
  IO.println "Checked nested minus and signed literal magnitudes"

#eval show IO Unit from do
  let start : Check.St :=
    { units := #[default], model := default, record := true, within := some "test" }
  let x : SExpr := .mk (.tuple [.mk (.bool false) ⟨101,106⟩,.mk (.int 7) ⟨108,109⟩]) ⟨100,110⟩
  for i in [0,1,2] do
    let e : SExpr := .mk (.component x i ⟨111,112⟩) ⟨100,112⟩
    let run := (Check.exprAt 20 e none).run start
    if i == 2 then
      let .error _ := run | throw <| IO.userError "a missing tuple component checked"
    else
      let .ok (_,st) := run | throw <| IO.userError "valid tuple component rejected"
      let c := Cx.forCall st 0 "test" "test"
      let a : BodyLimits.ScanCx := ⟨BodyStmt.scanCx c,Thunk.mk fun _ => some start⟩
      let .error ⟨.limit .bodyFuel,_,_,_,_⟩ := BodyLimits.Failure.visit 1000 a 5 (.value e)
        | throw <| IO.userError "projection skipped the expected-type charge"
      let .ok () := BodyLimits.Failure.visit 1000 a 6 (.value e)
        | throw <| IO.userError "projection rejected at six fuel"
      let .ok term := tr 6 .empty (fun _ => none) c e
        | throw <| IO.userError "tuple component failed to translate"
      match i,term.ty,TypedTLA.evalM elabCfg .empty (fun _ => none) term.tm.e with
      | 0,.bool,.ok (.bool false) | 1,.int,.ok (.int 7) => pure ()
      | _,_,_ => throw <| IO.userError "projection changed the selected component"
  IO.println "Checked mixed tuple projections and a missing component"

#eval show IO Unit from do
  let start : Check.St :=
    { units := #[default], model := default, record := true, within := some "test" }
  let flag : SExpr := .mk (.bool true) ⟨121,125⟩
  let elt : SExpr := .mk (.int 9) ⟨127,128⟩
  for keyed in [false,true] do
    let x : SExpr := .mk (if keyed then .map [(flag,elt)] else .seq [elt]) ⟨120,129⟩
    for valid in [false,true] do
      let key : SExpr := .mk (if keyed == valid then .bool true else .int 0) ⟨130,134⟩
      let e : SExpr := .mk (.index x key) ⟨120,135⟩
      let run := (Check.exprAt 24 e none).run start
      if valid then
        let .ok (_,st) := run | throw <| IO.userError "well-typed index rejected"
        let c := Cx.forCall st 0 "test" "test"
        let a : BodyLimits.ScanCx := ⟨BodyStmt.scanCx c,Thunk.mk fun _ => some start⟩
        let .ok () := BodyLimits.Failure.visit 1000 a 5 (.value e)
          | throw <| IO.userError "one-element index scan failed at five fuel"
        let .ok ⟨.int,term⟩ := tr 5 .empty (fun _ => none) c e
          | throw <| IO.userError "index did not return an integer"
        let .ok (.int 9) := TypedTLA.evalM elabCfg .empty (fun _ => none) term.e
          | throw <| IO.userError "wrong indexed value"
      else
        let .error _ := run | throw <| IO.userError "index with the wrong key type checked"
  IO.println "Checked map and sequence index domains"

#eval show IO Unit from do
  let start : Check.St :=
    { units := #[default], model := default, record := true, within := some "test" }
  for reverse in [false,true] do
    let l : SExpr := .mk (if reverse then .int 1 else .bitVec "1i8") ⟨141,144⟩
    let r : SExpr := .mk (if reverse then .bitVec "2i8" else .int 2) ⟨147,150⟩
    for op in [_root_.Surface.BinaryOp.lt,.gt,.ge,.xor,.shl,.shr,.add,.mul,.div,.rem] do
      let e : SExpr := .mk (.binary op l r) ⟨141,150⟩
      let .ok (v,st) := (Check.exprAt 32 e none).run start
        | throw <| IO.userError s!"numeric pair failed to check {repr op}, reverse {reverse}"
      let c := Cx.forCall st 0 "test" "test"
      unless c.tyAtRec 0 l.sp == some (.bv true 8) && c.tyAtRec 0 r.sp == some (.bv true 8) do
        throw <| IO.userError "literal did not take the other operand's width"
      let a : BodyLimits.ScanCx := ⟨BodyStmt.scanCx c,Thunk.mk fun _ => some start⟩
      let .error ⟨.limit .bodyFuel,_,_,_,_⟩ := BodyLimits.Failure.visit 1000 a 3 (.value e)
        | throw <| IO.userError "numeric pair lost the trBinary charge"
      let .ok () := BodyLimits.Failure.visit 1000 a 4 (.value e)
        | throw <| IO.userError "numeric pair failed the four-fuel scan"
      let .ok term := tr 4 .empty (fun _ => none) c e
        | throw <| IO.userError "numeric pair failed to translate at four fuel"
      unless some term.ty == Front.lay st Front.layDepth v.ty do
        throw <| IO.userError "numeric pair changed the checked layout"
      if op == .lt then
        let .ok (.bool true) := TypedTLA.evalM elabCfg .empty (fun _ => none) term.tm.e
          | throw <| IO.userError "inference order reversed the comparison"
  IO.println "Checked both inference orders for ten numeric operators"

#eval show IO Unit from do
  let start : Check.St :=
    { units := #[default], model := default, record := true, within := some "test" }
  for op in [_root_.Surface.BinaryOp.and,.or,.implies,.add,.mul,.div,.rem] do
    let logic := op == .and || op == .or || op == .implies
    let x : SExpr := .mk (if logic then .bool false else .int 11) ⟨151,153⟩
    let y : SExpr := .mk (if logic then .bool true else .int 4) ⟨156,157⟩
    let z : SExpr := .mk (if logic then .bool false else .int 2) ⟨160,161⟩
    let l : SExpr := .mk (.binary op x y) ⟨151,157⟩
    let e : SExpr := .mk (.binary op l z) ⟨151,161⟩
    let .ok (_,st) := (Check.exprAt 32 e none).run start
      | throw <| IO.userError s!"chain failed to check {repr op}"
    let c := Cx.forCall st 0 "test" "test"
    unless (c.tyAtRec 0 l.sp).isSome == (op == .implies) do
      throw <| IO.userError s!"unexpected chain intermediate recording {repr op}"
    let a : BodyLimits.ScanCx := ⟨BodyStmt.scanCx c,Thunk.mk fun _ => some start⟩
    let .error ⟨.limit .bodyFuel,_,_,_,_⟩ := BodyLimits.Failure.visit 1000 a 6 (.value e)
      | throw <| IO.userError s!"undercharged nested binary {repr op}"
    let .ok () := BodyLimits.Failure.visit 1000 a 7 (.value e)
      | throw <| IO.userError s!"overcharged nested binary {repr op}"
    let .ok term := tr 7 .empty (fun _ => none) c e
      | throw <| IO.userError s!"chain failed to translate {repr op}"
    match op,TypedTLA.evalM elabCfg .empty (fun _ => none) term.tm.e with
    | .and,.ok (.bool false) | .or,.ok (.bool true) | .implies,.ok (.bool false)
    | .add,.ok (.int 17) | .mul,.ok (.int 88) | .div,.ok (.int 1) | .rem,.ok (.int 1) => pure ()
    | _,_ => throw <| IO.userError s!"wrong chain result {repr op}"
    let wrap := fun (v : SExpr) (pos : Span) =>
      let pat := Pattern.mk (.path ⟨[⟨"x",pos⟩],pos⟩) pos
      _root_.Surface.Expr.mk (.match_ (.mk (.bool true) ⟨pos.lo-6,pos.lo-2⟩)
        [.mk pat (.mk v.k ⟨pos.hi+2,pos.hi+4⟩) ⟨pos.lo,pos.hi+4⟩]) ⟨pos.lo-12,pos.hi+5⟩
    let positions : List Span := [⟨3400,3401⟩,⟨3420,3421⟩,⟨3440,3441⟩]
    let a := wrap x positions[0]!
    let b := wrap y positions[1]!
    let d := wrap z positions[2]!
    let mid : Span := ⟨3388,3426⟩
    let outer : SExpr := .mk (.binary op (.mk (.binary op a b) mid) d) ⟨3388,3446⟩
    let .ok (_,post) := (Check.exprAt 40 outer none).run start
      | throw <| IO.userError s!"chain of match operands failed to check {repr op}"
    for pos in positions do
      unless post.patternRoles.get? (none,0,pos.lo,pos.hi) == some (.bool,.binding) do
        throw <| IO.userError s!"missing pattern in {repr op} at {pos.lo}"
    unless ((Cx.forCall post 0 "test" "test").tyAtRec 0 mid).isSome == (op == .implies) do
      throw <| IO.userError s!"wrong intermediate stamp for match operands in {repr op}"
  IO.println "Checked pattern visits in flattened chains and nested implication"
  for op in [_root_.Surface.BinaryOp.sub,.union,.intersect,.concat] do
    let ty := if op == .concat then Check.Ty.seq .int else .set .int
    let operand := fun (i : Nat) =>
      let pos : Span := ⟨i,i+1⟩
      let pat := Pattern.mk (.path ⟨[⟨"x",pos⟩],pos⟩) pos
      let value : SExpr := .mk (.int 1) ⟨i+5,i+6⟩
      let body : SExpr := .mk (if op == .concat then .seq [value] else .set [value]) ⟨i+4,i+7⟩
      _root_.Surface.Expr.mk (.match_ (.mk (.bool true) ⟨i-7,i-3⟩)
        [.mk pat body ⟨i,i+7⟩]) ⟨i-13,i+8⟩
    let l : SExpr := .mk (.binary op (operand 3500) (operand 3530)) ⟨3487,3538⟩
    let e : SExpr := .mk (.binary op l (operand 3560)) ⟨3487,3568⟩
    for hint in [none,some ty] do
      let .ok (v,st) := (Check.exprAt 40 e hint).run start
        | throw <| IO.userError s!"typed match operands failed to check {repr op}"
      unless v.ty == ty && ((Cx.forCall st 0 "test" "test").tyAtRec 0 l.sp).isNone do
        throw <| IO.userError "typed fold changed the type or recorded its intermediate"
      for i in [3500,3530,3560] do
        unless st.patternRoles.get? (none,0,i,i+1) == some (.bool,.binding) do
          throw <| IO.userError s!"missing typed operand pattern in {repr op} at {i}"
  IO.println "Checked pattern visits in hinted and inferred typed folds"
  IO.println "Checked logical and arithmetic chains at the nested fuel boundary"

#eval show IO Unit from do
  let start : Check.St :=
    { units := #[default], model := default, record := true, within := some "test" }
  for reverse in [false,true] do
    for bits in [false,true] do
      let elt : SExpr := .mk (.int 3) ⟨168,169⟩
      let seed : SExpr := .mk (if bits then .bitVec "3i8" else .set [elt]) ⟨167,170⟩
      let other : SExpr := .mk (if bits then .int 3 else .set []) ⟨172,174⟩
      let (l,r) := if reverse then (other,seed) else (seed,other)
      for op in [_root_.Surface.BinaryOp.eq,.ne] do
        let e : SExpr := .mk (.binary op l r) ⟨166,175⟩
        let .ok (_,st) := (Check.exprAt 32 e none).run start
          | throw <| IO.userError s!"equality check failed for bits {bits}, reverse {reverse}"
        let c := Cx.forCall st 0 "test" "test"
        let ty : Check.Ty := if bits then .bv true 8 else .set .int
        unless c.tyAtRec 0 other.sp == some ty do
          throw <| IO.userError "contextual operand lost its sibling type"
        let a : BodyLimits.ScanCx := ⟨BodyStmt.scanCx c,Thunk.mk fun _ => some start⟩
        let .ok () := BodyLimits.Failure.visit 1000 a 8 (.value e)
          | throw <| IO.userError "equality scan failed"
        let .ok ⟨.bool,term⟩ := tr 8 .empty (fun _ => none) c e
          | throw <| IO.userError "equality failed to translate"
        let .ok (.bool result) := TypedTLA.evalM elabCfg .empty (fun _ => none) term.e
          | throw <| IO.userError "equality failed to evaluate"
        unless result == (bits == (op == .eq)) do
          throw <| IO.userError "wrong equality result"
  IO.println "Checked equality in both operand orders on sets and fixed-width integers"

#eval show IO Unit from do
  let start : Check.St :=
    { units := #[default], model := default, record := true, within := some "test" }
  let one : SExpr := .mk (.int 1) ⟨181,182⟩
  let two : SExpr := .mk (.int 2) ⟨188,189⟩
  let narrow : SExpr := .mk (.bitVec "1i8") ⟨181,184⟩
  let small : SExpr := .mk (.set [one]) ⟨180,183⟩
  let large : SExpr := .mk (.set [.mk (.int 1) ⟨186,187⟩,two]) ⟨185,190⟩
  for (x,y) in [(one,two),(narrow,two),(small,large)] do
    for reverse in [false,true] do
      let (l,r) := if reverse then (y,x) else (x,y)
      let e : SExpr := .mk (.binary .le l r) ⟨179,191⟩
      let .ok (_,st) := (Check.exprAt 32 e none).run start
        | throw <| IO.userError "ordering failed to check"
      let c := Cx.forCall st 0 "test" "test"
      let a : BodyLimits.ScanCx := ⟨BodyStmt.scanCx c,Thunk.mk fun _ => some start⟩
      let .ok () := BodyLimits.Failure.visit 1000 a 9 (.value e)
        | throw <| IO.userError "ordering scan failed"
      let .ok ⟨.bool,term⟩ := tr 9 .empty (fun _ => none) c e
        | throw <| IO.userError "ordering failed to translate"
      let .ok (.bool result) := TypedTLA.evalM elabCfg .empty (fun _ => none) term.e
        | throw <| IO.userError "ordering failed to evaluate"
      unless result != reverse do
        throw <| IO.userError "ordering reversed its operands"
  IO.println "Checked integer, bit-vector and subset ordering in both directions"

private def checkTyped (e : SExpr) (w : Option Check.Ty) (result : TypedTLA.Val)
    (boundary : Nat := 0) (start : Check.St :=
      { units := #[default], model := default, record := true, within := some "test" })
    (scanBoundary : Option Nat := none) : IO Unit := do
  let .ok (v,st) := (Check.exprAt 32 e w).run start
    | throw <| IO.userError "initializer failed to check"
  let c := Cx.forCall st 0 "test" "test"
  let a : BodyLimits.ScanCx := ⟨BodyStmt.scanCx c,Thunk.mk fun _ => some start⟩
  let fuel := if boundary == 0 then 16 else boundary
  let scanFuel := scanBoundary.getD fuel
  if boundary != 0 then
    match e.k with
    | .binary _ l _ =>
      unless (c.tyAtRec 0 l.sp).isNone && (c.wantAtRec 0 l.sp).isNone do
        throw <| IO.userError "flattened prefix unexpectedly recorded"
    | .match_ .. | .quant .. | .setOf .. =>
      let .error msg := tr (fuel-1) .empty (fun _ => none) c e
        | throw <| IO.userError s!"initializer translated below its expected boundary at {fuel-1}"
      unless msg == exhausted do
        throw <| IO.userError s!"initializer refused for the wrong reason at {fuel-1}: {msg}"
    | .if_ .. =>
      let .error _ := tr (fuel-1) .empty (fun _ => none) c e
        | throw <| IO.userError s!"conditional translated below its expected boundary at {fuel-1}"
    | _ => throw <| IO.userError "unexpected initializer for a fuel boundary check"
    let .error ⟨.limit .bodyFuel,_,_,_,_⟩ := BodyLimits.Failure.visit 1000 a (scanFuel-1) (.value e)
      | throw <| IO.userError s!"undercharged initializer at {scanFuel-1}"
  let .ok () := BodyLimits.Failure.visit 1000 a scanFuel (.value e)
    | throw <| IO.userError s!"initializer scan failed at {scanFuel}"
  let .ok term := tr fuel .empty (fun _ => none) c e
    | throw <| IO.userError "initializer failed to translate"
  unless some term.ty == Front.lay st Front.layDepth v.ty do
    throw <| IO.userError "initializer lost its checked layout"
  let .ok value := TypedTLA.evalM elabCfg .empty (fun _ => none) term.tm.e
    | throw <| IO.userError "initializer failed to evaluate"
  let agrees := match value,result with
    | .set xs,.set ys => xs.length == ys.length && ys.all xs.contains
    | _,_ => value == result
  unless agrees do
    throw <| IO.userError s!"expected {repr result}, got {repr value}"

#eval show IO Unit from do
  let five : SExpr := .mk (.int 5) ⟨201,202⟩
  let three : SExpr := .mk (.int 3) ⟨208,209⟩
  let narrow : SExpr := .mk (.bitVec "5i8") ⟨201,204⟩
  let binary := fun op l r => _root_.Surface.Expr.mk (.binary op l r) ⟨199,212⟩
  checkTyped (binary .sub five three) none (.int 2)
  for (op,n) in [(_root_.Surface.BinaryOp.sub,2),(.union,7),(.intersect,1)] do
    checkTyped (binary op narrow three) none (.bv .signed .w8 (BitVec.ofNat 8 n))
    let l : SExpr := .mk (.set [five]) ⟨200,203⟩
    let r : SExpr := .mk (.set [three]) ⟨207,210⟩
    let expected : List TypedTLA.Val := if op == .sub then [.int 5] else if op == .union then [.int 5,.int 3] else []
    checkTyped (binary op l r) none (.set expected)
    checkTyped (binary op (.mk (.set []) l.sp) (.mk (.set []) r.sp)) (some (.set .int)) (.set [])
  checkTyped (binary .concat (.mk (.seq [five]) ⟨200,203⟩) (.mk (.seq [three]) ⟨207,210⟩))
    none (.seq [.int 5,.int 3])
  checkTyped (binary .concat (.mk (.seq []) ⟨200,203⟩) (.mk (.seq []) ⟨207,210⟩))
    (some (.seq .int)) (.seq [])
  IO.println "Checked subtraction, bitwise operations, set operations and sequence append"

#eval show IO Unit from do
  let ten : SExpr := .mk (.int 10) ⟨221,223⟩
  let three : SExpr := .mk (.int 3) ⟨227,228⟩
  let two : SExpr := .mk (.int 2) ⟨232,233⟩
  let chain := fun op l r z => _root_.Surface.Expr.mk
    (.binary op (.mk (.binary op l r) ⟨220,229⟩) z) ⟨220,234⟩
  checkTyped (chain .sub ten three two) none (.int 5) 6
  let narrow : SExpr := .mk (.bitVec "10i8") ⟨221,225⟩
  for (op,n) in [(_root_.Surface.BinaryOp.sub,5),(.union,11),(.intersect,2)] do
    checkTyped (chain op narrow three two) none (.bv .signed .w8 (BitVec.ofNat 8 n)) 7
    let l : SExpr := .mk (.set [ten]) ⟨220,224⟩
    let r : SExpr := .mk (.set [three]) ⟨226,229⟩
    let z : SExpr := .mk (.set [two]) ⟨231,234⟩
    let result : List TypedTLA.Val :=
      if op == .sub then [.int 10] else if op == .union then [.int 10,.int 3,.int 2] else []
    checkTyped (chain op l r z) none (.set result)
    checkTyped (chain op (.mk (.set []) l.sp) (.mk (.set []) r.sp) z)
      (some (.set .int)) (.set (if op == .union then [.int 2] else []))
  let x : SExpr := .mk (.seq [ten]) ⟨220,224⟩
  let y : SExpr := .mk (.seq [three]) ⟨226,229⟩
  let z : SExpr := .mk (.seq [two]) ⟨231,234⟩
  checkTyped (chain .concat x y z) none (.seq [.int 10,.int 3,.int 2])
  checkTyped (chain .concat (.mk (.seq []) x.sp) y z) (some (.seq .int)) (.seq [.int 3,.int 2])
  IO.println "Checked typed chains and the fixed-width prefix budget"

#eval show IO Unit from do
  let five : SExpr := .mk (.int 5) ⟨301,302⟩
  let narrow : SExpr := .mk (.bitVec "5i8") ⟨301,304⟩
  let lo : SExpr := .mk (.int 3) ⟨308,309⟩
  let hi : SExpr := .mk (.int 5) ⟨312,313⟩
  let fixed : SExpr := .mk (.bitVec "5i8") ⟨312,315⟩
  let member := fun l k => _root_.Surface.Expr.mk (.binary .in_ l (.mk k ⟨307,316⟩)) ⟨300,317⟩
  checkTyped (member five (.set [lo,hi])) none (.bool true)
  checkTyped (member narrow (.set [lo,hi])) none (.bool true)
  checkTyped (member five (.set [fixed])) none (.bool true)
  checkTyped (member five (.set [])) none (.bool false)
  checkTyped (member five (.range lo hi true)) none (.bool true)
  checkTyped (member five (.range lo hi false)) none (.bool false)
  IO.println "Checked membership orders and range endpoints"

#eval show IO Unit from do
  let path := fun (name : String) (s : Span) => _root_.Surface.Path.mk [⟨name,s⟩] s
  let pat := fun name s => Pattern.mk (.path (path name s)) s
  let read := fun name s => _root_.Surface.Expr.mk (.path (path name s)) s
  let pair := Pattern.mk (.tuple [pat "x" ⟨406,407⟩,pat "y" ⟨408,409⟩]) ⟨405,410⟩
  let values : SExpr := .mk (.tuple [.mk (.bool true) ⟨413,417⟩,
    .mk (.bool false) ⟨418,423⟩]) ⟨412,424⟩
  let first : SStmt := .let_ pair none values ⟨401,425⟩
  let next : SStmt := .let_ (pat "z" ⟨430,431⟩) none (read "y" ⟨434,435⟩) ⟨426,436⟩
  let block := fun xs t => _root_.Surface.Expr.mk (.block (.mk xs t ⟨400,441⟩)) ⟨400,441⟩
  checkTyped (block [] (.mk (.bool true) ⟨438,439⟩)) none (.bool true)
  checkTyped (block [first] (read "x" ⟨438,439⟩)) none (.bool true)
  checkTyped (block [first,next] (read "z" ⟨438,439⟩)) (some .bool) (.bool false)
  IO.println "Checked nested block scope through tuple and name bindings"
  let start : Check.St :=
    { units := #[default], model := default, record := true, within := some "test" }
  let ann : _root_.Surface.TypeExpr := .mk (.path (path "Bool" ⟨433,437⟩) []) ⟨433,437⟩
  let rhs : SExpr := .mk (.match_ (read "y" ⟨446,447⟩)
    [.mk (pat "a" ⟨450,451⟩) (read "a" ⟨455,456⟩) ⟨450,456⟩]) ⟨440,458⟩
  let named : SStmt := .let_ (pat "z" ⟨430,431⟩) (some ann) rhs ⟨426,459⟩
  let tail : SExpr := .mk (.match_ (read "z" ⟨466,467⟩)
    [.mk (pat "b" ⟨470,471⟩) (read "x" ⟨475,476⟩) ⟨470,476⟩]) ⟨460,478⟩
  let expr : SExpr := .mk (.block (.mk [first,named] tail ⟨400,480⟩)) ⟨400,480⟩
  let .ok (v,post) := (Check.exprAt 40 expr (some .bool)).run start
    | throw <| IO.userError "nested match block failed to check"
  unless v.ty == .bool do throw <| IO.userError "block result lost its type"
  for i in [450,470] do
    unless post.patternRoles.get? (none,0,i,i+1) == some (.bool,.binding) do
      throw <| IO.userError "block lost an initializer or tail binding"
  for i in [406,408,430] do
    unless (post.patternRoles.get? (none,0,i,i+1)).isNone do
      throw <| IO.userError "block recorded a let name as a match binding"
  let .error _ := (Check.exprAt 40 (read "x" ⟨483,484⟩) none).run post
    | throw <| IO.userError "block leaked the tuple name into its caller"
  IO.println "Checked scoped match recording across tuple and annotated lets"

#eval show IO Unit from do
  let cond := fun (k : Nat) (flag : Bool) (t e : SExpr) =>
    _root_.Surface.Expr.mk (.if_ (.mk (.bool flag) ⟨k+3,k+8⟩)
      (.mk [] t ⟨k+9,k+17⟩) (some e)) ⟨k,562⟩
  let empty : SExpr := .mk (.set []) ⟨511,513⟩
  let one : SExpr := .mk (.set [.mk (.int 1) ⟨532,533⟩]) ⟨531,534⟩
  let other : SExpr := .mk (.set []) ⟨555,557⟩
  let last : SExpr := .mk (.set [.mk (.int 2) ⟨556,557⟩]) ⟨555,558⟩
  let wrap := fun v => _root_.Surface.Expr.mk (.block (.mk [] v ⟨553,560⟩)) ⟨553,560⟩
  checkTyped (cond 500 true empty (wrap other)) (some (.set .int)) (.set [])
  checkTyped (cond 500 false empty (cond 520 true one (wrap other))) none (.set [.int 1])
  checkTyped (cond 500 false empty (wrap last)) none (.set [.int 2])
  let start : Check.St :=
    { units := #[default], model := default, record := true, within := some "test" }
  let .error _ := (Check.exprAt 32 (cond 500 true empty (wrap other)) none).run start
    | throw <| IO.userError "a chain of empty sets inferred a type without a seed"
  IO.println "Checked conditional inference from later blocks and the final alternative"
  -- A shared pattern site makes the first committed visit observable.
  let pos : Span := ⟨3610,3611⟩
  let pat := Pattern.mk (.path ⟨[⟨"x",pos⟩],pos⟩) pos
  let test : SExpr := .mk (.match_ (.mk (.int 1) ⟨3605,3606⟩)
    [.mk pat (.mk (.bool true) ⟨3615,3619⟩) ⟨3610,3619⟩]) ⟨3599,3620⟩
  let seed : SExpr := .mk (.match_ (.mk (.bool true) ⟨3646,3650⟩)
    [.mk pat (.mk (.set [.mk (.int 1) ⟨3660,3661⟩]) ⟨3659,3662⟩) ⟨3653,3662⟩]) ⟨3640,3664⟩
  let blank : SExpr := .mk (.set []) ⟨3623,3625⟩
  let finish := fun x => _root_.Surface.Expr.mk (.block (.mk [] x ⟨3638,3670⟩)) ⟨3638,3670⟩
  let mid : Span := ⟨3630,3680⟩
  let nested : SExpr := .mk (.if_ (.mk (.bool false) ⟨3633,3638⟩)
    (.mk [] seed ⟨3639,3665⟩) (some (.mk (.set []) ⟨3673,3675⟩))) mid
  for (alt,stamp) in [(nested,true),(finish seed,false)] do
    let root : SExpr := .mk (.if_ test (.mk [] blank ⟨3622,3626⟩) (some alt)) ⟨3595,3681⟩
    for (hint,first) in [(none,Check.Ty.bool),(some (.set .int),.int)] do
      let .ok (_,post) := (Check.exprAt 40 root hint).run start
        | throw <| IO.userError "conditional with match seed failed to check"
      unless post.patternRoles.get? (none,0,pos.lo,pos.hi) == some (first,.binding) &&
          ((Cx.forCall post 0 "test" "test").tyAtRec 0 mid).isSome == stamp do
        throw <| IO.userError "conditional changed the first pattern observation or nested stamp"
  IO.println "Checked pattern order for early conditional seeds and direct visits"

#eval show IO Unit from do
  let name := fun (text : String) (s : Span) => _root_.Surface.Path.mk [⟨text,s⟩] s
  let ann : _root_.Surface.TypeExpr := .mk (.path (name "Nat" ⟨620,623⟩) []) ⟨620,623⟩
  let pat := Pattern.mk (.path (name "n" ⟨617,618⟩)) ⟨617,618⟩
  let binding : SStmt := .let_ pat (some ann) (.mk (.int 4) ⟨626,627⟩) ⟨613,628⟩
  let yes := _root_.Surface.Block.mk [binding]
    (.mk (.path (name "n" ⟨629,630⟩)) ⟨629,630⟩) ⟨611,632⟩
  for flag in [true,false] do
    let e : SExpr := .mk (.if_ (.mk (.bool flag) ⟨604,609⟩) yes
      (some (.mk (.int 9) ⟨638,639⟩))) ⟨600,640⟩
    checkTyped e none (.int (if flag then 4 else 9))
  IO.println "Checked both alternatives of a Nat and Int sibling join"

#eval show IO Unit from do
  let cond := fun (k : Nat) (other : SExpr) =>
    _root_.Surface.Expr.mk (.if_ (.mk (.bool false) ⟨k+3,k+8⟩)
      (.mk [] (.mk (.int k) ⟨k+10,k+13⟩) ⟨k+9,k+14⟩) (some other)) ⟨k,780⟩
  let chain := fun last => cond 700 (cond 720 (cond 740 last))
  let last : SExpr := .mk (.int 42) ⟨773,775⟩
  checkTyped (chain last) none (.int 42) 8
  checkTyped (chain (.mk (.block (.mk [] last ⟨771,777⟩)) ⟨771,777⟩)) none (.int 42) 9
  let sum : SExpr := .mk (.binary .add (.mk (.int 40) ⟨770,772⟩)
    (.mk (.int 2) ⟨775,776⟩)) ⟨770,776⟩
  checkTyped (chain sum) none (.int 42) 10
  checkTyped (chain (.mk (.block (.mk [] sum ⟨768,778⟩)) ⟨768,778⟩)) none (.int 42) 12
  IO.println "Checked bare and wrapped conditional tails for 42 and 40 + 2"

#eval show IO Unit from do
  let s : Span := ⟨712,760⟩
  let start : Check.St :=
    { units := #[default], model := default, record := true, within := some "test" }
  let y : Check.V := { ty := .bool }
  let join := BodyLayout.Conditions.close #[s,⟨730,760⟩,s] none #[some y] y
  for mono in [false,true] do
    let init := { start with inMono := mono }
    let .ok (_,z) := join.run init
      | throw <| IO.userError "conditional join failed"
    let c := Cx.forCall z 0 "test" "test"
    for p in [s,⟨730,760⟩] do
      unless c.tyAtRec 0 p == some .bool do
        throw <| IO.userError "conditional lost a nested type"
      let .ok () := BodyLimits.site c p
        | throw <| IO.userError "same-type join marked a conflict"
    let old := if mono then
        { init with monoTy := init.monoTy.insert ("test",0,s.lo,s.hi) .int }
      else { init with tyAt := init.tyAt.insert (0,s.lo,s.hi) .int }
    let .ok (_,bad) := join.run old
      | throw <| IO.userError "conflict did not reach the scanner"
    let expected : Check.Ty := if mono then .int else .bool
    unless BodyStmt.TypeWrite.slot bad "test" s == some expected do
      throw <| IO.userError "conditional used the wrong insertion policy"
    let .error { kind := .limit .siteConflict, .. } :=
        BodyLimits.site (Cx.forCall bad 0 "test" "test") s
      | throw <| IO.userError "conflicting conditional write survived the scan"
  -- A specialization can hide a conflicting ordinary write.
  let both := { start with monoTy := start.monoTy.insert ("test",0,s.lo,s.hi) .int,
                           tyAt := start.tyAt.insert (0,s.lo,s.hi) .int }
  let .ok (_,mixed) := join.run both
    | throw <| IO.userError "ordinary conditional with a specialized slot failed"
  let selected := Cx.forCall mixed 0 "test" "test"
  unless selected.tyAtRec 0 s == some .int && mixed.tyAt.get? (0,s.lo,s.hi) == some .bool do
    throw <| IO.userError "ordinary replacement lost the selected specialization"
  let .ok () := BodyLimits.site selected s
    | throw <| IO.userError "unselected ordinary type clash rejected a specialized read"
  IO.println "Checked nested conditional type writes and conflicting sites"

private def checkMatchRow (flag : SExpr) (value : Bool) (source : Span) : IO Unit := do
  let seed : Check.St :=
    { units := #[default], model := default, record := true, within := some "test" }
  let name := fun (x : String) (s : Span) => _root_.Surface.Path.mk [⟨x,s⟩] s
  let box := { seed with
    types := #[⟨"Box",.struct [⟨"n",.int⟩,⟨"flag",.bool⟩]⟩]
    typeUnits := #[0]
    names := seed.names.insert "Box" (.def_ 0) }
  let payload : SExpr := .mk (.struct (name "Box" ⟨3020,3023⟩) []
    [(⟨"n",3025,3026⟩,some (.mk (.path (name "v" ⟨3028,3029⟩)) ⟨3028,3029⟩)),
     (⟨"flag",3031,3035⟩,some (.mk (.bool (!value)) ⟨3037,3042⟩))] none) ⟨3020,3043⟩
  let binder := Pattern.mk (.path (name "v" ⟨3015,3016⟩)) ⟨3015,3016⟩
  let row := fun pos =>
    let base : SExpr := .mk (.match_ (.mk (.int 37) pos)
      [.mk binder payload ⟨3015,3043⟩]) ⟨3000,3045⟩
    _root_.Surface.Expr.mk (.struct (name "Box" ⟨1811,1814⟩) []
      [(⟨"flag",1816,1820⟩,some flag)] (some base)) ⟨1811,3046⟩
  for mono in [false,true] do
    checkTyped (row ⟨3006,3008⟩) none (.pair (.int 37) (.bool value))
      (start := { box with inMono := mono })
  let .error conflict := (Check.exprAt 32 (row source) none).run box
    | throw <| IO.userError "the base match overwrote a field expression"
  unless conflict.msg == "check: two expressions at this span have different types" do
    throw <| IO.userError s!"unexpected field recording conflict {conflict.msg}"

#eval show IO Unit from do
  let x : SBinder := .mk (.mk (.path ⟨[⟨"x",4,5⟩],⟨4,5⟩⟩) ⟨4,5⟩)
    (.in_ (.mk (.set [.mk (.bool true) ⟨10,14⟩,.mk (.bool false) ⟨15,20⟩]) ⟨9,21⟩)) ⟨4,21⟩
  let readX : SExpr := .mk (.path ⟨[⟨"x",29,30⟩],⟨29,30⟩⟩) ⟨29,30⟩
  let y : SBinder := .mk (.mk (.path ⟨[⟨"y",23,24⟩],⟨23,24⟩⟩) ⟨23,24⟩)
    (.in_ (.mk (.set [readX]) ⟨28,31⟩)) ⟨23,31⟩
  let readY : SExpr := .mk (.path ⟨[⟨"y",34,35⟩],⟨34,35⟩⟩) ⟨34,35⟩
  let seed : Check.St :=
    { units := #[default], model := default, record := true, within := some "test" }
  for all in [false,true] do
    let make := fun bs tail => _root_.Surface.Expr.mk
      (.quant (if all then .all else .exists_) bs (.mk [] tail ⟨33,36⟩)) ⟨0,36⟩
    checkTyped (make [x] (.mk (.path ⟨[⟨"x",34,35⟩],⟨34,35⟩⟩) ⟨34,35⟩)) none (.bool (!all)) 8
    checkTyped (make [x,y] readY) (some .bool) (.bool (!all)) 9
    checkMatchRow (make [x,y] readY) (!all) readY.sp
    let .error _ := (Check.exprAt 32 (make [y] readY) none).run seed
      | throw <| IO.userError "second domain read a missing prefix binder"
    let .error _ := (Check.exprAt 32 (make [x] (.mk (.int 1) ⟨34,35⟩)) none).run seed
      | throw <| IO.userError "quantifier accepted an integer body"
    for mono in [false,true] do
      let start := { seed with inMono := mono }
      let tail := fun (slot : Span) =>
        _root_.Surface.Expr.mk (.path ⟨[⟨"y",slot⟩],slot⟩) ⟨33,36⟩
      let root := make [x,y] (tail readY.sp)
      checkTyped root none (.bool (!all)) 9 start
      let .ok (_,after) := (Check.exprAt 32 root none).run start
        | throw <| IO.userError "quantified local failed to check"
      let cx := Cx.forCall after 0 "test" "test"
      unless cx.resAtRec 0 readY.sp == some (.local_ "y") &&
          (cx.resAtRec 0 (tail readY.sp).sp).isNone do
        throw <| IO.userError "quantified local lost its inner name span"
      let conflict := make [x,y] (tail readX.sp)
      let .ok (_,bad) := (Check.exprAt 32 conflict none).run start
        | throw <| IO.userError "shared binder name span did not reach the scanner"
      let scan : BodyLimits.ScanCx :=
        ⟨BodyStmt.scanCx (Cx.forCall bad 0 "test" "test"),Thunk.mk fun _ => some start⟩
      let .error ⟨.limit .siteConflict,_,_,slot,_⟩ :=
          BodyLimits.Failure.visit 1000 scan 9 (.value conflict)
        | throw <| IO.userError "different quantified locals shared a resolution slot"
      unless slot == readX.sp do
        throw <| IO.userError "resolution conflict reported at the wrong span"
  IO.println "Checked quantified local resolution after both scope exits and rejected conflicting path spans"
  IO.println "Checked Boolean quantifier initializer scope, fuel and computed spread overrides"
  let pat := fun (n : String) (s : Span) => Pattern.mk (.path ⟨[⟨n,s⟩],s⟩) s
  let typed : SBinder := .mk (pat "x" ⟨4,5⟩)
    (.type (.mk (.path ⟨[⟨"Bool",7,11⟩],⟨7,11⟩⟩ []) ⟨7,11⟩)) ⟨4,11⟩
  let dom : SExpr := .mk (.match_ readX [.mk (pat "a" ⟨33,34⟩)
    (.mk (.set [.mk (.bool true) ⟨39,43⟩]) ⟨38,44⟩) ⟨33,44⟩]) ⟨23,46⟩
  let named : SBinder := .mk (pat "y" ⟨14,15⟩) (.in_ dom) ⟨14,46⟩
  let predicate : SExpr := .mk (.match_ (.mk (.path ⟨[⟨"y",55,56⟩],⟨55,56⟩⟩) ⟨55,56⟩)
    [.mk (pat "b" ⟨59,60⟩) (.mk (.bool false) ⟨64,69⟩) ⟨59,69⟩]) ⟨49,71⟩
  let root : SExpr := .mk (.quant .all [typed,named] (.mk [] predicate ⟨48,72⟩)) ⟨0,72⟩
  let .ok (_,st) := (Check.exprAt 40 root none).run seed
    | throw <| IO.userError "typed binder and nested matches failed to check"
  for i in [4,14] do
    unless st.patTy.get? (0,i,i+1) == some .bool && (st.patternRoles.get? (none,0,i,i+1)).isNone do
      throw <| IO.userError "quantified binder lost its type or acquired a match role"
  for i in [33,59] do
    unless st.patternRoles.get? (none,0,i,i+1) == some (.bool,.binding) do
      throw <| IO.userError "quantifier lost a domain or predicate match"
  IO.println "Checked binder type notes and match roles in quantified domains and predicates"

#eval show IO Unit from do
  let start : Check.St :=
    { units := #[default], model := default, record := true, within := some "test" }
  let pat := fun (n : String) (s : Span) => Pattern.mk (.path ⟨[⟨n,s⟩],s⟩) s
  let read : SExpr := .mk (.path ⟨[⟨"x",3742,3743⟩],⟨3742,3743⟩⟩) ⟨3742,3743⟩
  -- A shared pattern site distinguishes guard-first from projection-first.
  let pos : Span := ⟨3746,3747⟩
  let guard : SExpr := .mk (.match_ read
    [.mk (pat "a" pos) (.mk (.bool true) ⟨3751,3755⟩) ⟨3746,3755⟩]) ⟨3736,3757⟩
  let value : SExpr := .mk (.match_ (.mk (.int 2) ⟨3707,3708⟩)
    [.mk (pat "b" pos) (.mk (.set []) ⟨3716,3718⟩) ⟨3711,3718⟩]) ⟨3701,3720⟩
  let binder := fun (seq : Bool) =>
    let x : SExpr := .mk (.bool true) ⟨3729,3733⟩
    _root_.Surface.Binder.mk (pat "x" ⟨3723,3724⟩)
      (.in_ (.mk (if seq then .seq [x] else .set [x]) ⟨3728,3734⟩)) ⟨3723,3734⟩
  for seq in [false,true] do
    let ty := if seq then Check.Ty.seq (.set .int) else .set (.set .int)
    for (filter,first) in [(some guard,Check.Ty.bool),(none,.int)] do
      let e : SExpr := .mk (if seq then .seqOf value [binder seq] filter
        else .setOf value [binder seq] filter) ⟨3700,3758⟩
      let .ok (v,post) := (Check.exprAt 40 e (some ty)).run start
        | throw <| IO.userError "hinted comprehension failed to check"
      unless v.ty == ty && post.patternRoles.get? (none,0,pos.lo,pos.hi) == some (first,.binding) do
        throw <| IO.userError "comprehension changed its result type or first pattern observation"
      let .error _ := (Check.exprAt 40 e none).run start
        | throw <| IO.userError "empty projected set inferred without a hint"
      let .error _ := (Check.exprAt 40 read none).run post
        | throw <| IO.userError "comprehension binder escaped its scope"
  let bad : SExpr := .mk (.setOf value [binder true] none) ⟨3700,3758⟩
  let .error _ := (Check.exprAt 40 bad (some (.set (.set .int)))).run start
    | throw <| IO.userError "set comprehension accepted a sequence domain"
  IO.println "Checked comprehension guard order, projection hints and binder scope"

#eval show IO Unit from do
  let start : Check.St :=
    { units := #[default], model := default, record := true, within := some "test" }
  let pat := fun (n : String) (s : Span) => Pattern.mk (.path ⟨[⟨n,s⟩],s⟩) s
  let read := fun (n : String) (s : Span) => _root_.Surface.Expr.mk (.path ⟨[⟨n,s⟩],s⟩) s
  let x := read "x" ⟨3802,3803⟩
  let y := read "y" ⟨3805,3806⟩
  let single : SBinder := .mk (pat "x" ⟨3830,3831⟩) (.in_ (.mk (.set []) ⟨3835,3837⟩)) ⟨3830,3837⟩
  let typed : SBinder := .mk (pat "x" ⟨3830,3831⟩)
    (.type (.mk (.path ⟨[⟨"Bool",3833,3837⟩],⟨3833,3837⟩⟩ []) ⟨3833,3837⟩)) ⟨3830,3837⟩
  let dom : SExpr := .mk (.match_ (read "x" ⟨3850,3851⟩) [.mk (pat "a" ⟨3854,3855⟩)
    (.mk (.set [.mk (.int 1) ⟨3860,3861⟩]) ⟨3859,3862⟩) ⟨3854,3862⟩]) ⟨3844,3864⟩
  let named : SBinder := .mk (pat "y" ⟨3839,3840⟩) (.in_ dom) ⟨3839,3864⟩
  let model := { start with units := #[default,default], within := none }
  for u in [0,1] do
    let .ok ([.bool,.int],post) := (Check.inUnit u (Check.names [typed,named] "formula")).run model
      | throw <| IO.userError s!"formula binder prefix failed in unit {u}"
    unless post.cur == 0 && post.patternRoles.get? (none,u,3854,3855) == some (.bool,.binding) &&
        (post.patternRoles.get? (none,1-u,3854,3855)).isNone do
      throw <| IO.userError s!"formula lost its home unit or restored the wrong caller from {u}"
  let .error _ := (Check.inUnit 1 (Check.names [named,typed] "formula")).run model
    | throw <| IO.userError "formula domain read a later binder"
  IO.println "Checked formula binder prefixes and pattern roles in the declaring unit"
  for tuple in [false,true] do
    let key : SExpr := if tuple then .mk (.tuple [x,y]) ⟨3801,3807⟩ else x
    let kt := if tuple then Check.Ty.tuple [.bool,.int] else .bool
    let scr := read (if tuple then "y" else "x") ⟨3815,3816⟩
    let value : SExpr := .mk (.match_ scr [.mk (pat "b" ⟨3819,3820⟩)
      (.mk (.set []) ⟨3824,3826⟩) ⟨3819,3826⟩]) ⟨3809,3828⟩
    let e : SExpr := .mk (.mapOf key value (if tuple then [typed,named] else [single])) ⟨3800,3865⟩
    let ty := Check.Ty.map kt (.set .int)
    let .ok (v,post) := (Check.exprAt 40 e (some ty)).run start
      | throw <| IO.userError "hinted map comprehension failed"
    let cx := Cx.forCall post 0 "test" "test"
    unless v.ty == ty && cx.tyAtRec 0 key.sp == (if tuple then some kt else none) &&
        post.patTy.get? (0,3830,3831) == some .bool &&
        post.patternRoles.get? (none,0,3854,3855) == (if tuple then some (.bool,.binding) else none) &&
        post.patternRoles.get? (none,0,3819,3820) == some ((if tuple then .int else .bool),.binding) do
      throw <| IO.userError "map key stamp or domain and value pattern roles changed"
    let .error _ := (Check.exprAt 40 e none).run start
      | throw <| IO.userError "map inferred an empty set without a hint"
    let .error _ := (Check.exprAt 40 scr none).run post
      | throw <| IO.userError "map binder escaped its scope"
  IO.println "Checked singleton and tuple map key scopes and pattern recording"

#eval show IO Unit from do
  let start : Check.St :=
    { units := #[default], model := default, record := true, within := some "test" }
  let pat := fun (n : String) (s : Span) => Pattern.mk (.path ⟨[⟨n,s⟩],s⟩) s
  let x : SExpr := .mk (.path ⟨[⟨"x",3920,3921⟩],⟨3920,3921⟩⟩) ⟨3920,3921⟩
  -- Same pattern slot in the first guard and the second body. Its first
  -- observation distinguishes source order from a later inference seed.
  let site : Span := ⟨3924,3925⟩
  let flag : SExpr := .mk (.bool true) ⟨3906,3910⟩
  let guard : SExpr := .mk (.match_ x [.mk (pat "a" site)
    (.mk (.bool true) ⟨3929,3933⟩) ⟨3924,3933⟩]) ⟨3914,3935⟩
  let first := _root_.Surface.Arm.mk (pat "x" ⟨3911,3912⟩)
    (.mk (.set []) ⟨3939,3941⟩) ⟨3911,3941⟩
  let fallback := _root_.Surface.Arm.mk (.mk .wild ⟨3943,3944⟩)
    (.mk (.match_ (.mk (.int 1) ⟨3954,3955⟩)
      [.mk (pat "b" site) (.mk (.set [.mk (.bool false) ⟨3964,3969⟩]) ⟨3963,3970⟩)
        ⟨3958,3970⟩]) ⟨3948,3972⟩) ⟨3943,3972⟩
  let root : SExpr := .mk (.guardedMatch flag [(first,some guard),(fallback,none)]) ⟨3900,3974⟩
  for (hint,observed) in [(none,Check.Ty.int),(some (Check.Ty.set .bool),.bool)] do
    let .ok (v,post) := (Check.exprAt 40 root hint).run start
      | throw <| IO.userError "guarded match did not infer its empty first arm"
    unless v.ty == .set .bool && post.patternRoles.get? (none,0,site.lo,site.hi) ==
        some (observed,.binding) && post.patternRoles.get? (none,0,3911,3912) ==
        some (.bool,.binding) do
      throw <| IO.userError "guard and fallback recorded out of inference order"
    let .error _ := (Check.exprAt 40 x none).run post
      | throw <| IO.userError "guarded arm binding escaped its scope"
  let uncovered : SExpr := .mk (.guardedMatch flag [(first,some guard)]) ⟨3900,3942⟩
  let .error _ := (Check.exprAt 40 uncovered (some (.set .bool))).run start
    | throw <| IO.userError "guarded pattern counted toward exhaustiveness"
  let .error _ := (Check.exprAt 40 root none).run { start with body := { start.body with ctx := .action } }
    | throw <| IO.userError "guarded match accepted in action context"
  IO.println "Checked guarded match inference order, scoped patterns and coverage"

#eval show IO Unit from do
  let decls : List Check.Field := [⟨"flag",.bool⟩,⟨"items",.set .int⟩]
  let seed : Check.St :=
    { units := #[default], model := default, record := true, within := some "test"
      types := #[⟨"Box",.struct decls⟩,⟨"Choice",.variant [⟨"Pack",decls⟩]⟩]
      typeUnits := #[0,0]
      names := ({} : Std.HashMap String Check.TypeName).insert "Box" (.def_ 0)
      ctors := ({} : Std.HashMap String (List (Nat × Nat))).insert "Pack" [(1,0)] }
  let .ok (_,one) := (Check.bind "flag" .bool).run seed
    | throw <| IO.userError "failed to bind the shorthand field"
  let .ok (_,start) := (Check.bind "box" (.def_ 0)).run one
    | throw <| IO.userError "failed to bind the spread source"
  let path := fun (n : String) (s : Span) => _root_.Surface.Path.mk [⟨n,s⟩] s
  let pat := fun (n : String) (s : Span) => Pattern.mk (.path (path n s)) s
  let shared : Span := ⟨4090,4091⟩
  let value : SExpr := .mk (.match_ (.mk (.bool true) ⟨4083,4087⟩)
    [.mk (pat "a" shared) (.mk (.set []) ⟨4095,4097⟩) ⟨4090,4097⟩]) ⟨4077,4099⟩
  let read : SExpr := .mk (.path (path "box" ⟨4120,4123⟩)) ⟨4120,4123⟩
  let base := fun pos => _root_.Surface.Expr.mk (.match_ (.mk (.int 1) ⟨4110,4111⟩)
    [.mk (pat "b" pos) read ⟨4114,4123⟩]) ⟨4104,4125⟩
  let fields := [(Ident.mk "items" ⟨4070,4075⟩,some value),(Ident.mk "flag" ⟨4100,4104⟩,none)]
  let literal := fun name rows spread => _root_.Surface.Expr.mk
    (.struct (path name ⟨4060,4064⟩) [] rows spread) ⟨4060,4127⟩
  for pos in [shared,⟨4114,4115⟩] do
    let .ok (v,post) := (Check.exprAt 40 (literal "Box" fields (some (base pos))) none).run start
      | throw <| IO.userError "struct field or computed spread failed"
    let cx := Cx.forCall post 0 "test" "test"
    unless v.ty == .def_ 0 && cx.resAtRec 0 ⟨4100,4104⟩ == some (.local_ "flag") &&
        cx.tyAtRec 0 value.sp == some (.set .int) && cx.tyAtRec 0 (base pos).sp == some (.def_ 0) &&
        post.patternRoles.get? (none,0,4090,4091) == some (.bool,.binding) &&
        post.patternRoles.get? (none,0,pos.lo,pos.hi) ==
          some ((if pos.lo == shared.lo then .bool else .int),.binding) do
      throw <| IO.userError "lost field hint, shorthand or field-before-spread recording"
  let .ok (_,post) := (Check.exprAt 40 (literal "Pack" fields none) none).run start
    | throw <| IO.userError "named constructor payload failed"
  let cx := Cx.forCall post 0 "test" "test"
  unless cx.resAtRec 0 ⟨4060,4064⟩ == some (.ctor (.def_ 1) 0) &&
      cx.resAtRec 0 ⟨4100,4104⟩ == some (.local_ "flag") &&
      post.patternRoles.get? (none,0,4090,4091) == some (.bool,.binding) do
    throw <| IO.userError "named payload lost its constructor, shorthand or match role"
  let bad := literal "Pack" [(⟨"unknown",4070,4077⟩,none)] (some read)
  let .error why := (Check.exprAt 40 bad none).run start
    | throw <| IO.userError "constructor accepted a spread"
  unless why.msg == "`..base` is for structs, not constructors" do
    throw <| IO.userError "constructor checked a field before rejecting the spread"
  IO.println "Checked struct field and spread order, shorthand and constructor rejection"

#eval show IO Unit from do
  let bound := fun (i : Nat) =>
    let pos : Span := ⟨i,i+1⟩
    let pat := Pattern.mk (.path ⟨[⟨"x",pos⟩],pos⟩) pos
    let low : SExpr := .mk (.match_ (.mk (.bool true) ⟨i-6,i-2⟩)
      [.mk pat (.mk (.int 0) ⟨i+5,i+6⟩) ⟨i,i+6⟩]) ⟨i-12,i+8⟩
    TypeExpr.mk (.range low (.mk (.int 1) ⟨i+11,i+12⟩) true) ⟨i-12,i+12⟩
  let param := TypeExpr.mk (.path ⟨[⟨"T",4175,4176⟩],4175,4176⟩ []) ⟨4175,4176⟩
  let set := TypeExpr.mk (.path ⟨[⟨"Set",4171,4174⟩],4171,4174⟩ [param]) ⟨4171,4177⟩
  let fn : _root_.Surface.FnItem :=
    ⟨false,.fn,⟨"pick",4180,4184⟩,none,[.mk ⟨"t",4185,4186⟩ param ⟨4185,4189⟩],bound 4210,
      .mk [] (.mk (.int 0) ⟨4226,4227⟩) ⟨4225,4228⟩,⟨4178,4228⟩,[]⟩
  let imp : ImplItem :=
    { ty := ⟨"Box",4167,4170⟩, typeParams := [⟨"T",4164,4165⟩], traitPath := none
      tyArgs := [set], traitArgs := [], items := [fn], span := ⟨4159,4229⟩ }
  let miss := { imp with typeParams := [], tyArgs := [bound 4145], items := [] }
  let builtin := { imp with ty := ⟨"Set",4167,4170⟩, tyArgs := [param] }
  let seed : Check.St :=
    { units := #[default,default], model := default, record := true, within := some "test"
      types := #[⟨"BoxBool",.struct []⟩], typeUnits := #[1], selfTy? := some .nat
      monoOrigin := ({} : Std.HashMap Nat (String × List Check.Ty)).insert 0 ("Box",[.set .bool])
      genericImpls := ({} : Std.HashMap String (List (Nat × ImplItem))).insert "Box" [(1,miss),(1,imp)]
      builtinImpls := [(1,builtin)] }
  for generic in [true,false] do
    let run := if generic then Check.ensureMonoAt 40 0 else discard (Check.pureMethodAt 40 (.set .bool) "pick")
    let .ok (_,post) := run.run seed
      | throw <| IO.userError "method registration failed"
    let [entry] := post.pending
      | throw <| IO.userError "method registration queued the wrong number of bodies"
    let some (.fn [.bool] (.range ..)) := post.callables.get? entry.key
      | throw <| IO.userError "impl substitution or return type missing from the header"
    unless entry.unit == 1 && entry.subst == [("T",.bool)] && post.cur == 0 &&
        post.tySubst.isEmpty && post.selfTy? == some .nat &&
        post.patternRoles.get? (none,1,4210,4211) == some (.bool,.binding) &&
        post.patternRoles.get? (none,1,4145,4146) == (if generic then some (.bool,.binding) else none) &&
        (post.patternRoles.get? (none,0,4210,4211)).isNone do
      throw <| IO.userError "impl head or signature recorded in the wrong unit or leaked its scope"
    let .ok (_,silent) := run.run { seed with record := false }
      | throw <| IO.userError "could not prime the method cache"
    let .ok (_,cached) := run.run { silent with record := true }
      | throw <| IO.userError "method cache hit failed"
    unless cached.pending.length == 1 && cached.patternRoles.isEmpty do
      throw <| IO.userError "method cache hit repeated the impl walk"
  IO.println "Checked impl head and signature recording, substitution and cached dispatch"

#eval show IO Unit from do
  let start : Check.St :=
    { units := #[default], model := default, record := true, within := some "test"
      callables := ({} : Std.HashMap String Check.Callable).insert "Bool::pick"
        (.fn [.bool,.set .int] .int) }
  let pat := fun (n : String) (s : Span) => Pattern.mk (.path ⟨[⟨n,s⟩],s⟩) s
  let read : SExpr := .mk (.path ⟨[⟨"r",4260,4261⟩],4260,4261⟩) ⟨4260,4261⟩
  let shared : Span := ⟨4255,4256⟩
  let recv : SExpr := .mk (.match_ (.mk (.bool true) ⟨4248,4252⟩)
    [.mk (pat "a" shared) read ⟨4255,4261⟩]) ⟨4242,4263⟩
  for (name,ty,result) in [("push",Check.Ty.seq (.set .int),Check.Ty.seq (.set .int)),
      ("pick",.bool,.int),("reachable",.set (.tuple [.int,.int]),.set .int)] do
    let graph := name == "reachable"
    let .ok (_,seed) := (Check.bind "r" ty).run { start with staticOnly := graph }
      | throw <| IO.userError "failed to bind the method receiver"
    for pos in [shared,⟨4289,4290⟩] do
      let body : SExpr := .mk (if graph then .int 1 else .set []) ⟨4294,4296⟩
      let arg : SExpr := .mk (.match_ (.mk (.int 2) ⟨4285,4286⟩)
        [.mk (pat "b" pos) body ⟨4289,4296⟩]) ⟨4279,4298⟩
      let call := fun args => _root_.Surface.Expr.mk (.method recv ⟨name,4265,4274⟩ args) ⟨4241,4299⟩
      let .ok (v,post) := (Check.exprAt 40 (call [.mk none arg]) none).run seed
        | throw <| IO.userError s!"method argument failed on {name}"
      unless v.ty == result && post.patternRoles.get? (none,0,4255,4256) == some (.bool,.binding) &&
          post.patternRoles.get? (none,0,pos.lo,pos.hi) ==
            some ((if pos.lo == shared.lo then .bool else .int),.binding) do
        throw <| IO.userError s!"receiver or argument recording changed on {name}"
      if name == "pick" then
        unless post.refs.get? "test" == some ["Bool::pick"] &&
            (Cx.forCall post 0 "test" "test").resAtRec 0 ⟨4265,4274⟩ == some (.fn "Bool::pick") do
          throw <| IO.userError "implicit self call lost the reference or resolution"
      let .error _ := (Check.exprAt 40 (call [.mk (some ⟨"n",4276,4277⟩) arg]) none).run seed
        | throw <| IO.userError s!"named argument accepted on {name}"
  IO.println "Checked receiver-first recording for builtin, implicit self and reachable arguments"

#eval show IO Unit from do
  let start : Check.St :=
    { units := #[default], model := default, record := true, within := some "test"
      callables := (({} : Std.HashMap String Check.Callable).insert "step"
        (.action [.set .int] .int)).insert "value" (.fn [.set .int] .int) }
  let call := fun (key : String) (pos : Span) args =>
    _root_.Surface.Expr.mk (.call (.mk (.path ⟨[⟨key,pos⟩],pos⟩) pos) args) ⟨pos.lo,4380⟩
  let pat := fun (n : String) (s : Span) => Pattern.mk (.path ⟨[⟨n,s⟩],s⟩) s
  let shared : Span := ⟨4320,4321⟩
  let arg : SExpr := .mk (.match_ (.mk (.bool true) ⟨4315,4319⟩)
    [.mk (pat "a" shared) (.mk (.set []) ⟨4325,4327⟩) ⟨4320,4327⟩]) ⟨4309,4329⟩
  for pos in [shared,⟨4360,4361⟩] do
    let target : SExpr := .mk (.match_ (.mk (.int 1) ⟨4355,4356⟩)
      [.mk (pat "b" pos) (.mk (.int 2) ⟨4365,4366⟩) ⟨4360,4366⟩]) ⟨4349,4368⟩
    for name in ["value","enabled","steps_to"] do
      let key := if name == "value" then name else "step"
      let inner := call key ⟨4302,4307⟩ [.mk none arg]
      let root := if name == "value" then inner else call name ⟨4292,4300⟩
        ([.mk none inner] ++ if name == "enabled" then [] else [.mk none target])
      let .ok (v,post) := (Check.exprAt 40 root none).run start
        | throw <| IO.userError s!"call failed on {name}"
      let expected := if pos.lo == shared.lo then some (Check.Ty.bool,Check.PatternRole.binding)
        else if name == "steps_to" then some (.int,.binding) else none
      unless v.ty == (if name == "value" then .int else .bool) &&
          post.refs.get? "test" == some [key] &&
          (Cx.forCall post 0 "test" "test").resAtRec 0 ⟨4302,4307⟩ == some (.fn key) &&
          post.patternRoles.get? (none,0,4320,4321) == some (.bool,.binding) &&
          post.patternRoles.get? (none,0,pos.lo,pos.hi) == expected do
        throw <| IO.userError s!"call resolution or argument order changed on {name}"
    let .error _ := (Check.exprAt 40 (call "enabled" ⟨4292,4300⟩
      [.mk none (call "value" ⟨4302,4307⟩ [.mk none arg])]) none).run start
      | throw <| IO.userError "enabled accepted an ordinary value call"
  IO.println "Checked value calls and action probes through arguments and steps_to targets"

#eval show IO Unit from do
  let named := fun (x : String) (s : Span) => Pattern.mk (.path ⟨[⟨x,s⟩],s⟩) s
  let pairPat := fun x y (k : Nat) =>
    Pattern.mk (.tuple [named x ⟨k+1,k+2⟩,named y ⟨k+3,k+4⟩]) ⟨k,k+5⟩
  let read := fun (x : String) (s outer : Span) =>
    _root_.Surface.Expr.mk (.path ⟨[⟨x,s⟩],s⟩) outer
  let slot : Span := ⟨36,37⟩
  let domain := read "s" slot ⟨35,38⟩
  for flag in [true,false] do
    let pair := fun (k : Nat) => _root_.Surface.Expr.mk (.tuple
      [.mk (.bool flag) ⟨k+1,k+6⟩,.mk (.bool (!flag)) ⟨k+7,k+12⟩]) ⟨k,k+13⟩
    for destruct in [true,false] do
      let el := if destruct then pair 11 else _root_.Surface.Expr.mk (.bool flag) ⟨11,16⟩
      let first : SBinder := .mk (named "s" ⟨4,5⟩)
        (.in_ (.mk (.set [.mk (.set [el]) ⟨10,25⟩]) ⟨9,26⟩)) ⟨4,26⟩
      let second : SBinder := .mk (if destruct then pairPat "x" "y" 28 else named "x" ⟨28,29⟩)
        (.in_ domain) ⟨28,38⟩
      let last : SBinder := if destruct then
          .mk (named "s" ⟨40,41⟩) (.in_ (.mk (.set [.mk (.bool (!flag)) ⟨50,55⟩]) ⟨49,56⟩)) ⟨40,56⟩
        else .mk (pairPat "z" "s" 40) (.in_ (.mk (.set [pair 50]) ⟨49,64⟩)) ⟨40,64⟩
      let make := fun x pos => _root_.Surface.Expr.mk
        (.quant (if destruct then .all else .exists_) [first,second,last]
          (.mk [] (read x pos ⟨66,69⟩) ⟨65,70⟩)) ⟨0,70⟩
      for mono in [true,false] do
        let start : Check.St :=
          { units := #[default], model := default, record := true, within := some "test", inMono := mono }
        let root := make "x" ⟨67,68⟩
        checkTyped root none (.bool flag) (start := start)
        checkTyped (make "s" ⟨67,68⟩) none (.bool (!flag)) (start := start)
        let .ok (_,post) := (Check.exprAt 32 root none).run start
          | throw <| IO.userError "local set domain did not check"
        let cx := Cx.forCall post 0 "test" "test"
        unless cx.resAtRec 0 slot == some (.local_ "s") && (cx.resAtRec 0 domain.sp).isNone do
          throw <| IO.userError "domain resolution lost its inner path span"
        let bad := make "x" slot
        let .ok (_,after) := (Check.exprAt 32 bad none).run start
          | throw <| IO.userError "domain resolution conflict did not reach the scanner"
        let scan : BodyLimits.ScanCx :=
          ⟨BodyStmt.scanCx (Cx.forCall after 0 "test" "test"),Thunk.mk fun _ => some start⟩
        let .error ⟨.limit .siteConflict,_,_,pos,_⟩ := BodyLimits.Failure.visit 1000 scan 16 (.value bad)
          | throw <| IO.userError "body read replaced the set domain resolution"
        unless pos == slot do
          throw <| IO.userError "wrong conflict span for a local set domain"
  IO.println "Checked local set domains through named and tuple binder suffixes and conflicting body reads"

#eval show IO Unit from do
  let pat := fun (x : String) (s : Span) => Pattern.mk (.path ⟨[⟨x,s⟩],s⟩) s
  let ref := fun (x : String) (pos sp : Span) =>
    _root_.Surface.Expr.mk (.path ⟨[⟨x,pos⟩],pos⟩) sp
  let first : SBinder := .mk (pat "x" ⟨4,5⟩)
    (.type (.mk (.path ⟨[⟨"Bool",8,12⟩],⟨8,12⟩⟩ []) ⟨8,12⟩)) ⟨4,12⟩
  let item := fun x y (k : Nat) pos => _root_.Surface.Binder.mk (pat x ⟨k,k+1⟩)
    (.in_ (.mk (.set [ref y pos ⟨k+6,k+9⟩]) ⟨k+5,k+10⟩)) ⟨k,k+10⟩
  let shared : Span := ⟨21,22⟩
  for all in [true,false] do
    let make := fun x pos => _root_.Surface.Expr.mk
      (.quant (if all then .all else .exists_)
        [first,item x "x" 14 shared,item "z" x 26 pos]
        (.mk [] (ref "z" ⟨39,40⟩ ⟨39,40⟩) ⟨38,41⟩)) ⟨0,41⟩
    for mono in [true,false] do
      let start : Check.St :=
        { units := #[default], model := default, record := true, within := some "test", inMono := mono }
      checkTyped (make "x" shared) none (.bool (!all)) (start := start)
      checkTyped (make "y" ⟨33,34⟩) none (.bool (!all)) (start := start)
      let conflict := make "y" shared
      let .ok (_,after) := (Check.exprAt 32 conflict none).run start
        | throw <| IO.userError "conflicting singleton reads failed before the scan"
      let scan : BodyLimits.ScanCx :=
        ⟨BodyStmt.scanCx (Cx.forCall after 0 "test" "test"),Thunk.mk fun _ => some start⟩
      let .error ⟨.limit .siteConflict,_,_,atName,_⟩ :=
          BodyLimits.Failure.visit 1000 scan 16 (.value conflict)
        | throw <| IO.userError "conflicting singleton reads passed the scan"
      unless atName == shared do
        throw <| IO.userError "singleton conflict reported at the wrong span"
  IO.println "Checked singleton local domains before shadowing and conflicting later domain reads"

#eval show IO Unit from do
  for x in ["x","self","(tuple)"] do
    let item := fun (k : Nat) (flag : Bool) =>
      let pos : Span := ⟨k,k+x.length⟩
      _root_.Surface.Binder.mk (.mk (.path ⟨[⟨x,pos⟩],pos⟩) pos)
        (.in_ (.mk (.set [.mk (.bool flag) ⟨k+12,k+17⟩]) ⟨k+11,k+18⟩)) ⟨k,k+18⟩
    let slot : Span := ⟨2,2+x.length⟩
    let read : SExpr := .mk (.path ⟨[⟨x,slot⟩],slot⟩) ⟨1,10⟩
    for mono in [false,true] do
      let start : Check.St :=
        { units := #[default], model := default, record := true, within := some "test", inMono := mono }
      for shadow in [false,true] do
        let bs := if shadow then [item 14 true,item 34 false] else [item 14 true]
        let e : SExpr := .mk (.setOf read bs none) ⟨0,53⟩
        checkTyped e none (.set [.bool (!shadow)]) (start := start)
        let .ok (_,post) := (Check.exprAt 32 e none).run start
          | throw <| IO.userError "local projection did not check"
        let cx := Cx.forCall post 0 "test" "test"
        unless cx.resAtRec 0 slot == some (.local_ x) && (cx.resAtRec 0 read.sp).isNone do
          throw <| IO.userError "projection lost the binder or recorded at the outer span"
  IO.println "Checked local singleton projections and shadowing of source and slot names"

#eval show IO Unit from do
  let slot : Span := ⟨2,3⟩
  let make := fun (x : String) (k : Nat) =>
    let pos : Span := ⟨k+7,k+8⟩
    let pat := Pattern.mk (.path ⟨[⟨x,pos⟩],pos⟩) pos
    let read := _root_.Surface.Expr.mk (.path ⟨[⟨x,slot⟩],slot⟩) ⟨k+1,k+4⟩
    let dom : SExpr := .mk (.set [.mk (.bool true) ⟨k+11,k+15⟩]) ⟨k+10,k+16⟩
    _root_.Surface.Expr.mk (.setOf read [.mk pat (.in_ dom) ⟨k+7,k+16⟩] none) ⟨k,k+17⟩
  let root := make "x" 0
  let .setOf read _ _ := root.k | throw <| IO.userError "missing projection"
  for mono in [true,false] do
    let start : Check.St :=
      { units := #[default], model := default, record := true, within := some "test", inMono := mono }
    let .ok (_,after) := (Check.exprAt 32 root none).run start
      | throw <| IO.userError "singleton did not check"
    let cx := Cx.forCall after 0 "test" "test"
    let scanner := fun (c : Cx) =>
      BodyLimits.ScanCx.mk (BodyStmt.scanCx c) (Thunk.mk fun _ => some start)
    let visit := fun n => BodyLimits.Failure.expected 999 (scanner cx) n read
    let translate := fun n => trAt n .empty (TypedTLA.TyEnv.extend (fun _ => none) (cx.name "x") .bool)
      (cx.bind "x") .bool read
    unless (visit 3).isOk && (translate 3).isOk do
      throw <| IO.userError "local projection needs more than three fuel"
    let .error ⟨.limit .bodyFuel,_,_,_,_⟩ := visit 2
      | throw <| IO.userError "projection scan missed the expected-type step"
    let .error msg := translate 2 | throw <| IO.userError "projection translated at two fuel"
    unless msg == exhausted do throw <| IO.userError s!"unexpected projection failure {msg}"
    let bad : SExpr := .mk (.tuple [root,make "y" 20]) ⟨0,38⟩
    let .ok (_,post) := (Check.exprAt 32 bad none).run start
      | throw <| IO.userError "projection conflict did not reach the scanner"
    let .error ⟨.limit .siteConflict,_,_,atName,_⟩ :=
        BodyLimits.Failure.visit 1000 (scanner (Cx.forCall post 0 "test" "test")) 16 (.value bad)
      | throw <| IO.userError "conflicting projection resolutions passed the scan"
    unless atName == slot do throw <| IO.userError "projection conflict lost its path span"
  IO.println "Checked local projection fuel at three and two and conflicting later reads"

#eval show IO Unit from do
  let path : _root_.Surface.Path := ⟨[⟨"x",2,3⟩],⟨2,3⟩⟩
  let value : SExpr := .mk (.path path) ⟨1,4⟩
  let pat := Pattern.mk (.path ⟨[⟨"x",9,10⟩],⟨9,10⟩⟩) ⟨9,10⟩
  let dom : SExpr := .mk (.set [.mk (.int 2) ⟨15,16⟩]) ⟨14,17⟩
  let e : SExpr := .mk (.setOf value [.mk pat (.in_ dom) ⟨9,17⟩] none) ⟨0,18⟩
  for mono in [true,false] do
    let start : Check.St :=
      { units := #[default], model := default, record := true, within := some "test", inMono := mono }
    let read := fun (st : Check.St) => (Cx.forCall st 0 "test" "test").wantAtRec 0 value.sp
    let .ok (_,plain) := (Check.exprAt 32 e none).run start
      | throw <| IO.userError "unhinted projection failed"
    unless (read plain).isNone do throw <| IO.userError "unhinted projection added a destination"
    let .ok (_,hinted) := (Check.exprAt 32 e (some (.set .nat))).run start
      | throw <| IO.userError "Nat projection failed"
    unless read hinted == some .nat do throw <| IO.userError "projection lost the Nat hint"
    let replay : SExpr := .mk e.k ⟨0,19⟩
    let (_,again) ← IO.ofExcept (((Check.exprAt 32 replay none).run hinted).mapError
      (fun err => s!"unhinted projection replay failed (mono={mono}) {err.msg}"))
    unless read again == some .nat do throw <| IO.userError "replay erased an earlier destination"
    let nat : _root_.Surface.TypeExpr := .mk (.path ⟨[⟨"Nat",35,38⟩],⟨35,38⟩⟩ []) ⟨35,38⟩
    let later : SExpr := .mk (.path ⟨[⟨"i",41,42⟩],⟨41,42⟩⟩) ⟨41,42⟩
    let block := _root_.Surface.Block.mk
      [.let_ (.mk (.path ⟨[⟨"set",21,24⟩],⟨21,24⟩⟩) ⟨21,24⟩) none e ⟨0,25⟩,
       .let_ (.mk (.path ⟨[⟨"i",25,26⟩],⟨25,26⟩⟩) ⟨25,26⟩) none (.mk (.int 4) ⟨27,28⟩) ⟨25,28⟩,
       .let_ (.mk (.path ⟨[⟨"n",32,33⟩],⟨32,33⟩⟩) ⟨32,33⟩) (some nat) later ⟨28,43⟩]
      (.mk (.bool true) ⟨44,48⟩) ⟨0,49⟩
    let .ok (_,post) := (Check.blockAt 32 block (some .bool)).run start
      | throw <| IO.userError "predicate with a later Nat conversion failed"
    let cx := Cx.forCall post 0 "test" "test"
    unless (read post).isNone && (cx.wantAtRec 0 e.sp).isNone &&
        cx.wantAtRec 0 later.sp == some .nat do
      throw <| IO.userError s!"wrong projection or later Nat conversion slot (mono={mono})"
  IO.println "Checked empty projection slots across a later Nat conversion in both recording modes"
  IO.println "Checked unhinted and Nat-hinted projections and preservation of a previous destination"

#eval show IO Unit from do
  let bind := fun (x : String) (n : Nat) (values : List SExpr) =>
    let atName : Span := ⟨n,n+1⟩
    _root_.Surface.Binder.mk (.mk (.path ⟨[⟨x,atName⟩],atName⟩) atName)
      (.in_ (.mk (.set values) ⟨n+4,n+16⟩)) ⟨n,n+16⟩
  let bs := [bind "x" 10 [.mk (.bool true) ⟨15,19⟩,.mk (.bool false) ⟨20,25⟩],
    bind "y" 30 [.mk (.bool false) ⟨35,40⟩],
    bind "x" 50 [.mk (.int 7) ⟨55,56⟩,.mk (.int 8) ⟨58,59⟩]]
  let read : SExpr := .mk (.path ⟨[⟨"x",⟨2,3⟩⟩],⟨2,3⟩⟩) ⟨1,4⟩
  let e : SExpr := .mk (.setOf read bs none) ⟨0,67⟩
  for mono in [false,true] do
    let start : Check.St :=
      { units := #[default], model := default, record := true, within := some "test", inMono := mono }
    checkTyped e none (.set [.int 7,.int 8]) 10 start
  IO.println "Checked three union binders with a change of layout at the shadowing binder and fuel 10"

#eval show IO Unit from do
  let bind := fun (x : String) (n : Nat) (flag : Bool) =>
    let atName : Span := ⟨n,n+1⟩
    _root_.Surface.Binder.mk (.mk (.path ⟨[⟨x,atName⟩],atName⟩) atName)
      (.in_ (.mk (.set [.mk (.bool flag) ⟨n+5,n+10⟩]) ⟨n+4,n+11⟩)) ⟨n,n+11⟩
  let read : SExpr := .mk (.path ⟨[⟨"x",⟨2,3⟩⟩],⟨2,3⟩⟩) ⟨1,4⟩
  for mono in [false,true] do
    let start : Check.St :=
      { units := #[default], model := default, record := true, within := some "test", inMono := mono }
    for shadow in [false,true] do
      let bs := [bind "x" 10 true,bind (if shadow then "x" else "y") 30 false,bind "z" 50 false]
      let e : SExpr := .mk (.setOf read bs none) ⟨0,62⟩
      checkTyped e none (.set [.bool (!shadow)]) (start := start)
  IO.println "Checked a projected Boolean through two later binders and a shadowing write"

#eval show IO Unit from do
  let path := fun (x : String) (s : Span) => _root_.Surface.Path.mk [⟨x,s⟩] s
  let pat := fun x s => Pattern.mk (.path (path x s)) s
  let read := fun x s => _root_.Surface.Expr.mk (.path (path x s)) s
  let dom : SExpr := .mk (.set [.mk (.int 7) ⟨21,22⟩]) ⟨20,23⟩
  let rhs : SExpr := .mk (.setOf (read "x" ⟨11,12⟩)
    [.mk (pat "x" ⟨15,16⟩) (.in_ dom) ⟨15,23⟩] none) ⟨10,24⟩
  let ss : List SStmt := [.let_ (pat "x" ⟨5,6⟩) none rhs ⟨1,25⟩,
    .let_ (pat "y" ⟨30,31⟩) none (read "x" ⟨34,35⟩) ⟨26,36⟩]
  for mono in [false,true] do
    let start : Check.St :=
      { units := #[default], model := default, record := true, within := some "test", inMono := mono }
    for (stmts,target) in [(ss.take 1,"x"),(ss,"y")] do
      for hit in [true,false] do
        let n : SExpr := .mk (.int (if hit then 7 else 8)) ⟨37,38⟩
        let tail : SExpr := .mk (.binary .in_ n (read target ⟨42,43⟩)) ⟨37,43⟩
        let .ok (_,post) := (Check.blockAt 32 (.mk stmts tail ⟨0,44⟩) (some .bool)).run start
          | throw <| IO.userError s!"projection let did not check before reading {target}"
        let cx := Cx.forCall post 0 "test" "test"
        unless cx.tyAtRec 0 ⟨11,12⟩ == some .int && cx.tyAtRec 0 ⟨42,43⟩ == some (.set .int) &&
            cx.tyAtRec 0 ⟨34,35⟩ == (if target == "y" then some (.set .int) else none) do
          throw <| IO.userError "the projected element and the bound set lost their distinct types"
        let .ok term := trBlock 999 .empty (fun _ => none) cx stmts tail
          | throw <| IO.userError "projected set unavailable in the let suffix"
        let .ok (.bool result) := TypedTLA.evalM elabCfg .empty (fun _ => none) term.tm.e
          | throw <| IO.userError "projection suffix did not evaluate to a Boolean"
        unless result == hit do throw <| IO.userError "membership used the wrong set after rebinding"
  IO.println "Checked projected set lets through same-name rebinding and a second statement"
  IO.println "Checked direct predicate returns from projected sets in both recording modes"

#eval show IO Unit from do
  let named := fun (x : String) (s : Span) => Pattern.mk (.path ⟨[⟨x,s⟩],s⟩) s
  let read : SExpr := .mk (.path ⟨[⟨"x",46,47⟩],⟨46,47⟩⟩) ⟨46,47⟩
  let typed : SBinder := .mk (named "x" ⟨5,6⟩)
    (.type (.mk (.path ⟨[⟨"Bool",8,12⟩],⟨8,12⟩⟩ []) ⟨8,12⟩)) ⟨5,12⟩
  let pat := Pattern.mk (.tuple [named "y" ⟨6,7⟩,named "x" ⟨9,10⟩]) ⟨5,11⟩
  let pair : SExpr := .mk (.tuple [.mk (.bool false) ⟨17,22⟩,.mk (.bool true) ⟨23,27⟩]) ⟨16,28⟩
  let tuple := fun item => _root_.Surface.Binder.mk pat
    (.in_ (.mk (.set [item]) ⟨15,29⟩)) ⟨5,29⟩
  let seed : Check.St :=
    { units := #[default], model := default, record := true, within := some "test" }
  for all in [true,false] do
    let make := fun binder => _root_.Surface.Expr.mk
      (.quant (if all then .all else .exists_) [binder] (.mk [] read ⟨45,48⟩)) ⟨0,48⟩
    checkTyped (make typed) none (.bool (!all)) 7
    checkTyped (make (tuple pair)) none (.bool true)
    let .error _ := (Check.exprAt 32 (make (tuple (.mk (.bool true) ⟨16,20⟩))) none).run seed
      | throw <| IO.userError "tuple binder accepted a scalar domain element"
    for flag in [true,false] do
      let tail : SExpr := .mk (.bool flag) ⟨46,51⟩
      let root : SExpr := .mk
        (.quant (if all then .all else .exists_) [typed] (.mk [] tail ⟨45,52⟩)) ⟨0,52⟩
      checkTyped root none (.bool flag) 6
    let path := fun x (s : Span) => _root_.Surface.Expr.mk (.path ⟨[⟨x,s⟩],s⟩) s
    let first : SStmt := .let_ (named "u" ⟨36,37⟩) none (path "x" ⟨40,41⟩) ⟨32,42⟩
    let names := Pattern.mk (.tuple [named "v" ⟨48,49⟩,named "w" ⟨51,52⟩]) ⟨47,53⟩
    let values : SExpr := .mk (.tuple [path "u" ⟨57,58⟩,path "y" ⟨60,61⟩]) ⟨56,62⟩
    let second : SStmt := .let_ names none values ⟨43,63⟩
    let withLets := fun last => _root_.Surface.Expr.mk
      (.quant (if all then .all else .exists_) [tuple pair]
        (.mk [first,second] (path last ⟨64,65⟩) ⟨31,66⟩)) ⟨0,66⟩
    checkTyped (withLets "v") none (.bool true) 12
    checkTyped (withLets "w") none (.bool false) 12
    let .error _ := (Check.exprAt 32 (withLets "missing") none).run seed
      | throw <| IO.userError "unbound quantifier tail passed after the tuple let"
  IO.println "Checked named and tuple lets in a renamed quantifier scope at twelve fuel"
  IO.println "Checked literal Boolean quantifier tails at the scoped fuel boundary"
  IO.println "Checked Boolean type domains and tuple binder projections"

#eval show IO Unit from do
  let seed : Check.St :=
    { units := #[default], model := default, record := true, within := some "test" }
  let named := fun (x : String) (s : Span) => Pattern.mk (.path ⟨[⟨x,s⟩],s⟩) s
  let first : SBinder := .mk (named "x" ⟨4,5⟩)
    (.in_ (.mk (.set [.mk (.bool true) ⟨10,14⟩]) ⟨9,15⟩)) ⟨4,15⟩
  let second := fun pos => _root_.Surface.Binder.mk (named "ys" ⟨17,19⟩)
    (.in_ (.mk (.set [.mk (.set [.mk (.int 1) pos]) ⟨24,27⟩,
      .mk (.set [.mk (.int 2) ⟨30,31⟩]) ⟨29,32⟩]) ⟨23,33⟩)) ⟨17,33⟩
  let member : SExpr := .mk (.binary .in_ (.mk (.int 1) ⟨36,37⟩)
    (.mk (.path ⟨[⟨"ys",41,43⟩],⟨41,43⟩⟩) ⟨41,43⟩)) ⟨36,43⟩
  for all in [true,false] do
    let make := fun pos => _root_.Surface.Expr.mk
      (.quant (if all then .all else .exists_) [first,second pos] (.mk [] member ⟨35,44⟩)) ⟨0,44⟩
    for mono in [true,false] do
      checkTyped (make ⟨25,26⟩) none (.bool (!all)) (start := { seed with inMono := mono })
    let .error err := (Check.exprAt 32 (make ⟨10,14⟩) none).run seed
      | throw <| IO.userError "nested set element replaced a Boolean at the same span"
    unless err.msg == "check: two expressions at this span have different types" do
      throw <| IO.userError s!"unexpected binder domain diagnostic {err.msg}"
  IO.println "Checked nested literal domains after a Boolean binder and conflicting element slots"

#eval show IO Unit from do
  let pos : Span := ⟨4,5⟩
  let bind := fun (x : String) (e : SExpr) (s : Span) =>
    _root_.Surface.Binder.mk (.mk (.path ⟨[⟨x,pos⟩],pos⟩) pos) (.in_ (.mk (.set [e]) s)) s
  let first := bind "x" (.mk (.bool false) ⟨10,15⟩) ⟨9,16⟩
  let make := fun item => _root_.Surface.Expr.mk
    (.quant .all [first,bind "y" item ⟨23,29⟩]
      (.mk [] (.mk (.path ⟨[⟨"x",32,33⟩],⟨32,33⟩⟩) ⟨32,33⟩) ⟨31,34⟩)) ⟨0,34⟩
  for mono in [false,true] do
    let seed : Check.St :=
      { units := #[default], model := default, record := true, within := some "test", inMono := mono }
    checkTyped (make (.mk (.bool true) ⟨24,28⟩)) none (.bool false) (start := seed)
    let clash := make (.mk (.int 1) ⟨24,25⟩)
    let .ok (_,st) := (Check.exprAt 32 clash none).run seed
      | throw <| IO.userError "pattern conflict did not reach the scanner"
    let c := Cx.forCall st 0 "test" "test"
    unless c.patTyRec 0 pos == some (if mono then .bool else .int) do
      throw <| IO.userError "unexpected surviving binder pattern type"
    let scan : BodyLimits.ScanCx := ⟨BodyStmt.scanCx c,Thunk.mk fun _ => some seed⟩
    let .error ⟨.limit .siteConflict,_,_,_,_⟩ :=
        BodyLimits.Failure.visit 1000 scan 16 (.value clash)
      | throw <| IO.userError "conflicting binder pattern escaped the site check"
  IO.println "Checked repeated Boolean binder pattern slots and conflicting ordinary and instance writes"

#eval show IO Unit from do
  let named := fun (x : String) (s : Span) => Pattern.mk (.path ⟨[⟨x,s⟩],s⟩) s
  let bind := fun (k : Nat) (x y : String) flag =>
    let pat := Pattern.mk (.tuple [named x ⟨k+1,k+2⟩,named y ⟨k+3,k+4⟩]) ⟨k,k+5⟩
    let pair : SExpr := .mk (.tuple [.mk (.bool flag) ⟨k+10,k+15⟩,
      .mk (.bool (!flag)) ⟨k+16,k+21⟩]) ⟨k+9,k+22⟩
    _root_.Surface.Binder.mk pat (.in_ (.mk (.set [pair]) ⟨k+8,k+23⟩)) ⟨k,k+23⟩
  let read := fun (x : String) (s : Span) => _root_.Surface.Expr.mk (.path ⟨[⟨x,s⟩],s⟩) s
  let body : SExpr := .mk (.binary .eq (read "x" ⟨58,59⟩) (read "z" ⟨63,64⟩)) ⟨58,64⟩
  for flag in [true,false] do
    let binders := [bind 4 "x" "y" true,bind 30 "z" "w" flag]
    let root : SExpr := .mk (.quant .all binders (.mk [] body ⟨57,65⟩)) ⟨0,65⟩
    checkTyped root none (.bool flag)
    let second := bind 30 "x" "z" flag
    let names := [bind 4 "x" "(tuple)" true,second]
    let test := fun tail => _root_.Surface.Expr.mk
      (.quant .exists_ names (.mk [] tail ⟨57,74⟩)) ⟨0,74⟩
    checkTyped (test (read "x" ⟨58,59⟩)) none (.bool flag)
    let alias : SExpr := .mk (.component (read "(tuple)" ⟨58,65⟩) 1 ⟨66,67⟩) ⟨58,67⟩
    checkTyped (test alias) none (.bool (!flag))
  IO.println "Checked quantified tuple shadowing and replacement of a tuple-named source local"
  IO.println "Checked successive tuple binders across renamed scopes"

#eval show IO Unit from do
  let seed : Check.St :=
    { units := #[default], model := default, record := true, within := some "test" }
  let name := fun (s : Span) => _root_.Surface.Path.mk [⟨"Box",s⟩] s
  let box := { seed with
    types := #[⟨"Box",.struct [⟨"n",.int⟩,⟨"flag",.bool⟩]⟩]
    typeUnits := #[0]
    names := seed.names.insert "Box" (.def_ 0) }
  let item : SExpr := .mk (.struct (name ⟨2951,2954⟩) []
    [(⟨"n",2956,2957⟩,some (.mk (.int 11) ⟨2959,2961⟩)),
     (⟨"flag",2963,2967⟩,some (.mk (.bool true) ⟨2969,2973⟩))] none) ⟨2951,2974⟩
  let write : SExpr := .mk (.int 42) ⟨2943,2945⟩
  let update := fun pos =>
    let arr : SExpr := .mk (.seq [item]) pos
    let base : SExpr := .mk (.index arr (.mk (.int 0) ⟨2976,2977⟩)) ⟨2950,2978⟩
    _root_.Surface.Expr.mk (.struct (name ⟨2935,2938⟩) []
      [(⟨"n",2940,2941⟩,some write)] (some base)) ⟨2935,2979⟩
  for mono in [false,true] do
    checkTyped (update ⟨2950,2975⟩) none (.pair (.int 42) (.bool true))
      (start := { box with inMono := mono })
  let .error err := (Check.exprAt 32 (update write.sp) none).run box
    | throw <| IO.userError "spread sequence reused the override's integer slot"
  unless err.msg == "check: two expressions at this span have different types" do
    throw <| IO.userError s!"unexpected spread conflict diagnostic {err.msg}"
  IO.println "Checked indexed spread bases after overrides and rejected nested slot conflicts"

#eval show IO Unit from do
  let seed : Check.St :=
    { units := #[default], model := default, record := true, within := some "test" }
  let name := fun (text : String) (s : Span) => _root_.Surface.Path.mk [⟨text,s⟩] s
  let bucket := { seed with
    types := #[⟨"Bucket",.struct [⟨"items",.set (.bv false 8)⟩]⟩]
    typeUnits := #[0]
    names := seed.names.insert "Bucket" (.def_ 0) }
  let spread := fun items => _root_.Surface.Expr.mk
    (.struct (name "Bucket" ⟨2310,2316⟩) [] []
      (some (.mk (.set items) ⟨2320,2326⟩))) ⟨2310,2327⟩
  checkTyped (spread []) none (.set []) (start := bucket)
  let .error _ := (Check.exprAt 32 (spread [.mk (.bitVec "1u8") ⟨2321,2324⟩]) none).run bucket
    | throw <| IO.userError "nonempty set checked as the nominal spread base"
  IO.println "Checked empty and nonempty set syntax at a one-field nominal spread base"
  let items : SExpr := .mk (.set [.mk (.int 7) ⟨2345,2346⟩,
    .mk (.int 255) ⟨2348,2351⟩]) ⟨2344,2352⟩
  let full : SExpr := .mk (.struct (name "Bucket" ⟨2330,2336⟩) []
    [(⟨"items",2338,2343⟩,some items)] none) ⟨2330,2353⟩
  let .ok (_,post) := (Check.exprAt 32 full none).run bucket
    | throw <| IO.userError "bit-vector set field failed to check"
  let cx := Cx.forCall post 0 "test" "test"
  unless (cx.wantAtRec 0 items.sp).isNone do
    throw <| IO.userError "unexpected conversion on the set field"
  let .ok ⟨.set (.bv .unsigned .w8),ordinary⟩ := tr 4 .empty (fun _ => none) cx items
    | throw <| IO.userError "ordinary set lost its element layout"
  let .ok expected := trAt 5 .empty (fun _ => none) cx (.set (.bv .unsigned .w8)) items
    | throw <| IO.userError "set elements failed at the larger list budget"
  unless ordinary.e == expected.e do
    throw <| IO.userError "expected-type set changed the field term"
  checkTyped full none (.set [.bv .unsigned .w8 (BitVec.ofNat 8 7),
    .bv .unsigned .w8 (BitVec.ofNat 8 255)]) (start := bucket)
  IO.println "Checked bit-vector set fields at ordinary and expected-type list budgets"
  let slot : Span := ⟨2382,2385⟩
  let old : SExpr := .mk (.path (name "old" slot)) ⟨2381,2386⟩
  let self : SExpr := .mk .selfValue ⟨2381,2385⟩
  let record := { seed with
    types := #[⟨"Box",.struct [⟨"n",.int⟩,⟨"flag",.bool⟩]⟩]
    typeUnits := #[0]
    names := seed.names.insert "Box" (.def_ 0)
    body := { ctx := .fn, hasSelf := true, selfTy := .def_ 0 } }
  for mono in [false,true] do
    let .ok (_,input) := (Check.bind "old" (.def_ 0)).run { record with inMono := mono }
      | throw <| IO.userError "could not bind the spread base"
    for (base,n) in [(old,19),(self,23)] do
      let update : SExpr := .mk (.struct (name "Box" ⟨2360,2363⟩) []
        [(⟨"flag",2366,2370⟩,some (.mk (.bool true) ⟨2372,2376⟩))] (some base)) ⟨2360,2388⟩
      let .ok (_,post) := (Check.exprAt 32 update none).run input
        | throw <| IO.userError "direct spread base failed to check"
      let c := Cx.forCall post 0 "test" "test"
      let a := c.name "previous"
      let b := c.name "receiver"
      let cx := { c.bindVar "old" a with self := some b }
      let scan := fun (cx : Cx) => BodyLimits.Failure.visit 1000
        ⟨BodyStmt.scanCx cx,Thunk.mk fun _ => some input⟩ 16 (.value update)
      let .ok () := scan cx | throw <| IO.userError "direct spread base failed to scan"
      unless cx.tyAtRec 0 base.sp == some (.def_ 0) && (cx.wantAtRec 0 base.sp).isNone do
        throw <| IO.userError "direct spread lost its nominal type"
      let env : TypedTLA.TyEnv := fun x =>
        if x == a || x == b then some (Front.tupTy [.int,.bool]) else none
      let .ok term := tr 16 .empty env cx update
        | throw <| IO.userError "direct spread failed to translate"
      let vals := fun x => if x == a then some (TypedTLA.Val.pair (.int 19) (.bool false))
        else if x == b then some (.pair (.int 23) (.bool false)) else none
      unless TypedTLA.evalM elabCfg .empty vals term.tm.e == .ok (.pair (.int n) (.bool true)) do
        throw <| IO.userError "spread confused the source bindings or dropped its override"
      if let .path _ := base.k then
        unless cx.resAtRec 0 slot == some (.local_ "old") && (cx.resAtRec 0 base.sp).isNone do
          throw <| IO.userError "spread read the outer expression as the name span"
        let .ok (_,conflict) := (Check.noteRes slot (.local_ "other")).run post
          | throw <| IO.userError "could not record a conflicting spread name"
        let .error ⟨.limit .siteConflict,0,"test",⟨2382,2385⟩,_⟩ := scan { cx with st := conflict }
          | throw <| IO.userError "spread scanner missed a conflict on the inner path"
  IO.println "Checked local and self spread bases after overrides and rejected conflicting path writes"
  let slot : Span := ⟨2402,2406⟩
  let outer : SExpr := .mk (.path (name "next" slot)) ⟨2401,2407⟩
  let receiver : SExpr := .mk .selfValue ⟨2401,2405⟩
  let .ok (_,start) := (Check.bind "next" .int).run
      { record with body := { ctx := .fn, hasSelf := true, selfTy := .int } }
    | throw <| IO.userError "could not bind the override"
  let .ok (_,start) := (Check.bind "prior" .int).run start
    | throw <| IO.userError "could not bind the computed spread input"
  for (field,pos,n) in [(outer,⟨2421,2426⟩,31),(receiver,⟨2421,2426⟩,37),(outer,slot,31)] do
    let inner : SExpr := .mk (.path (name "prior" pos)) ⟨2420,2427⟩
    let base : SExpr := .mk (.struct (name "Box" ⟨2411,2414⟩) []
      [(⟨"n",2416,2417⟩,some inner),(⟨"flag",2429,2433⟩,some (.mk (.bool true) ⟨2435,2439⟩))]
      none) ⟨2411,2440⟩
    let row : SExpr := .mk (.struct (name "Box" ⟨2392,2395⟩) []
      [(⟨"n",2398,2399⟩,some field)] (some base)) ⟨2392,2441⟩
    let .ok (_,post) := (Check.exprAt 32 row none).run start
      | throw <| IO.userError "computed spread with an explicit field failed to check"
    let c := Cx.forCall post 0 "test" "test"
    let cx := { (c.bind "next").bind "prior" with self := some (c.name "receiver") }
    let scan := BodyLimits.Failure.visit 1000
      ⟨BodyStmt.scanCx cx,Thunk.mk fun _ => some start⟩ 16 (.value row)
    if pos == slot then
      let .error ⟨.limit .siteConflict,0,"test",⟨2402,2406⟩,_⟩ := scan
        | throw <| IO.userError "later spread name masked the override resolution"
    else
      let .ok () := scan | throw <| IO.userError "distinct override and spread names failed to scan"
      let env : TypedTLA.TyEnv := fun x =>
        if [c.name "next",c.name "prior",c.name "receiver"].contains x then some .int else none
      let .ok term := tr 16 .empty env cx row
        | throw <| IO.userError "computed spread override failed to translate"
      let vals := fun x => if x == c.name "next" then some (TypedTLA.Val.int 31)
        else if x == c.name "receiver" then some (.int 37)
        else if x == c.name "prior" then some (.int 41) else none
      unless TypedTLA.evalM elabCfg .empty vals term.tm.e == .ok (.pair (.int n) (.bool true)) do
        throw <| IO.userError "computed spread captured the override or lost the inherited field"
  IO.println "Checked explicit local and self fields through a computed spread and a later name conflict"
  let small := { seed with
    types := #[⟨"Small",.struct [⟨"delta",.int⟩,⟨"code",.bv false 8⟩]⟩]
    typeUnits := #[0]
    names := seed.names.insert "Small" (.def_ 0) }
  let code := fun raw => _root_.Surface.Expr.mk (.struct (name "Small" ⟨2450,2455⟩) []
    [(⟨"code",2458,2462⟩,some (.mk (.bitVec raw) ⟨2464,2469⟩)),
     (⟨"delta",2471,2476⟩,some (.mk (.unary .neg (.mk (.int 9) ⟨2479,2480⟩)) ⟨2478,2480⟩))]
    none) ⟨2450,2482⟩
  checkTyped (code "255u8") none (.pair (.int (-9)) (.bv .unsigned .w8 (BitVec.ofNat 8 255)))
    (start := small)
  let bad := code "256u8"
  let .ok (_,post) := (Check.exprAt 32 bad none).run small
    | throw <| IO.userError "out-of-range field did not reach the digit scan"
  let c := Cx.forCall post 0 "test" "test"
  let .error ⟨.limit .bitDigits,0,"test",⟨2464,2469⟩,_⟩ := BodyLimits.Failure.visit 1000
      ⟨BodyStmt.scanCx c,Thunk.mk fun _ => some small⟩ 16 (.value bad)
    | throw <| IO.userError "out-of-range field escaped the digit limit"
  let .error _ := tr 16 .empty (fun _ => none) c bad
    | throw <| IO.userError "out-of-range field translated as a wrapped literal"
  IO.println "Checked negative Int and suffixed u8 fields and rejected an out-of-range magnitude"
  for (kind,ty,want) in
      [(ExprKind.tuple [],Check.Ty.tuple [],TypedTLA.Val.bool true),
       (.seq [],.seq .bool,.seq []),(.set [],.set (.bv false 8),.set []),
       (.set [],.map .int .bool,.map []),(.map [],.map .int .bool,.map [])] do
    let holder := { bucket with types := #[⟨"Bucket",.struct [⟨"items",ty⟩]⟩] }
    let row : SExpr := .mk (.struct (name "Bucket" ⟨2490,2496⟩) []
      [(⟨"items",2499,2504⟩,some (.mk kind ⟨2506,2508⟩))] none) ⟨2490,2510⟩
    checkTyped row none want (start := holder)
  IO.println "Checked empty tuple, sequence, set and both map syntaxes in explicit fields"
  let natural := { start with types := #[⟨"Box",.struct [⟨"n",.nat⟩]⟩] }
  for field in [outer,receiver] do
    let row : SExpr := .mk (.struct (name "Box" ⟨2392,2395⟩) []
      [(⟨"n",2398,2399⟩,some field)] none) ⟨2392,2409⟩
    let .ok (_,post) := (Check.exprAt 32 row none).run natural
      | throw <| IO.userError "converted scalar field failed to check"
    let c := Cx.forCall post 0 "test" "test"
    let cx := { c.bind "next" with self := some (c.name "receiver") }
    unless cx.wantAtRec 0 field.sp == some .nat do
      throw <| IO.userError "scalar field lost its Nat marker"
    let .ok () := BodyLimits.Failure.visit 1000
        ⟨BodyStmt.scanCx cx,Thunk.mk fun _ => some natural⟩ 16 (.value row)
      | throw <| IO.userError "recorded Nat field failed to scan"
    let env : TypedTLA.TyEnv := fun x =>
      if x == c.name "next" || x == c.name "receiver" then some .int else none
    let .ok term := tr 16 .empty env cx row
      | throw <| IO.userError "recorded Nat field failed to translate"
    let evalAt := fun n => TypedTLA.evalM elabCfg .empty
      (fun x => (env x).map (fun _ => .int n)) term.tm.e
    unless evalAt 0 == .ok (.int 0) && evalAt (-1) == .err do
      throw <| IO.userError "recorded Nat field changed the zero boundary"
  IO.println "Checked recorded Nat destinations on explicit local and self fields at zero and minus one"
  let last : SExpr := .mk .selfValue ⟨2540,2544⟩
  let values : List SExpr := [.mk (.int 7) ⟨2537,2538⟩,last]
  for (kind,ty,result,fuel) in
      [(ExprKind.seq values,Check.Ty.seq .nat,TypedTLA.Val.seq [.int 7,.int 2],10),
       (.set values,.set .nat,.set [.int 2,.int 7],10),
       (.tuple values,.tuple [.int,.nat],.pair (.int 7) (.int 2),9)] do
    let holder := { bucket with
      types := #[⟨"Bucket",.struct [⟨"items",ty⟩]⟩]
      body := { ctx := .fn, hasSelf := true, selfTy := .int } }
    let field : SExpr := .mk kind ⟨2536,2545⟩
    let row : SExpr := .mk (.struct (name "Bucket" ⟨2520,2526⟩) []
      [(⟨"items",2529,2534⟩,some field)] none) ⟨2520,2547⟩
    let .ok (_,post) := (Check.exprAt 32 row none).run holder
      | throw <| IO.userError "collection field failed its declared element type"
    let c := Cx.forCall post 0 "test" "test"
    let x := c.name "receiver"
    let cx := { c with self := some x }
    unless cx.wantAtRec 0 last.sp == some .nat && (cx.wantAtRec 0 field.sp).isNone do
      throw <| IO.userError "collection field misplaced the element conversion"
    let sc : BodyLimits.ScanCx := ⟨BodyStmt.scanCx cx,Thunk.mk fun _ => some holder⟩
    let .error ⟨.limit .bodyFuel,_,_,_,_⟩ := BodyLimits.Failure.visit 1000 sc (fuel-1) (.value row)
      | throw <| IO.userError "collection field skipped the last element charge"
    let .ok () := BodyLimits.Failure.visit 1000 sc fuel (.value row)
      | throw <| IO.userError "collection field charged the last element twice"
    let env : TypedTLA.TyEnv := fun y => if y == x then some .int else none
    let .error msg := tr (fuel-1) .empty env cx row
      | throw <| IO.userError "collection field translated below the element budget"
    unless msg == exhausted do throw <| IO.userError s!"unexpected collection refusal {msg}"
    let .ok term := tr fuel .empty env cx row
      | throw <| IO.userError "collection field failed at its scan budget"
    let evalAt := fun n => TypedTLA.evalM elabCfg .empty
      (fun y => if y == x then some (.int n) else none) term.tm.e
    unless evalAt 2 == .ok result && evalAt (-1) == .err do
      throw <| IO.userError s!"collection field changed the values or accepted a negative Nat {repr (evalAt 2)}"
  IO.println "Checked tuple, set and sequence fields at the last element conversion and fuel boundary"
  let indexed := { bucket with
    types := #[⟨"Bucket",.struct [⟨"items",.map .int .nat⟩,⟨"flag",.bool⟩]⟩]
    body := { ctx := .fn, hasSelf := true, selfTy := .int } }
  let key : SExpr := .mk .selfValue ⟨2572,2576⟩
  let value : SExpr := .mk .selfValue ⟨2578,2582⟩
  let entries : SExpr := .mk (.map
    [(.mk (.int 1) ⟨2566,2567⟩,.mk (.int 8) ⟨2569,2570⟩),(key,value)]) ⟨2565,2583⟩
  let base : SExpr := .mk (.struct (name "Bucket" ⟨2587,2593⟩) []
    [(⟨"items",2596,2601⟩,some (.mk (.map []) ⟨2603,2605⟩)),
     (⟨"flag",2607,2611⟩,some (.mk (.bool true) ⟨2613,2617⟩))] none) ⟨2587,2619⟩
  let update : SExpr := .mk (.struct (name "Bucket" ⟨2550,2556⟩) []
    [(⟨"items",2558,2563⟩,some entries)] (some base)) ⟨2550,2621⟩
  let .ok (_,post) := (Check.exprAt 32 update none).run indexed
    | throw <| IO.userError "map override failed to check"
  let c := Cx.forCall post 0 "test" "test"
  let x := c.name "receiver"
  let cx := { c with self := some x }
  unless cx.wantAtRec 0 value.sp == some .nat && (cx.wantAtRec 0 key.sp).isNone do
    throw <| IO.userError "map override confused the key and value destinations"
  let .ok () := BodyLimits.Failure.visit 1000
      ⟨BodyStmt.scanCx cx,Thunk.mk fun _ => some indexed⟩ 16 (.value update)
    | throw <| IO.userError "map override failed its scan"
  let env : TypedTLA.TyEnv := fun y => if y == x then some .int else none
  let .ok term := tr 16 .empty env cx update
    | throw <| IO.userError "map override failed under the base and entry bindings"
  let evalAt := fun n => TypedTLA.evalM elabCfg .empty
    (fun y => if y == x then some (.int n) else none) term.tm.e
  let .ok (.pair (.map rows) (.bool true)) := evalAt 2
    | throw <| IO.userError "map override lost its inherited flag"
  unless rows.length == 2 && rows.contains (.int 1,.int 8) && rows.contains (.int 2,.int 2) do
    throw <| IO.userError "map entry binding captured the receiver"
  unless evalAt 1 == .err && evalAt (-1) == .err do
    throw <| IO.userError "map override admitted a duplicate key or negative Nat value"
  IO.println "Checked map fields under a computed base and duplicate-key guard"
  let limits := { bucket with types := #[⟨"Bucket",.struct [⟨"items",.set .int⟩]⟩] }
  for closed in [false,true] do
    let span : SExpr := .mk (.range (.mk (.int 3) ⟨2646,2647⟩)
      (.mk (.int 4) ⟨2650,2651⟩) closed) ⟨2646,2651⟩
    let row : SExpr := .mk (.struct (name "Bucket" ⟨2630,2636⟩) []
      [(⟨"items",2639,2644⟩,some span)] none) ⟨2630,2653⟩
    let .ok (_,post) := (Check.exprAt 32 row none).run limits
      | throw <| IO.userError "range field failed to check at Set<Int>"
    let c := Cx.forCall post 0 "test" "test"
    let sc : BodyLimits.ScanCx := ⟨BodyStmt.scanCx c,Thunk.mk fun _ => some limits⟩
    let .error ⟨.limit .bodyFuel,_,_,_,_⟩ := BodyLimits.Failure.visit 1000 sc 6 (.value row)
      | throw <| IO.userError "range field skipped the endpoint charge"
    let .ok () := BodyLimits.Failure.visit 1000 sc 7 (.value row)
      | throw <| IO.userError "range field charged both operands cumulatively"
    let .error msg := tr 6 .empty (fun _ => none) c row
      | throw <| IO.userError "range field bypassed its endpoint budget"
    unless msg == exhausted do throw <| IO.userError s!"unexpected range field refusal {msg}"
    let .ok term := tr 7 .empty (fun _ => none) c row
      | throw <| IO.userError "range field failed at its scan budget"
    let want := if closed then [TypedTLA.Val.int 3,.int 4] else [.int 3]
    unless TypedTLA.evalM elabCfg .empty (fun _ => none) term.tm.e == .ok (.set want) do
      throw <| IO.userError "range field changed its upper bound"
  IO.println "Checked both range field endpoints at the shared operand budget"
  let branches := { bucket with
    types := #[⟨"Bucket",.struct [⟨"a",.int⟩,⟨"b",.int⟩]⟩] }
  let localBlock := fun (k : Nat) (n : Int) =>
    let pat := Pattern.mk (.path (name "x" ⟨k+5,k+6⟩)) ⟨k+5,k+6⟩
    let stmt : SStmt := .let_ pat none (.mk (.int n) ⟨k+9,k+11⟩) ⟨k+1,k+12⟩
    let pos : Span := ⟨k+13,k+14⟩
    _root_.Surface.Block.mk [stmt] (.mk (.path (name "x" pos)) pos) ⟨k,k+15⟩
  let left : SExpr := .mk (.block (localBlock 2726 17)) ⟨2726,2741⟩
  for flag in [false,true] do
    let right : SExpr := .mk (.if_ (.mk (.bool flag) ⟨2677,2682⟩) (localBlock 2683 11)
      (some (.mk (.block (localBlock 2704 13)) ⟨2704,2719⟩))) ⟨2674,2719⟩
    let row : SExpr := .mk (.struct (name "Bucket" ⟨2660,2666⟩) []
      [(⟨"b",2671,2672⟩,some right),(⟨"a",2722,2723⟩,some left)] none) ⟨2660,2743⟩
    checkTyped row none (.pair (.int 17) (.int (if flag then 11 else 13))) (start := branches)
  IO.println "Checked sibling block and conditional fields with separate local scopes"
  let sub : Span := ⟨2764,2773⟩
  let pair : SExpr := .mk (.tuple [.mk (.bool true) ⟨2765,2769⟩,.mk (.int 31) ⟨2770,2772⟩]) sub
  let component : SExpr := .mk (.component pair 1 ⟨2774,2775⟩) ⟨2764,2775⟩
  for keyed in [false,true] do
    for conflict in [false,true] do
      let elt : SExpr := .mk (.int 23) ⟨2788,2790⟩
      let kind := if keyed then ExprKind.map [(.mk (.bool true) ⟨2782,2786⟩,elt)] else .seq [elt]
      let target : SExpr := .mk kind (if conflict then sub else ⟨2781,2791⟩)
      let key : SExpr := .mk (if keyed then .bool true else .int 0) ⟨2792,2796⟩
      let index : SExpr := .mk (.index target key) ⟨2781,2797⟩
      let row : SExpr := .mk (.struct (name "Bucket" ⟨2750,2756⟩) []
        [(⟨"a",2761,2762⟩,some component),(⟨"b",2778,2779⟩,some index)] none) ⟨2750,2799⟩
      if conflict then
        let .error err := (Check.exprAt 32 row none).run branches
          | throw <| IO.userError "later index base masked a tuple projection slot"
        unless err.msg == "check: two expressions at this span have different types" do
          throw <| IO.userError s!"unexpected nested slot diagnostic {err.msg}"
      else
        checkTyped row none (.pair (.int 31) (.int 23)) (start := branches)
  IO.println "Checked nested projection and index slots across later fields and conflicting spans"
  let unaryRow := fun op arg => _root_.Surface.Expr.mk
    (.struct (name "Bucket" ⟨2810,2816⟩) []
      [(⟨"items",2819,2824⟩,some (.mk (.unary op (.mk arg ⟨2827,2833⟩)) ⟨2826,2833⟩))] none)
    ⟨2810,2835⟩
  let fieldState := fun ty => { bucket with types := #[⟨"Bucket",.struct [⟨"items",ty⟩]⟩] }
  checkTyped (unaryRow .not (.bool false)) none (.bool true) (start := fieldState .bool)
  checkTyped (unaryRow .neg (.unary .neg (.mk (.int 5) ⟨2828,2829⟩)))
    none (.int 5) (start := fieldState .int)
  let signed := fieldState (.bv true 8)
  checkTyped (unaryRow .neg (.bitVec "127i8")) none
    (.bv .signed .w8 (BitVec.ofNat 8 129)) (start := signed)
  checkTyped (unaryRow .neg (.int 128)) none
    (.bv .signed .w8 (BitVec.ofNat 8 128)) (start := signed)
  let .error tooSmall := (Check.exprAt 32 (unaryRow .neg (.int 129)) none).run signed
    | throw <| IO.userError "signed field admitted -129 at width eight"
  unless tooSmall.msg == "integer -129 does not fit in i8" do
    throw <| IO.userError s!"unexpected signed field diagnostic {tooSmall.msg}"
  for (op,arg) in [(_root_.Surface.UnaryOp.not,ExprKind.bitVec "1i8"),(.neg,.bitVec "__i8")] do
    let row := unaryRow op arg
    let post ← match (Check.exprAt 32 row none).run signed with
      | .ok (_,post) => pure post
      | .error err => throw <| IO.userError s!"unary field failed before scanning {err.msg}"
    let c := Cx.forCall post 0 "test" "test"
    let scan := BodyLimits.Failure.visit 1000
      ⟨BodyStmt.scanCx c,Thunk.mk fun _ => some signed⟩ 16 (.value row)
    match op,scan with
    | .not,.error ⟨.limit .bitNot,0,"test",⟨2826,2833⟩,_⟩
    | .neg,.error ⟨.limit .bitDigits,0,"test",⟨2827,2833⟩,_⟩ => pure ()
    | _,_ => throw <| IO.userError s!"unexpected unary field limit {repr scan}"
  IO.println "Checked unary fields, signed magnitudes and the bit-vector not limit"
  let binaryField := fun op l r => _root_.Surface.Expr.mk
    (.struct (name "Bucket" ⟨2840,2846⟩) []
      [(⟨"items",2849,2854⟩,some (.mk (.binary op l r) ⟨2856,2878⟩))] none) ⟨2840,2880⟩
  let five : SExpr := .mk (.int 5) ⟨2857,2858⟩
  let three : SExpr := .mk (.int 3) ⟨2861,2862⟩
  let two : SExpr := .mk (.int 2) ⟨2866,2867⟩
  let fixed : SExpr := .mk (.bitVec "5i8") ⟨2866,2869⟩
  let boolField := fieldState .bool
  checkTyped (binaryField .lt five fixed) none (.bool false) (start := boolField)
  checkTyped (binaryField .eq five fixed) none (.bool true) (start := boolField)
  checkTyped (binaryField .le three two) none (.bool false) (start := boolField)
  let chain := fun op => binaryField op (.mk (.binary op five three) ⟨2857,2862⟩) two
  checkTyped (chain .add) none (.int 10) (start := fieldState .int)
  checkTyped (chain .sub) none (.int 0) (start := fieldState .int)
  let one : SExpr := .mk (.seq [two]) ⟨2865,2868⟩
  checkTyped (binaryField .concat (.mk (.seq []) ⟨2857,2859⟩) one) none
    (.seq [.int 2]) (start := fieldState (.seq .int))
  let probe : SExpr := .mk (.bitVec "5i8") ⟨2857,2860⟩
  let high : SExpr := .mk (.int 5) ⟨2873,2874⟩
  checkTyped (binaryField .in_ probe (.mk (.set [three,high]) ⟨2860,2875⟩))
    none (.bool true) (start := boolField)
  for closed in [false,true] do
    checkTyped (binaryField .in_ five (.mk (.range three high closed) ⟨2861,2874⟩))
      none (.bool closed) (start := boolField)
  IO.println "Checked all six binary field paths including inferred widths and range membership"

private def checkLocalProjection (table : Check.St) (subject : SExpr) : IO Unit := do
  -- let p = ((3,7),true); let v = p.0; -(v.1)
  let inner : SExpr := .mk (.tuple [.mk (.int 3) ⟨21210,21211⟩,.mk (.int 7) ⟨21212,21213⟩])
    ⟨21209,21214⟩
  let pair : SExpr := .mk (.tuple [inner,.mk (.bool true) ⟨21215,21219⟩]) ⟨21208,21220⟩
  let first : SStmt := .let_ (.mk (.path ⟨[⟨"p",21204,21205⟩],⟨21204,21205⟩⟩)
    ⟨21204,21205⟩) none pair ⟨21200,21221⟩
  let p : SExpr := .mk (.path ⟨[⟨"p",21230,21231⟩],⟨21230,21231⟩⟩) ⟨21230,21231⟩
  let arg : SExpr := .mk (.component p 0 ⟨21232,21233⟩) ⟨21230,21233⟩
  let second : SStmt := .let_ (.mk (.path ⟨[⟨"v",21226,21227⟩],⟨21226,21227⟩⟩)
    ⟨21226,21227⟩) none arg ⟨21222,21234⟩
  let v : SExpr := .mk (.path ⟨[⟨"v",21236,21237⟩],⟨21236,21237⟩⟩) ⟨21236,21237⟩
  let index : Span := ⟨21238,21239⟩
  let value := fun (i : Nat) =>
    let tail : SExpr := .mk (.unary .neg (.mk (.component v i index) ⟨21236,21239⟩)) ⟨21235,21239⟩
    _root_.Surface.Expr.mk (.block (.mk [first,second] tail ⟨21199,21240⟩)) ⟨21199,21240⟩
  have _form : BodyStmt.Paths.ScopedDefinition (value 1) := by
    refine .block (.cons (.cons .nil)) ?_
    intro ns expr loc
    dsimp only [first,second] at loc
    cases loc with
    | first =>
      refine .inl (.tuple ?_)
      intro x mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with eq|eq <;> subst x
      · refine .tuple ?_
        intro y mem
        simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with eq|eq <;> subst y <;> exact .scalar .integer
      · exact .scalar .literal
    | later loc =>
      cases loc with
      | first => exact .inr (.component (.read List.mem_cons_self))
      | later loc =>
        cases loc
        exact .inr (.unary (.component (.read List.mem_cons_self)))
  let seed := { table with
    consts := table.consts.insert "N" ⟨default,0,some (value 1),0,false⟩
    constTys := table.constTys.insert "N" .int
    body := Check.freshBody (.const false), inMono := false, within := none }
  let .ok (_,assigned) := (Check.exprAt 48 (value 1) (some .int)).run seed
    | throw <| IO.userError "nested local tuple projections did not check"
  let back := { assigned with body := table.body, inMono := table.inMono, within := table.within }
  let cx := Cx.forCall back 0 "test" "test"
  unless cx.resAtRec 0 p.sp == some (.local_ "p") && cx.resAtRec 0 v.sp == some (.local_ "v") &&
      cx.tyAtRec 0 arg.sp == some (.tuple [.int,.int]) && cx.tyAtRec 0 v.sp == cx.tyAtRec 0 arg.sp do
    throw <| IO.userError "nested projection lost the local resolution or component layout"
  checkTyped subject none (.int (-7)) (start := back)
  let .error err := (Check.exprAt 48 (value 2) (some .int)).run seed
    | throw <| IO.userError "out-of-bounds local projection succeeded"
  unless err.span == index && err.msg.endsWith "has 2 components" do
    throw <| IO.userError s!"unexpected local projection diagnostic {err.msg}"
  IO.println "Checked nested tuple projections on two local constant bindings"
  -- Put the local read between two closed operands, then project it.
  let localV : SExpr := .mk (.path ⟨[⟨"v",21242,21243⟩],⟨21242,21243⟩⟩) ⟨21242,21243⟩
  let bindV : SStmt := .let_ (.mk (.path ⟨[⟨"v",21226,21227⟩],⟨21226,21227⟩⟩)
    ⟨21226,21227⟩) none (.mk (.int 7) ⟨21230,21231⟩) ⟨21222,21232⟩
  let mixed : SExpr := .mk (.tuple [.mk (.bool true) ⟨21236,21240⟩,localV,
    .mk (.int 11) ⟨21246,21248⟩]) ⟨21234,21249⟩
  let select : SExpr := .mk (.component mixed 1 ⟨21250,21251⟩) ⟨21234,21251⟩
  have _mixed : BodyStmt.Paths.LocalUse ["v"] select := by
    refine .component (.tuple ?_)
    intro x mem openTerm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with eq|eq|eq <;> subst x
    · exact (openTerm (.scalar .literal)).elim
    · exact .read List.mem_cons_self
    · exact (openTerm (.scalar .integer)).elim
  let block : SExpr := .mk (.block (.mk [bindV] select ⟨21221,21252⟩)) ⟨21221,21252⟩
  let mixedSeed := { seed with consts := table.consts.insert "N" ⟨default,0,some block,0,false⟩ }
  let .ok (_,checked) := (Check.exprAt 48 block (some .int)).run mixedSeed
    | throw <| IO.userError "local tuple element between closed siblings did not check"
  let final := { checked with body := table.body, inMono := table.inMono, within := table.within }
  let replay := Cx.forCall final 0 "test" "test"
  unless replay.resAtRec 0 localV.sp == some (.local_ "v") &&
      replay.tyAtRec 0 mixed.sp == some (.tuple [.bool,.int,.int]) do
    throw <| IO.userError "local tuple element lost its prefix or tuple layout"
  checkTyped subject none (.int 7) (start := final)
  IO.println "Checked a local read between closed tuple elements"

private def checkLocalUnary (table : Check.St) (subject : SExpr) : IO Unit := do
  -- Negate the first name in the second initializer, then read the
  -- second name under two more operators. Each read has its own prefix.
  for op in [_root_.Surface.UnaryOp.not,.neg] do
    let rhs : SExpr := match op with
      | .not => .mk (.bool false) ⟨21108,21113⟩
      | .neg => .mk (.int 6) ⟨21108,21109⟩
    let first : SStmt := .let_ (.mk (.path ⟨[⟨"x",21104,21105⟩],⟨21104,21105⟩⟩)
      ⟨21104,21105⟩) none rhs ⟨21100,21114⟩
    let x : SExpr := .mk (.path ⟨[⟨"x",21124,21125⟩],⟨21124,21125⟩⟩) ⟨21124,21125⟩
    let arg : SExpr := .mk (.unary op x) ⟨21123,21125⟩
    let second : SStmt := .let_ (.mk (.path ⟨[⟨"y",21119,21120⟩],⟨21119,21120⟩⟩)
      ⟨21119,21120⟩) none arg ⟨21115,21126⟩
    let y : SExpr := .mk (.path ⟨[⟨"y",21130,21131⟩],⟨21130,21131⟩⟩) ⟨21130,21131⟩
    let inner : SExpr := .mk (.unary op y) ⟨21129,21131⟩
    let tail : SExpr := .mk (.unary op inner) ⟨21127,21132⟩
    let value : SExpr := .mk (.block (.mk [first,second] tail ⟨21099,21133⟩)) ⟨21099,21133⟩
    have _form : BodyStmt.Paths.ScopedDefinition value := by
      refine .block (.cons (.cons .nil)) ?_
      intro ns expr loc
      dsimp only [first,second] at loc
      cases loc with
      | first =>
        cases op
        · exact .inl (.scalar .literal)
        · exact .inl (.scalar .integer)
      | later loc =>
        cases loc with
        | first => exact .inr (.unary (.read List.mem_cons_self))
        | later loc =>
          cases loc
          exact .inr (.unary (.unary (.read List.mem_cons_self)))
    let ty : Check.Ty := if op == .not then .bool else .int
    let seed := { table with
      consts := table.consts.insert "N" ⟨default,0,some value,0,false⟩
      constTys := table.constTys.insert "N" ty
      body := Check.freshBody (.const false), inMono := false, within := none }
    let .ok (_,assigned) := (Check.exprAt 48 value (some ty)).run seed
      | throw <| IO.userError "unary local reads did not check"
    let back := { assigned with body := table.body, inMono := table.inMono, within := table.within }
    let cx := Cx.forCall back 0 "test" "test"
    unless cx.resAtRec 0 x.sp == some (.local_ "x") && cx.resAtRec 0 y.sp == some (.local_ "y") &&
        [arg,inner,tail].all (fun e => cx.tyAtRec 0 e.sp == some ty) do
      throw <| IO.userError "a unary local operand lost its resolution or layout"
    checkTyped subject none (if op == .not then .bool true else .int (-6)) (start := back)
  IO.println "Checked unary local reads in both an inferred initializer and a nested block tail"

private def checkScopedRows (table : Check.St) (subject : SExpr) : IO Unit := do
  -- Both blocks bind x. The guard reads a Bool, the final alternative an Int.
  for (choose,wrap) in [(false,false),(false,true),(true,false)] do
    let localBlock := fun (rhs : SExpr) (p r b : Span) =>
      let binding : SStmt := .let_ (.mk (.path ⟨[⟨"x",p⟩],p⟩) p) none rhs ⟨p.lo,rhs.sp.hi⟩
      let read := _root_.Surface.Expr.mk (.path ⟨[⟨"x",r⟩],r⟩) r
      _root_.Surface.Expr.mk (.block (.mk [binding] read b)) b
    have localForm {rhs p r b} (h : BodyStmt.Paths.ProductDefinition rhs) :
        BodyStmt.Paths.ScopedDefinition (localBlock rhs p r b) := by
      refine .block (.cons .nil) ?_
      intro ns x loc
      cases loc with
      | first => exact .inl h
      | later rest =>
        cases rest
        exact .inr (.read List.mem_cons_self)
    let guard := localBlock (.mk (.bool choose) ⟨21020,21025⟩) ⟨21016,21017⟩ ⟨21027,21028⟩ ⟨21010,21029⟩
    let result := localBlock (.mk (.int 7) ⟨21052,21053⟩) ⟨21048,21049⟩ ⟨21055,21056⟩ ⟨21042,21058⟩
    let last : SExpr := if wrap then .mk (.block (.mk [] result ⟨21041,21059⟩)) ⟨21041,21059⟩ else result
    let yes := _root_.Surface.Block.mk [] (.mk (.int 3) ⟨21032,21033⟩) ⟨21030,21034⟩
    let nested : SExpr := .mk (.if_ guard yes (some last)) ⟨21007,21059⟩
    let value : SExpr := .mk (.if_ (.mk (.bool false) ⟨20991,20996⟩)
      (.mk [] (.mk (.int 1) ⟨20999,21000⟩) ⟨20997,21001⟩) (some nested)) ⟨20988,21059⟩
    have _form : BodyStmt.Paths.ScopedDefinition value := by
      have chain : BodyExpr.IfChain nested (#[(guard,yes)] ++ #[]) (#[⟨21007,21059⟩] ++ #[]) last :=
        .more (.last (by cases wrap <;> simp [last,result,localBlock,Expr.k]))
      refine .conditional chain .nil ?_ (.closed (.scalar .literal)) ?_ ?_ ?_ ?_
      · intro row mem
        simp at mem
        subst row
        exact .nil
      · intro ns x loc
        cases loc
        exact .inl (.scalar .integer)
      · intro row mem
        simp at mem
        subst row
        exact localForm (.scalar .literal)
      · intro row mem
        simp at mem
        subst row
        intro ns x loc
        cases loc
        exact .inl (.scalar .integer)
      · have eq : BodyExpr.ifElse last = result := by cases wrap <;> rfl
        rw [eq]
        exact localForm (.scalar .integer)
    let seed := { table with
      consts := table.consts.insert "N" ⟨default,0,some value,0,false⟩
      constTys := table.constTys.insert "N" .int
      body := Check.freshBody (.const false), inMono := false, within := none }
    let .ok (_,assigned) := (Check.exprAt 48 value (some .int)).run seed
      | throw <| IO.userError "scoped guard and alternative failed to check"
    let back := { assigned with body := table.body, inMono := table.inMono, within := table.within }
    let cx := Cx.forCall back 0 "test" "test"
    for (site,ty) in [(Span.mk 21027 21028,Check.Ty.bool),(⟨21055,21056⟩,.int)] do
      unless cx.resAtRec 0 site == some (.local_ "x") && cx.tyAtRec 0 site == some ty do
        throw <| IO.userError s!"wrong local in conditional at {site.lo}"
    unless cx.tyAtRec 0 result.sp == some .int && (!wrap || (cx.tyAtRec 0 last.sp).isNone) do
      throw <| IO.userError "only the empty alternative wrapper should be peeled"
    checkTyped subject none (.int (if choose then 3 else 7)) (start := back)
  IO.println "Checked separate local scopes for a nested constant guard and its final alternative"

private def checkPathFields (table : Check.St) (genericDef : _root_.Surface.TypeItem)
    (member val keyExpr tag : SExpr) : IO Unit := do
  let name := fun (text : String) (s : Span) => _root_.Surface.Path.mk [⟨text,s⟩] s
  let withGeneric := { table with genericTypes := table.genericTypes.insert "Maybe" (genericDef,0) }
  let .ok (_,warm) := (Check.exprAt 32 member none).run withGeneric
    | throw <| IO.userError "failed to instantiate the generic field type"
  let .ok (_,warm) := (Check.exprAt 32 val none).run warm
    | throw <| IO.userError "failed to stamp the field constant"
  -- Return the subject from an irrefutable arm so that the result
  -- distinguishes the two constructor indices, even on a cache hit.
  let matched := fun (subject : SExpr) =>
    let binder := Pattern.mk (.path (name "picked" ⟨1820,1826⟩)) ⟨1820,1826⟩
    let read := _root_.Surface.Expr.mk (.path (name "picked" ⟨1830,1836⟩)) ⟨1829,1837⟩
    _root_.Surface.Expr.mk (.match_ subject [.mk binder read ⟨1820,1837⟩]) ⟨1615,1839⟩
  checkTyped (matched tag) none (.inr (.bool false)) (start := table)
  for input in [withGeneric,warm] do
    checkTyped (matched member) none (.inl (.bool false)) (start := input)
  checkTyped (matched keyExpr) none (.bool true) (start := warm)
  -- A byte literal in the caller occupies the assignment's span.
  -- Reading 300 there would fail its fixed-width check.
  let shared : Span := ⟨1850,1853⟩
  let number : SExpr := .mk (.int 300) shared
  let nameN : SExpr := .mk (.path (name "N" ⟨1861,1862⟩)) ⟨1860,1863⟩
  -- R elaborates N before N's own turn. Inserting R must retain
  -- both the earlier K and the recursively computed N.
  let zero : SExpr := .mk (.int 0) ⟨1893,1894⟩
  let intAnn : _root_.Surface.TypeExpr := .mk (.path (name "Int" ⟨1844,1847⟩) []) ⟨1844,1847⟩
  let nItem : _root_.Surface.ConstItem := ⟨⟨"N",1841,1842⟩,intAnn,some number,⟨1841,1853⟩⟩
  let rItem : _root_.Surface.ConstItem := ⟨⟨"R",1890,1891⟩,
    .mk (.range zero nameN true) ⟨1893,1899⟩,none,⟨1890,1899⟩⟩
  let kItem : _root_.Surface.ConstItem := ⟨⟨"K",1900,1901⟩,
    .mk (.path (name "Bool" ⟨1903,1907⟩) []) ⟨1903,1907⟩,none,⟨1900,1907⟩⟩
  let start := { table with
    inMono := false, within := none, constTys := {}
    consts := ((table.consts.insert "K" ⟨kItem,0,none,0,false⟩).insert "R"
      ⟨rItem,0,none,0,false⟩).insert "N" ⟨nItem,0,some number,0,false⟩
    constOrder := ["K","R","N"] }
  let .ok (.bool,first) := (Check.constTyAt 32 "K" kItem.name.span).run start
    | throw <| IO.userError "initial constant type did not check"
  let .ok (rangeTy,second) := (Check.constTyAt 32 "R" rItem.name.span).run first
    | throw <| IO.userError "constant range bound did not elaborate N"
  let .range .. := rangeTy | throw <| IO.userError "expected a range constant type"
  let .ok ([],both) := Check.defineConsts.run start
    | throw <| IO.userError "nested declaration order failed in defineConsts"
  for post in [second,both] do
    unless post.constTys.get? "K" == some .bool && post.constTys.get? "N" == some .int &&
        post.constTys.get? "R" == some rangeTy && post.constStack.isEmpty do
      throw <| IO.userError "constant type cache lost an earlier, recursive or outer entry"
  let flag : SExpr := .mk (.bool true) ⟨1912,1916⟩
  let once : SExpr := .mk (.unary .not flag) ⟨1911,1916⟩
  let twice : SExpr := .mk (.unary .not once) ⟨1910,1916⟩
  for (value,answer,budget) in [(once,false,8),(twice,true,10)] do
    let setup := { table with
      body := Check.freshBody (.const false), inMono := false, within := none
      consts := table.consts.insert "N" ⟨default,0,some value,0,false⟩
      constTys := table.constTys.insert "N" .bool }
    let .ok (_,assigned) := (Check.exprAt 32 value (some .bool)).run setup
      | throw <| IO.userError "Boolean constant assignment failed to check"
    let back := { assigned with body := table.body, inMono := table.inMono, within := table.within }
    let cx := Cx.forCall back 0 "test" "test"
    unless cx.tyAtRec 0 flag.sp == some .bool && cx.tyAtRec 0 once.sp == some .bool do
      throw <| IO.userError "Boolean constant lost a nested operand recording"
    checkTyped (matched nameN) none (.bool answer) budget (start := back)
  IO.println "Checked nested Boolean constant negation and both operand budgets"
  -- Both owners export shared. Only the assignment's expected type
  -- distinguishes the two indices. The second base is a synthetic offset.
  let label : Span := ⟨1881,1887⟩
  let atom : SExpr := .mk (.path (name "shared" label)) ⟨1880,1888⟩
  let colors := ["shared","red"]
  let shapes := ["square","circle","shared"]
  let model := { table with
    types := #[⟨"Color",.atoms colors⟩,⟨"Shape",.atoms shapes⟩]
    typeUnits := #[0,0], ctors := {}
    atoms := table.atoms.insert "shared" [(0,0),(1,2)]
    body := Check.freshBody (.const true), inMono := false, within := none
    consts := table.consts.insert "N" ⟨default,0,some atom,0,true⟩ }
  let .error _ := (Check.exprAt 32 atom none).run model
    | throw <| IO.userError "ambiguous atom accepted without a type"
  let .error _ := (Check.exprAt 32 atom (some (.def_ 1))).run
      { model with body := Check.freshBody (.const false) }
    | throw <| IO.userError "spec constant accepted a model atom"
  for (id,index,base) in [(0,0,0),(1,2,0),(1,2,6)] do
    let setup := { model with
      atomBases := if base == 0 then [] else [(shapes,base)]
      constTys := model.constTys.insert "N" (.def_ id) }
    let .ok (_,assigned) := (Check.exprAt 32 atom (some (.def_ id))).run setup
      | throw <| IO.userError "model atom assignment failed to check"
    let back := { assigned with body := table.body, inMono := table.inMono, within := table.within }
    let cx := Cx.forCall back 0 "test" "test"
    unless cx.resAtRec 0 label == some (.atom id index) &&
        (cx.resAtRec 0 atom.sp).isNone && cx.tyAtRec 0 atom.sp == some (.def_ id) do
      throw <| IO.userError "atom assignment lost its owner, index or expression span"
    checkTyped (matched nameN) none (.atom (base + index)) 7 (start := back)
  -- Both assignments are ordinary, including when the subject is specialized.
  -- Quiet is the second branch, Absent is the first in a cached instance.
  let members : List (SExpr × Nat × Nat × TypedTLA.Val) :=
    [(tag,0,1,.inr (.bool false)),(member,1,0,.inl (.bool false))]
  for (value,id,index,answer) in members do
    let setup := { warm with
      inMono := false, within := none
      resAt := {}, monoRes := {}, tyAt := {}, monoTy := {}
      consts := warm.consts.insert "N" ⟨default,0,some value,0,false⟩
      constTys := warm.constTys.insert "N" (.def_ id) }
    let .ok (_,assigned) := (Check.exprAt 32 value (some (.def_ id))).run setup
      | throw <| IO.userError "nullary assignment failed to check"
    let back := { assigned with inMono := warm.inMono, within := warm.within }
    let cx := Cx.forCall back 0 "test" "test"
    let pos := match value.k with
      | .path p | .genericPath p .. => p.span
      | _ => value.sp
    unless pos != value.sp && cx.resAtRec 0 pos == some (.ctor (.def_ id) index)
        && cx.tyAtRec 0 value.sp == some (.def_ id) do
      throw <| IO.userError "nullary assignment confused the name and type spans"
    checkTyped (matched nameN) none answer 7 (start := back)
  let .ok (_,caller) := (Check.exprAt 32 (.mk (.int 3) shared) (some (.bv true 8))).run warm
    | throw <| IO.userError "constant caller byte failed to check"
  for ty in [Check.Ty.int,.nat] do
    let label := if ty == .nat then "Nat" else "Int"
    let ann : _root_.Surface.TypeExpr := .mk (.path (name label ⟨1844,1847⟩) []) ⟨1844,1847⟩
    let item : _root_.Surface.ConstItem := ⟨⟨"N",1841,1842⟩,ann,some number,⟨1841,1853⟩⟩
    let cold := { caller with
      units := #[default,default], cur := 1, inMono := false, within := none
      consts := caller.consts.insert "N" ⟨item,0,some number,1,false⟩
      constTys := {} }
    let lookup := Check.constTyAt 1 "N" item.name.span
    let .error _ := lookup.run cold
      | throw <| IO.userError "cold constant type skipped its annotation"
    let .ok (first,ready) := (Check.constTyAt 32 "N" item.name.span).run cold
      | throw <| IO.userError "constant type did not elaborate"
    let .ok (again,home) := lookup.run ready
      | throw <| IO.userError "cached constant type repeated its annotation"
    unless first == ty && again == ty && ready.constTys.get? "N" == some ty
        && home.constTys.get? "N" == some ty do
      throw <| IO.userError "constant type pass lost its cache entry"
    let .ok (_,assigned) := (Check.exprAt 32 number (some ty)).run home
      | throw <| IO.userError "constant assignment failed to check"
    let back := { assigned with cur := 0, inMono := warm.inMono, within := warm.within }
    let cx := Cx.forCall back 0 "test" "test"
    unless cx.tyAtRec 0 shared == some (.bv true 8) && bvAt cx shared == some (.signed,.w8)
        && (bvAt { cx with unit := 1 } shared).isNone do
      throw <| IO.userError "the distinct constant units lost their conflicting layouts"
    unless (cx.wantAtRec 1 shared).isNone do
      throw <| IO.userError "ordinary literal unexpectedly consumed a conversion step"
    checkTyped (matched nameN) none (.int 300) 6 (start := back)
    -- The checker narrows a Nat literal in place. Exercise the
    -- separate recorded-conversion branch with an explicit slot.
    let marked := { back with wantAt := back.wantAt.insert (1,shared.lo,shared.hi) .nat }
    checkTyped (matched nameN) none (.int 300) 7 (start := marked)
  -- A (unit 2) reads B (unit 0), which reads N (unit 1).
  -- Only the Int-to-Nat read of N installs a conversion.
  let nameA : SExpr := .mk (.path (name "A" ⟨1811,1812⟩)) ⟨1810,1813⟩
  let nameB : SExpr := .mk (.path (name "B" ⟨1801,1802⟩)) ⟨1800,1803⟩
  for ty in [Check.Ty.int,.nat] do
    let setup := { caller with
      units := #[default,default,default], cur := 1, inMono := false, within := none
      consts := ((caller.consts.insert "N" ⟨default,0,some number,1,false⟩).insert "B"
        ⟨default,0,some nameN,0,false⟩).insert "A" ⟨default,0,some nameB,2,false⟩
      constTys := ((caller.constTys.insert "N" .int).insert "B" ty).insert "A" ty }
    let .ok (_,n) := (Check.exprAt 32 number (some .int)).run setup
      | throw <| IO.userError "nested constant literal failed to check"
    let .ok (_,b) := (Check.exprAt 32 nameN (some ty)).run { n with cur := 0 }
      | throw <| IO.userError "inner constant path failed to check"
    let .ok (_,a) := (Check.exprAt 32 nameB (some ty)).run { b with cur := 2 }
      | throw <| IO.userError "outer constant path failed to check"
    let back := { a with cur := 0, inMono := warm.inMono, within := warm.within }
    let .ok (_,post) := (Check.exprAt 32 (matched nameA) none).run back
      | throw <| IO.userError "constant chain match failed to check"
    let cx := Cx.forCall post 0 "test" "test"
    unless cx.resAtRec 2 ⟨1801,1802⟩ == some (.const "B") &&
        cx.resAtRec 0 ⟨1861,1862⟩ == some (.const "N") &&
        cx.wantAtRec 0 nameN.sp == (if ty == .nat then some .nat else none) do
      throw <| IO.userError "nested constant lost its resolution or conversion"
    -- The expected type comes from the value pass. The operand keeps
    -- its Int source when B checks it against Nat.
    for (key,u,site,source) in [("A",0,nameA.sp,ty),("B",2,nameB.sp,ty),("N",0,nameN.sp,.int)] do
      unless post.constTys.get? key == some source && cx.tyAtRec u site == some source do
        throw <| IO.userError s!"constant {key} lost its checked source or cached type"
    unless n.constTys.get? "B" == some ty && cx.tyAtRec 0 nameN.sp == some .int &&
        cx.tyAtRec 2 nameB.sp == some ty &&
        (cx.tyAtRec 0 nameN.sp >>= Front.lay post Front.layDepth) ==
          (n.constTys.get? "B" >>= Front.lay post Front.layDepth) do
      throw <| IO.userError "constant assignment and caller disagree on the layout"
    checkTyped (matched nameA) none (.int 300) (if ty == .nat then 15 else 14) (start := back)
    let busy := { cx with consts := ["N"] }
    let .error "translator: the constant N needs itself" :=
        tr 24 .empty (fun _ => none) busy (matched nameA)
      | throw <| IO.userError "nested constant discarded the inherited stack"
    let .error ⟨.limit .constantCycle,0,_,⟨1861,1862⟩,_⟩ :=
        BodyLimits.Failure.visit 1000 ⟨BodyStmt.scanCx busy,Thunk.mk fun _ => some back⟩
          24 (.value (matched nameA))
      | throw <| IO.userError "scanner missed the nested constant cycle site"
  for (kind,ty,answer) in
      [(ExprKind.tuple [],Check.Ty.tuple [],TypedTLA.Val.bool true),
       (.seq [],.seq .bool,.seq []),(.set [],.set (.bv true 8),.set []),
       (.set [],.map .int .bool,.map []),(.map [],.map .int .bool,.map [])] do
    let value : SExpr := .mk kind ⟨1877,1879⟩
    let setup := { table with
      body := Check.freshBody (.const false), inMono := false, within := none
      consts := table.consts.insert "N" ⟨default,0,some value,0,false⟩
      constTys := table.constTys.insert "N" ty }
    let .ok (_,assigned) := (Check.exprAt 32 value (some ty)).run setup
      | throw <| IO.userError "empty constant failed to check at its declared type"
    let back := { assigned with body := table.body, inMono := table.inMono, within := table.within }
    let subject := matched nameN
    let .ok (_,post) := (Check.exprAt 32 subject none).run back
      | throw <| IO.userError "match on empty constant did not check"
    let cx := Cx.forCall post 0 "test" "test"
    let scan := fun fuel => BodyLimits.Failure.visit 1000
      ⟨BodyStmt.scanCx cx,Thunk.mk fun _ => some back⟩ fuel (.value subject)
    let .error ⟨.limit .bodyFuel,_,_,_,_⟩ := scan 6
      | throw <| IO.userError "empty constant skipped the terminator budget"
    let .ok () := scan 7 | throw <| IO.userError "empty constant scan exceeded seven fuel"
    let .ok result := tr 7 .empty (fun _ => none) cx subject
      | throw <| IO.userError "empty constant translation exceeded seven fuel"
    let .ok actual := TypedTLA.evalM elabCfg .empty (fun _ => none) result.tm.e
      | throw <| IO.userError "empty constant did not evaluate"
    unless actual == answer && some result.ty == Front.lay post Front.layDepth ty do
      throw <| IO.userError "empty constant lost its assigned collection type or value"
  -- The translator folds the suffixed operand. The scanner still
  -- charges the child's site, where malformed digits must be rejected.
  for (raw,valid) in [("5i8",true),("__i8",false)] do
    let digits : SExpr := .mk (.bitVec raw) ⟨1891,1895⟩
    let signed : SExpr := .mk (.unary .neg digits) ⟨1890,1895⟩
    let doubled : SExpr := .mk (.unary .neg signed) ⟨1889,1895⟩
    for (value,fuel,expectedBits) in [(signed,7,251),(doubled,9,5)] do
      let setup := { table with
        consts := table.consts.insert "N" ⟨default,0,some value,0,false⟩
        constTys := table.constTys.insert "N" (.bv true 8)
        body := Check.freshBody (.const false), inMono := false, within := none }
      let .ok (_,assigned) := (Check.exprAt 32 value (some (.bv true 8))).run setup
        | throw <| IO.userError "suffixed minus constant failed before digit validation"
      let back := { assigned with body := table.body, inMono := table.inMono, within := table.within }
      let subject := matched nameN
      let .ok (_,post) := (Check.exprAt 32 subject none).run back
        | throw <| IO.userError "match on suffixed minus constant did not check"
      let cx := Cx.forCall post 0 "test" "test"
      let scan := fun fuel => BodyLimits.Failure.visit 1000
        ⟨BodyStmt.scanCx cx,Thunk.mk fun _ => some back⟩ fuel (.value subject)
      let term := fun fuel => tr fuel .empty (fun _ => none) cx subject
      if valid then
        let .error ⟨.limit .bodyFuel,_,_,⟨1891,1895⟩,_⟩ := scan (fuel-1)
          | throw <| IO.userError "suffixed constant skipped the operand budget"
        let .ok () := scan fuel | throw <| IO.userError "suffixed constant needed extra fuel"
        let .error msg := term (fuel-2) | throw <| IO.userError "suffixed constant skipped the sign"
        unless msg == exhausted do throw <| IO.userError "unexpected failure below the signed operand budget"
        let .ok result := term (fuel-1) | throw <| IO.userError "suffixed constant did not fold"
        let .ok (.bv .signed .w8 bits) := TypedTLA.evalM elabCfg .empty (fun _ => none) result.tm.e
          | throw <| IO.userError "suffixed constant lost its width"
        unless bits == BitVec.ofNat 8 expectedBits do throw <| IO.userError "suffixed constant lost its sign"
      else
        let .error ⟨.limit .bitDigits,_,_,⟨1891,1895⟩,_⟩ := scan fuel
          | throw <| IO.userError "suffixed constant hid the invalid digit site"
        let .error _ := term fuel | throw <| IO.userError "suffixed constant accepted missing digits"
  let magnitude : SExpr := .mk (.int 128) ⟨1871,1874⟩
  let minimum : SExpr := .mk (.unary .neg magnitude) ⟨1870,1874⟩
  let doubled : SExpr := .mk (.unary .neg minimum) ⟨1869,1874⟩
  let tripled : SExpr := .mk (.unary .neg doubled) ⟨1868,1874⟩
  let negZero : SExpr := .mk (.unary .neg (.mk (.int 0) ⟨1871,1872⟩)) ⟨1870,1872⟩
  let negProduct (x : SExpr) : SExpr := .mk (.unary .neg
    (.mk (.binary .mul x (.mk (.int 4) ⟨1887,1888⟩)) ⟨1881,1889⟩)) ⟨1880,1889⟩
  let intProduct := negProduct (.mk (.int 3) ⟨1882,1883⟩)
  let signedProduct := negProduct (.mk (.bitVec "3i8") ⟨1882,1885⟩)
  have _int : BodyStmt.Paths.ProductDefinition intProduct :=
    .minus (.binary (.scalar .integer) (.scalar .integer))
  have _signed : BodyStmt.Paths.ProductDefinition signedProduct :=
    .minus (.binary (.scalar .digits) (.scalar .integer))
  let wrapTail (x : SExpr) : SExpr := .mk (.block (.mk [] x ⟨1878,1891⟩)) ⟨1878,1891⟩
  let hinted := wrapTail (.mk (.int 127) ⟨1880,1883⟩)
  have _hint : BodyStmt.Paths.ProductDefinition hinted := .tailBlock (.scalar .integer)
  have _wrap : BodyStmt.Paths.ProductDefinition (wrapTail signedProduct) := .tailBlock _signed
  let samples : List (SExpr × Check.Ty × TypedTLA.Val × Nat) := [
    (negZero,.int,.int 0,6),
    (wrapTail intProduct,.int,.int (-12),13),
    (wrapTail signedProduct,.bv true 8,.bv .signed .w8 (BitVec.ofNat 8 244),13),
    (hinted,.bv true 8,.bv .signed .w8 (BitVec.ofNat 8 127),8),
    (intProduct,.int,.int (-12),11),
    (signedProduct,.bv true 8,.bv .signed .w8 (BitVec.ofNat 8 244),11),
    (.mk (.int 127) ⟨1871,1874⟩,.bv true 8,.bv .signed .w8 (BitVec.ofNat 8 127),5),
    (minimum,.bv true 8,.bv .signed .w8 (BitVec.ofNat 8 128),5),
    (minimum,.int,.int (-128),6),
    (doubled,.int,.int 128,8),(tripled,.int,.int (-128),10),
    (.mk (.bitVec "255u8") ⟨1871,1876⟩,.bv false 8,.bv .unsigned .w8 (BitVec.ofNat 8 255),6)]
  for (value,ty,answer,fuel) in samples do
    let start := { warm with
      consts := warm.consts.insert "N" ⟨default,0,some value,0,false⟩
      constTys := warm.constTys.insert "N" ty
      inMono := false, within := none }
    let .ok (_,stamped) := (Check.exprAt 32 value (some ty)).run start
      | throw <| IO.userError "numeric constant assignment failed to check"
    let back := { stamped with inMono := warm.inMono, within := warm.within }
    checkTyped (matched nameN) none answer fuel (start := back)
    if value.sp == negZero.sp then
      -- Force a conversion at the signed expression, outside its operand.
      let marked := { back with wantAt := back.wantAt.insert (0,value.sp.lo,value.sp.hi) .nat }
      checkTyped (matched nameN) none (.int 0) 7 (start := marked)
  IO.println "Checked nested minus, invalid digits and tail-only constant blocks on Int and i8"
  let lo : SExpr := .mk (.unary .neg (.mk (.int 1) ⟨1924,1925⟩)) ⟨1923,1925⟩
  let deepLo : SExpr := .mk (.unary .neg (.mk (.unary .neg lo) ⟨1922,1925⟩)) ⟨1921,1925⟩
  let hi : SExpr := .mk (.int 1) ⟨1930,1931⟩
  let deepHi : SExpr := .mk (.unary .neg (.mk (.unary .neg hi) ⟨1929,1931⟩)) ⟨1928,1931⟩
  for (lower,upper,budget) in [(lo,hi,8),(lo,deepHi,10),(deepLo,hi,12)] do
    for closed in [false,true] do
      let value : SExpr := .mk (.range lower upper closed) ⟨1920,1932⟩
      let setup := { table with
        consts := table.consts.insert "N" ⟨default,0,some value,0,false⟩
        constTys := table.constTys.insert "N" (.set .int)
        body := Check.freshBody (.const false), inMono := false, within := none }
      let .ok (_,assigned) := (Check.exprAt 32 value (some (.set .int))).run setup
        | throw <| IO.userError "range constant assignment failed to check"
      let back := { assigned with body := table.body, inMono := table.inMono, within := table.within }
      let answer : List TypedTLA.Val := [.int (-1),.int 0] ++ (if closed then [.int 1] else [])
      checkTyped (matched nameN) none (.set answer) budget (start := back)
  IO.println "Checked range constants with a deeper lower or upper endpoint and both boundaries"
  -- The nontrivial component is between two distinct checked siblings.
  let last : SExpr := .mk (.bitVec "7u8") ⟨1944,1947⟩
  let row : SExpr := .mk (.tuple [once,doubled,last]) ⟨1867,1948⟩
  let rowTy := Check.Ty.tuple [.bool,.int,.bv false 8]
  let setup := { table with
    consts := table.consts.insert "N" ⟨default,0,some row,0,false⟩
    constTys := table.constTys.insert "N" rowTy
    body := Check.freshBody (.const false), inMono := false, within := none }
  let .ok (_,assigned) := (Check.exprAt 32 row (some rowTy)).run setup
    | throw <| IO.userError "mixed tuple assignment failed to check"
  let back := { assigned with body := table.body, inMono := table.inMono, within := table.within }
  let cx := Cx.forCall back 0 "test" "test"
  for (pos,ty) in [(flag.sp,Check.Ty.bool),(once.sp,.bool),(magnitude.sp,.int),
      (minimum.sp,.int),(doubled.sp,.int),(last.sp,.bv false 8)] do
    unless cx.tyAtRec 0 pos == some ty do
      throw <| IO.userError "tuple assignment lost a sibling or nested operand type"
  checkTyped (matched nameN) none (.pair (.bool false)
    (.pair (.int 128) (.bv .unsigned .w8 (BitVec.ofNat 8 7)))) 11 (start := back)
  IO.println "Checked nested constant tuple recordings across two siblings"
  let bytePair : SExpr := .mk (.tuple [.mk (.int 127) ⟨1865,1868⟩,minimum]) ⟨1864,1875⟩
  let byteTy := Check.Ty.tuple [.bv true 8,.bv true 8]
  let setup := { table with
    consts := table.consts.insert "N" ⟨default,0,some bytePair,0,false⟩
    constTys := table.constTys.insert "N" byteTy
    body := Check.freshBody (.const false), inMono := false, within := none }
  let .ok (_,assigned) := (Check.exprAt 32 bytePair (some byteTy)).run setup
    | throw <| IO.userError "signed byte pair constant failed to check"
  let back := { assigned with body := table.body, inMono := table.inMono, within := table.within }
  let cx := Cx.forCall back 0 "test" "test"
  unless cx.tyAtRec 0 minimum.sp == some (.bv true 8) && (cx.tyAtRec 0 magnitude.sp).isNone do
    throw <| IO.userError "signed byte minimum was split into sign and positive operand"
  checkTyped (matched nameN) none (.pair (.bv .signed .w8 (BitVec.ofNat 8 127))
    (.bv .signed .w8 (BitVec.ofNat 8 128))) 9 (start := back)
  IO.println "Checked fixed-width tuple values at both signed byte limits"
  let unitValue : SExpr := .mk (.tuple []) ⟨1880,1882⟩
  let inner : SExpr := .mk (.tuple [unitValue,once]) ⟨1879,1917⟩
  let innerTy := Check.Ty.tuple [.tuple [],.bool]
  let innerResult := TypedTLA.Val.pair (.bool true) (.bool false)
  let bytes := TypedTLA.Val.pair (.bv .signed .w8 (BitVec.ofNat 8 127))
    (.bv .signed .w8 (BitVec.ofNat 8 128))
  let nested : SExpr := .mk (.tuple [bytePair,inner,last]) ⟨1863,1949⟩
  let singleton : SExpr := .mk (.tuple [inner]) ⟨1878,1918⟩
  for (value,ty,answer,budget) in
      [(singleton,Check.Ty.tuple [innerTy],innerResult,13),
       (nested,.tuple [byteTy,innerTy,.bv false 8],
         .pair bytes (.pair innerResult (.bv .unsigned .w8 (BitVec.ofNat 8 7))),14)] do
    let setup := { table with
      consts := table.consts.insert "N" ⟨default,0,some value,0,false⟩
      constTys := table.constTys.insert "N" ty
      body := Check.freshBody (.const false), inMono := false, within := none }
    let .ok (_,assigned) := (Check.exprAt 32 value (some ty)).run setup
      | throw <| IO.userError "nested tuple constant failed to check"
    let back := { assigned with body := table.body, inMono := table.inMono, within := table.within }
    checkTyped (matched nameN) none answer budget (start := back)
  IO.println "Checked recursive tuple assignments with empty and singleton components"
  for closed in [false,true] do
    let interval : SExpr := .mk (.range lo deepHi closed) ⟨1920,1932⟩
    let row : SExpr := .mk (.tuple [once,interval,last]) ⟨1910,1948⟩
    let value : SExpr := .mk (.tuple [row]) ⟨1909,1949⟩
    let ty := Check.Ty.tuple [.tuple [.bool,.set .int,.bv false 8]]
    let elements : List TypedTLA.Val := [.int (-1),.int 0] ++ (if closed then [.int 1] else [])
    let answer := TypedTLA.Val.pair (.bool false)
      (.pair (.set elements) (.bv .unsigned .w8 (BitVec.ofNat 8 7)))
    let setup := { table with
      consts := table.consts.insert "N" ⟨default,0,some value,0,false⟩
      constTys := table.constTys.insert "N" ty
      body := Check.freshBody (.const false), inMono := false, within := none }
    let .ok (_,assigned) := (Check.exprAt 32 value (some ty)).run setup
      | throw <| IO.userError "range component of tuple constant failed to check"
    let back := { assigned with body := table.body, inMono := table.inMono, within := table.within }
    checkTyped (matched nameN) none answer 15 (start := back)
  IO.println "Checked inclusive and exclusive range components in nested tuple constants"
  let first : SExpr := .mk (.bool true) ⟨1904,1908⟩
  let finalFlag : SExpr := .mk (.bool false) ⟨1920,1925⟩
  let values := [first,once,finalFlag]
  for (kind,ty,answer) in
      [(ExprKind.seq values,Check.Ty.seq .bool,TypedTLA.Val.seq [.bool true,.bool false,.bool false]),
       (.set values,.set .bool,.set [.bool true,.bool false])] do
    let value : SExpr := .mk kind ⟨1903,1926⟩
    let setup := { table with
      consts := table.consts.insert "N" ⟨default,0,some value,0,false⟩
      constTys := table.constTys.insert "N" ty
      body := Check.freshBody (.const false), inMono := false, within := none }
    let .ok (_,assigned) := (Check.exprAt 32 value (some ty)).run setup
      | throw <| IO.userError "Boolean collection constant failed to check"
    let back := { assigned with body := table.body, inMono := table.inMono, within := table.within }
    let cx := Cx.forCall back 0 "test" "test"
    for x in [first,flag,once,finalFlag] do
      unless cx.tyAtRec 0 x.sp == some .bool do
        throw <| IO.userError "lost a checked collection operand or one of its siblings"
    checkTyped (matched nameN) none answer 12 (start := back)
  -- With no declared element type, the empty sequence needs its later sibling.
  let emptySeq : SExpr := .mk (.seq []) ⟨1904,1906⟩
  let seedSeq : SExpr := .mk (.seq [once]) ⟨1910,1917⟩
  let inferred : SExpr := .mk (.seq [emptySeq,seedSeq]) ⟨1903,1918⟩
  let .error _ := (Check.exprAt 32 emptySeq none).run table
    | throw <| IO.userError "empty sequence unexpectedly supplied its own type"
  checkTyped inferred none (.seq [.seq [],.seq [.bool false]]) (start := table)
  IO.println "Checked declared collection siblings and a later sequence inference seed"
  let empties : SExpr := .mk (.tuple [emptySeq,.mk (.set []) ⟨1908,1910⟩,
    .mk (.set []) ⟨1912,1914⟩]) ⟨1903,1915⟩
  let ty := Check.Ty.tuple [.seq .bool,.set (.bv true 8),.map .int .bool]
  let setup := { table with
    consts := table.consts.insert "N" ⟨default,0,some empties,0,false⟩
    constTys := table.constTys.insert "N" ty
    body := Check.freshBody (.const false), inMono := false, within := none }
  let .ok (_,assigned) := (Check.exprAt 32 empties (some ty)).run setup
    | throw <| IO.userError "tuple of empty collection constants failed to check"
  let back := { assigned with body := table.body, inMono := table.inMono, within := table.within }
  -- Empty braces at a map type translate directly, while the scanner
  -- still charges for the list terminator of the final component.
  checkTyped (matched nameN) none (.pair (.seq []) (.pair (.set []) (.map []))) 10
    (start := back) (scanBoundary := some 11)
  IO.println "Checked tuple components with empty sequence, byte set and map layouts"
  let pairSeq : SExpr := .mk (.seq [bytePair]) ⟨1863,1876⟩
  let flags : SExpr := .mk (.set [first,once]) ⟨1903,1917⟩
  let grouped : SExpr := .mk (.tuple [pairSeq,flags]) ⟨1862,1918⟩
  let ty := Check.Ty.tuple [.seq byteTy,.set .bool]
  let setup := { table with
    consts := table.consts.insert "N" ⟨default,0,some grouped,0,false⟩
    constTys := table.constTys.insert "N" ty
    body := Check.freshBody (.const false), inMono := false, within := none }
  let .ok (_,assigned) := (Check.exprAt 32 grouped (some ty)).run setup
    | throw <| IO.userError "mixed collection components failed to check"
  let back := { assigned with body := table.body, inMono := table.inMono, within := table.within }
  checkTyped (matched nameN) none (.pair (.seq [bytes])
    (.set (TypedTLA.canonSet [.bool true,.bool false]))) 15 (start := back)
  let byteSet : SExpr := .mk (.set [.mk (.int 127) ⟨1865,1868⟩,minimum]) ⟨1864,1875⟩
  let series : SExpr := .mk (.seq [byteSet]) ⟨1863,1876⟩
  let ty := Check.Ty.seq (.set (.bv true 8))
  let setup := { table with
    consts := table.consts.insert "N" ⟨default,0,some series,0,false⟩
    constTys := table.constTys.insert "N" ty
    body := Check.freshBody (.const false), inMono := false, within := none }
  let .ok (_,assigned) := (Check.exprAt 32 series (some ty)).run setup
    | throw <| IO.userError "nested set of signed bytes failed to check"
  let back := { assigned with body := table.body, inMono := table.inMono, within := table.within }
  -- At the known byte width, trAt can go straight to the elements.
  let answer := TypedTLA.Val.seq [.set (TypedTLA.canonSet [.bv .signed .w8 (BitVec.ofNat 8 127),
    .bv .signed .w8 (BitVec.ofNat 8 128)])]
  checkTyped (matched nameN) none answer 11 (start := back) (scanBoundary := some 12)
  IO.println "Checked alternating tuple, set and sequence components and direct signed byte set translation"
  for duplicate in [false,true] do
    let headKey : SExpr := .mk (.int (if duplicate then 128 else 0)) ⟨1858,1861⟩
    let headVal : SExpr := .mk (.int 3) ⟨1863,1864⟩
    let endKey : SExpr := .mk (.int 256) ⟨1934,1937⟩
    let endVal : SExpr := .mk (.int 8) ⟨1939,1940⟩
    let value : SExpr := .mk (.map [(headKey,headVal),(doubled,deepHi),(endKey,endVal)]) ⟨1857,1941⟩
    let ty := Check.Ty.map .int .int
    let setup := { table with
      consts := table.consts.insert "N" ⟨default,0,some value,0,false⟩
      constTys := table.constTys.insert "N" ty
      body := Check.freshBody (.const false), inMono := false, within := none }
    let .ok (_,assigned) := (Check.exprAt 32 value (some ty)).run setup
      | throw <| IO.userError "map constant with computed middle row failed to check"
    let back := { assigned with body := table.body, inMono := table.inMono, within := table.within }
    let cx := Cx.forCall back 0 "test" "test"
    for x in [headKey,headVal,doubled,minimum,magnitude,deepHi,hi,endKey,endVal] do
      unless cx.tyAtRec 0 x.sp == some .int do
        throw <| IO.userError s!"missing checked map entry at {x.sp.lo}"
    if duplicate then
      let .ok (_,post) := (Check.exprAt 32 (matched nameN) none).run back
        | throw <| IO.userError "duplicate map constant failed at check time"
      let .ok term := tr 12 .empty (fun _ => none) (Cx.forCall post 0 "test" "test") (matched nameN)
        | throw <| IO.userError "duplicate map key failed before evaluation"
      unless TypedTLA.evalM elabCfg .empty (fun _ => none) term.tm.e == .err do
        throw <| IO.userError "computed duplicate map key overwrote the first value"
    else
      checkTyped (matched nameN) none
        (.map [(.int 0,.int 3),(.int 128,.int 1),(.int 256,.int 8)]) 12 (start := back)
  IO.println "Checked key and value descendants between map siblings and rejected a computed duplicate"
  -- Both computed keys follow an existing entry. The inner value
  -- therefore translates beneath two distinct entry binders.
  let zeroKey : SExpr := .mk (.int 0) ⟨1858,1859⟩
  let emptyMap : SExpr := .mk (.map []) ⟨1861,1863⟩
  let innerKey : SExpr := .mk (.int 0) ⟨1878,1879⟩
  let payload : SExpr := .mk (.unary .not (.mk (.bool true) ⟨1934,1938⟩)) ⟨1933,1938⟩
  let innerMap : SExpr := .mk (.map [(innerKey,first),(deepHi,payload)]) ⟨1877,1939⟩
  let outerMap : SExpr := .mk (.map [(zeroKey,emptyMap),(doubled,innerMap)]) ⟨1857,1940⟩
  let ty := Check.Ty.map .int (.map .int .bool)
  let setup := { table with
    consts := table.consts.insert "N" ⟨default,0,some outerMap,0,false⟩
    constTys := table.constTys.insert "N" ty
    body := Check.freshBody (.const false), inMono := false, within := none }
  let .ok (_,assigned) := (Check.exprAt 32 outerMap (some ty)).run setup
    | throw <| IO.userError "nested map constant failed to check"
  let back := { assigned with body := table.body, inMono := table.inMono, within := table.within }
  checkTyped (matched nameN) none
    (.map [(.int 0,.map []),(.int 128,.map [(.int 0,.bool true),(.int 1,.bool false)])])
    16 (start := back)
  IO.println "Checked nested map constants under two duplicate-key guards"
  -- Projecting the tuple checks the base without a type hint. The
  -- same unsuffixed limits used in bytePair now have Int layout.
  let pairAtZero : SExpr := .mk (.component nested 0 ⟨1950,1951⟩) ⟨1863,1951⟩
  let component := fun i => _root_.Surface.Expr.mk (.component pairAtZero i ⟨1952,1953⟩) ⟨1863,1953⟩
  for (i,answer) in [(0,127),(1,(-128 : Int))] do
    let value := component i
    let setup := { table with
      consts := table.consts.insert "N" ⟨default,0,some value,0,false⟩
      constTys := table.constTys.insert "N" .int
      body := Check.freshBody (.const false), inMono := false, within := none }
    let .ok (_,assigned) := (Check.exprAt 32 value (some .int)).run setup
      | throw <| IO.userError "nested tuple projection failed to check"
    let back := { assigned with body := table.body, inMono := table.inMono, within := table.within }
    let cx := Cx.forCall back 0 "test" "test"
    unless cx.tyAtRec 0 pairAtZero.sp == some (.tuple [.int,.int]) &&
        cx.tyAtRec 0 magnitude.sp == some .int do
      throw <| IO.userError "nested projection inherited the byte hint of a separate assignment"
    checkTyped (matched nameN) none (.int answer) 18 (start := back)
  let .error _ := (Check.exprAt 32 (component 2) (some .int)).run table
    | throw <| IO.userError "projected past the end of the inner pair"
  IO.println "Checked both equal-layout tuple projections in a constant and rejected the missing component"
  -- The map needs a Boolean key. The sequence needs an Int.
  let dict : SExpr := .mk (.map [(.mk (.bool true) ⟨1881,1885⟩,.mk (.bool true) ⟨1888,1892⟩),
    (.mk (.bool false) ⟨1903,1908⟩,once)]) ⟨1880,1917⟩
  let series : SExpr := .mk (.seq [first,once]) ⟨1903,1917⟩
  let flagKey : SExpr := .mk (.unary .not (.mk (.bool false) ⟨1924,1929⟩)) ⟨1923,1929⟩
  for (base,key,ty,answer) in [(dict,flagKey,Check.Ty.map .bool .bool,true),
      (series,deepHi,.seq .bool,false)] do
    let value : SExpr := .mk (.index base key) ⟨1880,1932⟩
    let setup := { table with
      consts := table.consts.insert "N" ⟨default,0,some value,0,false⟩
      constTys := table.constTys.insert "N" .bool
      body := Check.freshBody (.const false), inMono := false, within := none }
    let .ok (_,assigned) := (Check.exprAt 32 value (some .bool)).run setup
      | throw <| IO.userError "indexed constant failed to check"
    let back := { assigned with body := table.body, inMono := table.inMono, within := table.within }
    let cx := Cx.forCall back 0 "test" "test"
    unless cx.tyAtRec 0 base.sp == some ty && cx.tyAtRec 0 once.sp == some .bool do
      throw <| IO.userError "checking the key lost the base or its second value"
    checkTyped (matched nameN) none (.bool answer) 13 (start := back)
  let .error _ := (Check.exprAt 32 (.mk (.index dict deepHi) ⟨1880,1932⟩) (some .bool)).run table
    | throw <| IO.userError "indexed a Boolean-keyed map with an Int"
  IO.println "Checked map and sequence constant indexing and rejected an Int key for a Boolean map"
  -- The unsuffixed literal borrows the width of the other operand.
  -- Equal operands distinguish strict from non-strict ordering in both directions.
  for (inferredLeft,equal) in [(true,false),(false,false),(true,true),(false,true)] do
    let num := if equal then ExprKind.int 3 else .int 2
    let l : SExpr := .mk (if inferredLeft then num else .bitVec "3u8") ⟨1880,1883⟩
    let r : SExpr := .mk (if inferredLeft then .bitVec "3u8" else num) ⟨1886,1889⟩
    for (op,answer) in [(_root_.Surface.BinaryOp.lt,inferredLeft && !equal),
        (.le,inferredLeft || equal),(.eq,equal),(.ne,!equal)] do
      let value : SExpr := .mk (.binary op l r) ⟨1880,1889⟩
      let setup := { table with
        consts := table.consts.insert "N" ⟨default,0,some value,0,false⟩
        constTys := table.constTys.insert "N" .bool
        body := Check.freshBody (.const false), inMono := false, within := none }
      let .ok (_,assigned) := (Check.exprAt 32 value (some .bool)).run setup
        | throw <| IO.userError "byte comparison in a constant failed to check"
      let back := { assigned with body := table.body, inMono := table.inMono, within := table.within }
      let cx := Cx.forCall back 0 "test" "test"
      for operand in [l,r] do
        unless cx.tyAtRec 0 operand.sp == some (.bv false 8) do
          throw <| IO.userError "comparison operand lost its inferred unsigned byte width"
      checkTyped (matched nameN) none (.bool answer) 9 (start := back)
  IO.println "Checked equal and unequal byte comparisons with either operand inferred"
  -- A wrapper omitted by pairRhsAt would register a coercion.
  -- Seed a conflicting entry to distinguish its history from the real one.
  let probeSpan : Span := ⟨1950,1955⟩
  let probe : SExpr := .mk (.path (name "maybe" probeSpan)) probeSpan
  let addr := (0,probeSpan.lo,probeSpan.hi)
  let .ok (_,start) := (Check.bind "maybe" (.option .nat)).run
      { table with
        cur := 0, body := Check.freshBody (.const false), inMono := false
        within := none, record := true, wantAt := table.wantAt.insert addr .bool }
    | throw <| IO.userError "could not bind the optional sibling"
  let left : Check.V := { ty := .option .int }
  let .ok (_,real) := (Check.pairRhsAt 32 left probe).run start
    | throw <| IO.userError "intrinsic sibling failed"
  let .ok (_,replay) := (Check.exprAt 32 probe (some (Check.siblingTy left.ty))).run start
    | throw <| IO.userError "sibling wrapper failed"
  unless real.tyAt.get? addr == some (.option .nat) && replay.tyAt.get? addr == real.tyAt.get? addr &&
      real.wantAt.get? addr == some .bool && replay.wantAt.get? addr == some (.option .int) &&
      !real.typeClash.contains (.coercion,none,addr) && replay.typeClash.contains (.coercion,none,addr) do
    throw <| IO.userError "sibling completion must preserve the type while adding a coercion conflict"
  IO.println "Checked intrinsic sibling type preservation across a conflicting conversion replay"
  -- Empty operands need the other side's type. Two equal singletons
  -- distinguish non-strict ordering and equality from strict inclusion.
  for (hasL,hasR) in [(false,true),(true,false),(true,true)] do
    let l : SExpr := .mk (.set (if hasL then [.mk (.bool true) ⟨1881,1885⟩] else [])) ⟨1880,1886⟩
    let r : SExpr := .mk (.set (if hasR then [.mk (.bool true) ⟨1891,1895⟩] else [])) ⟨1890,1896⟩
    for (op,answer) in [(_root_.Surface.BinaryOp.eq,hasL == hasR),(.ne,hasL != hasR),
        (.le,!hasL || hasR)] do
      let value : SExpr := .mk (.binary op l r) ⟨1880,1896⟩
      let setup := { table with
        consts := table.consts.insert "N" ⟨default,0,some value,0,false⟩
        constTys := table.constTys.insert "N" .bool
        body := Check.freshBody (.const false), inMono := false, within := none }
      let .ok (_,assigned) := (Check.exprAt 32 value (some .bool)).run setup
        | throw <| IO.userError "set comparison in a constant failed to check"
      let back := { assigned with body := table.body, inMono := table.inMono, within := table.within }
      let cx := Cx.forCall back 0 "test" "test"
      for operand in [l,r] do
        unless cx.tyAtRec 0 operand.sp == some (.set .bool) do
          throw <| IO.userError "set comparison lost its Boolean element type"
      checkTyped (matched nameN) none (.bool answer) (start := back)
  IO.println "Checked equality and subset ordering on constant sets in both inference orders"
  let lnum : SExpr := .mk (.int 3) ⟨1881,1882⟩
  let rnum : SExpr := .mk (.int 5) ⟨1891,1892⟩
  let lset : SExpr := .mk (.set [lnum]) ⟨1880,1883⟩
  let rset : SExpr := .mk (.set [rnum]) ⟨1890,1893⟩
  let lbyte : SExpr := .mk (.bitVec "7u8") ⟨1880,1883⟩
  let rbyte : SExpr := .mk (.bitVec "5u8") ⟨1890,1893⟩
  let u8 := fun i => TypedTLA.Val.bv .unsigned .w8 (BitVec.ofNat 8 i)
  for (op,l,r,ty,answer) in
      [(_root_.Surface.BinaryOp.sub,lnum,rnum,Check.Ty.int,TypedTLA.Val.int (-2)),
       (.sub,lbyte,rbyte,.bv false 8,u8 2),(.union,lbyte,rbyte,.bv false 8,u8 7),
       (.intersect,lbyte,rbyte,.bv false 8,u8 5),
       (.sub,lset,rset,.set .int,.set [.int 3]),
       (.intersect,lset,rset,.set .int,.set []),
       (.union,lset,rset,.set .int,.set [.int 3,.int 5]),
       (.union,.mk (.set []) ⟨1880,1882⟩,.mk (.set []) ⟨1890,1892⟩,.set .int,.set []),
       (.concat,.mk (.seq [lnum]) ⟨1880,1883⟩,.mk (.seq [rnum]) ⟨1890,1893⟩,
         .seq .int,.seq [.int 3,.int 5])] do
    let value : SExpr := .mk (.binary op l r) ⟨1880,1893⟩
    let setup := { table with
      consts := table.consts.insert "N" ⟨default,0,some value,0,false⟩
      constTys := table.constTys.insert "N" ty
      body := Check.freshBody (.const false), inMono := false, within := none }
    let .ok (_,assigned) := (Check.exprAt 32 value (some ty)).run setup
      | throw <| IO.userError "typed binary constant failed to check"
    let back := { assigned with body := table.body, inMono := table.inMono, within := table.within }
    checkTyped (matched nameN) none answer (start := back)
  IO.println "Checked constant subtraction, union, intersection and concatenation with typed operands"
  let ab : SExpr := .mk (.binary .sub lbyte rbyte) ⟨1880,1893⟩
  let dec : SExpr := .mk (.int 1) ⟨1896,1897⟩
  have _typedPrefix : BodyStmt.Paths.ProductDefinition (.mk (.binary .sub ab dec) ⟨1880,1897⟩) := by
    exact .binary (.binary (.scalar .digits) (.scalar .digits)) (.scalar .integer)
  for (op,ty,answer) in
      [(_root_.Surface.BinaryOp.sub,Check.Ty.int,TypedTLA.Val.int 7),
       (.sub,.bv false 8,u8 7),(.union,.bv false 8,u8 15),
       (.intersect,.bv false 8,u8 0),(.sub,.set .int,.set [.int 15]),
       (.concat,.seq .int,.seq [.int 15,.int 5,.int 2,.int 1])] do
    let elt := fun (i k : Nat) =>
      let num : SExpr := .mk (.int k) ⟨i+1,i+3⟩
      match ty with
      | .bv .. => _root_.Surface.Expr.mk (.bitVec (toString k ++ "u8")) ⟨i,i+4⟩
      | .set .. => .mk (.set [num]) ⟨i,i+4⟩
      | .seq .. => .mk (.seq [num]) ⟨i,i+4⟩
      | _ => num
    let a := elt 1870 (if op == .union then 8 else 15)
    let b := elt 1880 5
    let c := elt 1890 2
    let d := elt 1900 1
    let ab : SExpr := .mk (.binary op a b) ⟨1870,1884⟩
    let abc : SExpr := .mk (.binary op ab c) ⟨1870,1894⟩
    let value : SExpr := .mk (.binary op abc d) ⟨1870,1904⟩
    let setup := { table with
      consts := table.consts.insert "N" ⟨default,0,some value,0,false⟩
      constTys := table.constTys.insert "N" ty
      body := Check.freshBody (.const false), inMono := false, within := none }
    let .ok (_,assigned) := (Check.exprAt 32 value (some ty)).run setup
      | throw <| IO.userError "typed constant chain failed to check"
    let back := { assigned with body := table.body, inMono := table.inMono, within := table.within }
    let cx := Cx.forCall back 0 "test" "test"
    for x in [ab,abc] do
      unless (cx.tyAtRec 0 x.sp).isNone && (cx.wantAtRec 0 x.sp).isNone do
        throw <| IO.userError "typed constant chain recorded an intermediate prefix"
    for x in [a,b,c,d,value] do
      unless cx.tyAtRec 0 x.sp == some ty do
        throw <| IO.userError "typed constant chain lost a checked operand or its result"
    let minimum := match ty with
      | .int => 13
      | .bv .. => 15
      | _ => 16
    checkTyped (matched nameN) none answer minimum (start := back)
  IO.println "Checked skipped prefixes and right-side width dispatch in typed constant chains"
  let probe : SExpr := .mk (.int 7) ⟨1870,1871⟩
  let low : SExpr := .mk (.int 2) ⟨1880,1881⟩
  let high : SExpr := .mk (.binary .add (.mk (.int 3) ⟨1890,1891⟩)
    (.mk (.int 4) ⟨1894,1895⟩)) ⟨1890,1895⟩
  for inc in [false,true] do
    let domain : SExpr := .mk (.range low high inc) ⟨1880,1895⟩
    let value : SExpr := .mk (.binary .in_ probe domain) ⟨1870,1895⟩
    have _covered : BodyStmt.Paths.ProductDefinition value :=
      .binary (.scalar .integer) (.interval (.scalar .integer)
        (.binary (.scalar .integer) (.scalar .integer)))
    let negated : SExpr := .mk (.unary .not value) ⟨1868,1895⟩
    have _inverted : BodyStmt.Paths.ProductDefinition negated := .invert _covered
    for (rhs,answer) in [(value,inc),(negated,!inc)] do
      let setup := { table with
        consts := table.consts.insert "N" ⟨default,0,some rhs,0,false⟩
        constTys := table.constTys.insert "N" .bool
        body := Check.freshBody (.const false), inMono := false, within := none }
      let .ok (_,assigned) := (Check.exprAt 32 rhs (some .bool)).run setup
        | throw <| IO.userError "range membership constant failed to check"
      let back := { assigned with body := table.body, inMono := table.inMono, within := table.within }
      let cx := Cx.forCall back 0 "test" "test"
      unless cx.tyAtRec 0 value.sp == some .bool do
        throw <| IO.userError "range membership lost its Boolean result"
      unless cx.tyAtRec 0 domain.sp == some (.set .int) do
        throw <| IO.userError "range membership lost its domain recording"
      for x in [probe,low,high] do
        unless cx.tyAtRec 0 x.sp == some .int do
          throw <| IO.userError "range membership lost an integer recording"
      checkTyped (matched nameN) none (.bool answer) (start := back)
  IO.println "Checked constant range membership and its negation at a computed upper bound"
  let bare : SExpr := .mk (.int 5) ⟨1870,1871⟩
  let fixed : SExpr := .mk (.bitVec "5u8") ⟨1870,1873⟩
  let item : SExpr := .mk (.int 5) ⟨1881,1882⟩
  let typedItem : SExpr := .mk (.bitVec "5u8") ⟨1881,1884⟩
  let byte := Check.Ty.bv false 8
  for (probe,items,element,answer) in
      [(bare,[],Check.Ty.int,false),(bare,[typedItem],byte,true),
       (bare,[item],.int,true),(fixed,[item],byte,true)] do
    let domain : SExpr := .mk (.set items) ⟨1880,1885⟩
    let value : SExpr := .mk (.binary .in_ probe domain) ⟨1870,1885⟩
    let setup := { table with
      consts := table.consts.insert "N" ⟨default,0,some value,0,false⟩
      constTys := table.constTys.insert "N" .bool
      body := Check.freshBody (.const false), inMono := false, within := none }
    let .ok (_,assigned) := (Check.exprAt 32 value (some .bool)).run setup
      | throw <| IO.userError "set membership constant failed to check"
    let back := { assigned with body := table.body, inMono := table.inMono, within := table.within }
    let cx := Cx.forCall back 0 "test" "test"
    unless cx.tyAtRec 0 domain.sp == some (.set element) do
      throw <| IO.userError "set membership lost its domain recording"
    for x in probe :: items do
      unless cx.tyAtRec 0 x.sp == some element do
        throw <| IO.userError "set membership lost a probe or element recording"
    if Check.literalSet domain && element == byte then
      let .error _ := (Check.exprAt 32 probe (some .int)).run setup
        | throw <| IO.userError "the intrinsic byte probe also passed an integer check"
    checkTyped (matched nameN) none (.bool answer) (start := back)
  IO.println "Checked constant membership recordings for contextual, known and literal sets"
  let top : SExpr := .mk (.bitVec "10u8") ⟨1860,1864⟩
  let delta : SExpr := .mk (.int 3) ⟨1867,1868⟩
  let prior : SExpr := .mk (.binary .sub top delta) ⟨1860,1868⟩
  let two : SExpr := .mk (.int 2) ⟨1871,1872⟩
  let probe : SExpr := .mk (.binary .sub prior two) ⟨1860,1872⟩
  let first : SExpr := .mk (.int 4) ⟨1878,1879⟩
  for found in [true,false] do
    let last : SExpr := .mk (.int (if found then 5 else 6)) ⟨1881,1882⟩
    let domain : SExpr := .mk (.set [first,last]) ⟨1877,1883⟩
    let value : SExpr := .mk (.binary .in_ probe domain) ⟨1860,1883⟩
    have _covered : BodyStmt.Paths.ProductDefinition value := by
      refine .binary (.binary (.binary (.scalar .digits) (.scalar .integer)) (.scalar .integer))
        (.values (seq := false) (x := first) (xs := [last]) ?_)
      · intro x mem
        simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl | rfl <;> exact .scalar .integer
    let setup := { table with
      consts := table.consts.insert "N" ⟨default,0,some value,0,false⟩
      constTys := table.constTys.insert "N" .bool
      body := Check.freshBody (.const false), inMono := false, within := none }
    let .ok (_,assigned) := (Check.exprAt 32 value (some .bool)).run setup
      | throw <| IO.userError "computed byte probe failed to check"
    let back := { assigned with body := table.body, inMono := table.inMono, within := table.within }
    let cx := Cx.forCall back 0 "test" "test"
    unless (cx.tyAtRec 0 prior.sp).isNone && (cx.wantAtRec 0 prior.sp).isNone do
      throw <| IO.userError "the intrinsic byte probe recorded its skipped prefix"
    for x in [top,delta,two,probe,first,last] do
      unless cx.tyAtRec 0 x.sp == some byte do
        throw <| IO.userError "the intrinsic probe or a set element lost its byte width"
    checkTyped (matched nameN) none (.bool found) (start := back)
  IO.println "Checked computed byte probes and direct set elements in constant membership"
  let lower : SExpr := .mk (.binary .add (.mk (.int 1) ⟨1860,1861⟩)
    (.mk (.int 1) ⟨1864,1865⟩)) ⟨1860,1865⟩
  let upper : SExpr := .mk (.binary .sub (.mk (.int 8) ⟨1870,1871⟩)
    (.mk (.int 3) ⟨1874,1875⟩)) ⟨1870,1875⟩
  for closed in [false,true] do
    let value : SExpr := .mk (.range lower upper closed) ⟨1860,1875⟩
    have _covered : BodyStmt.Paths.ProductDefinition value :=
      .interval (.binary (.scalar .integer) (.scalar .integer))
        (.binary (.scalar .integer) (.scalar .integer))
    let setup := { table with
      consts := table.consts.insert "N" ⟨default,0,some value,0,false⟩
      constTys := table.constTys.insert "N" (.set .int)
      body := Check.freshBody (.const false), inMono := false, within := none }
    let .ok (_,assigned) := (Check.exprAt 32 value (some (.set .int))).run setup
      | throw <| IO.userError "computed range constant failed to check"
    let back := { assigned with body := table.body, inMono := table.inMono, within := table.within }
    let cx := Cx.forCall back 0 "test" "test"
    for x in [lower,upper] do
      unless cx.tyAtRec 0 x.sp == some .int do
        throw <| IO.userError "computed range lost an integer endpoint"
    let answer : List TypedTLA.Val := [.int 2,.int 3,.int 4] ++ (if closed then [.int 5] else [])
    checkTyped (matched nameN) none (.set answer) (start := back)
  IO.println "Checked computed endpoints of inclusive and exclusive standalone constant ranges"
  -- A projection checks the tuple without the assignment's result hint.
  -- The first empty set therefore needs a later sibling to supply the type.
  for (direct,earlyBlock) in [(true,true),(false,true),(false,false)] do
    let first : SExpr := .mk (.bool false) ⟨1875,1880⟩
    let second : SExpr := .mk (.bool earlyBlock) ⟨1894,1899⟩
    let blank : SExpr := .mk (.set []) ⟨1883,1885⟩
    let middle : SExpr := .mk (.set (if earlyBlock then [.mk (.int 3) ⟨1903,1904⟩] else []))
      ⟨1902,1905⟩
    let last : SExpr := .mk (.set [.mk (.int 7) ⟨1916,1917⟩]) ⟨1915,1918⟩
    let peeled : SExpr := .mk (.block (.mk [] last ⟨1913,1920⟩)) ⟨1913,1920⟩
    let nested : SExpr := .mk (.if_ second (.mk [] middle ⟨1900,1907⟩) (some peeled)) ⟨1891,1920⟩
    let choice : SExpr := .mk (.if_ first (.mk [] blank ⟨1881,1887⟩) (some nested)) ⟨1872,1920⟩
    have _covered : BodyStmt.Paths.ProductDefinition choice := by
      have endSet : BodyStmt.Paths.ProductDefinition last := by
        refine .values (seq := false) (x := .mk (.int 7) ⟨1916,1917⟩) (xs := []) ?_
        intro x mem
        obtain rfl := List.mem_singleton.mp mem
        exact .scalar .integer
      have branchSet : BodyStmt.Paths.ProductDefinition middle := by
        unfold middle
        split
        · refine .values (seq := false) (x := .mk (.int 3) ⟨1903,1904⟩) (xs := []) ?_
          intro x mem
          obtain rfl := List.mem_singleton.mp mem
          exact .scalar .integer
        · exact .empty .set
      exact .branch (.scalar .literal) (.empty .set)
        (.branch (.scalar .literal) branchSet (.tailBlock endSet))
    let tuple : SExpr := .mk (.tuple [choice,.mk (.bool false) ⟨1922,1927⟩]) ⟨1871,1928⟩
    let value : SExpr := if direct then choice else .mk (.component tuple 0 ⟨1929,1930⟩) ⟨1871,1930⟩
    let setup := { table with
      consts := table.consts.insert "N" ⟨default,0,some value,0,false⟩
      constTys := table.constTys.insert "N" (.set .int)
      body := Check.freshBody (.const false), inMono := false, within := none }
    let .ok (_,assigned) := (Check.exprAt 48 value (some (.set .int))).run setup
      | throw <| IO.userError "conditional constant failed to check"
    let back := { assigned with body := table.body, inMono := table.inMono, within := table.within }
    let cx := Cx.forCall back 0 "test" "test"
    for x in [first,second] do
      unless cx.tyAtRec 0 x.sp == some .bool do
        throw <| IO.userError "conditional constant lost a test"
    for x in [choice,nested,blank,middle,last] do
      unless cx.tyAtRec 0 x.sp == some (.set .int) do
        throw <| IO.userError "conditional constant lost a branch or join recording"
    unless (cx.tyAtRec 0 peeled.sp).isNone do
      throw <| IO.userError "conditional constant recorded the peeled wrapper"
    let answer := TypedTLA.Val.set [.int (if earlyBlock then 3 else 7)]
    checkTyped (matched nameN) none answer (if direct then 15 else 19) (start := back)
    if !direct && earlyBlock then
      let rhs : SExpr := .mk (.bool true) ⟨1900,1901⟩
      let binding : SStmt := .let_ (.mk (.path ⟨[⟨"flag",1899,1900⟩],⟨1899,1900⟩⟩)
        ⟨1899,1900⟩) none rhs ⟨1899,1902⟩
      let arm : SExpr := .mk (.if_ second (.mk [binding] middle ⟨1899,1907⟩) (some peeled))
        ⟨1891,1920⟩
      let branch : SExpr := .mk (.if_ first (.mk [] blank ⟨1881,1887⟩) (some arm)) ⟨1872,1920⟩
      have _covered : BodyStmt.Paths.ProductDefinition branch := by
        have setOfInt (i : Int) (a b : Span) :
            BodyStmt.Paths.ProductDefinition (.mk (.set [.mk (.int i) a]) b) := by
          refine .values (seq := false) (x := .mk (.int i) a) (xs := []) ?_
          intro x mem
          obtain rfl := List.mem_singleton.mp mem
          exact .scalar .integer
        refine .branch (.scalar .literal) (.empty .set)
          (.branchNames (.cons .nil) (.scalar .literal) ?_ (.tailBlock (setOfInt _ _ _)))
        rintro arg (rfl | ⟨_,_,_,hit⟩)
        · change BodyStmt.Paths.ProductDefinition middle
          unfold middle
          split
          · exact setOfInt _ _ _
          · exact .empty .set
        · change _ ∈ [binding] at hit
          simp only [binding,List.mem_singleton] at hit
          cases hit
          exact .scalar .literal
      let pair : SExpr := .mk (.tuple [branch,.mk (.bool false) ⟨1922,1927⟩]) ⟨1871,1928⟩
      let projection : SExpr := .mk (.component pair 0 ⟨1929,1930⟩) ⟨1871,1930⟩
      let seed := { setup with consts := table.consts.insert "N" ⟨default,0,some projection,0,false⟩ }
      let .ok (_,recorded) := (Check.exprAt 48 projection (some (.set .int))).run seed
        | throw <| IO.userError "named inference branch failed to check"
      let caller := { recorded with body := table.body, inMono := table.inMono, within := table.within }
      let ctx := Cx.forCall caller 0 "test" "test"
      unless ctx.tyAtRec 0 rhs.sp == some .bool && ctx.tyAtRec 0 arm.sp == some (.set .int) &&
          ctx.tyAtRec 0 blank.sp == some (.set .int) do
        throw <| IO.userError "named seed lost the binding or the inferred set layout"
      checkTyped (matched nameN) none (.set [.int 3]) 19 (start := caller)
      let seedBinding : SStmt := .let_ (.mk (.path ⟨[⟨"xs",1900,1902⟩],⟨1900,1902⟩⟩)
        ⟨1900,1902⟩) none middle ⟨1900,1906⟩
      let localPath : SExpr := .mk (.path ⟨[⟨"xs",1908,1910⟩],⟨1908,1910⟩⟩) ⟨1907,1911⟩
      have _operands : BodyStmt.Paths.ScopedInputs [seedBinding] localPath := by
        intro ns arg loc
        dsimp only [seedBinding] at loc
        cases loc with
        | first =>
          left
          unfold middle
          split
          · refine .values (seq := false) (x := .mk (.int 3) ⟨1903,1904⟩) (xs := []) ?_
            intro x mem
            obtain rfl := List.mem_singleton.mp mem
            exact .scalar .integer
          · exact .empty .set
        | later loc =>
          cases loc
          exact .inr (.read List.mem_cons_self)
      let arm : SExpr := .mk (.if_ second (.mk [seedBinding] localPath ⟨1899,1912⟩) (some peeled))
        ⟨1891,1920⟩
      let branch : SExpr := .mk (.if_ first (.mk [] blank ⟨1881,1887⟩) (some arm)) ⟨1872,1920⟩
      let pair : SExpr := .mk (.tuple [branch,.mk (.bool false) ⟨1922,1927⟩]) ⟨1871,1928⟩
      have _scopedBranch : BodyStmt.Paths.ScopedDefinition branch := by
        have chain : BodyExpr.IfChain arm
            (#[(second,.mk [seedBinding] localPath ⟨1899,1912⟩)] ++ #[])
            (#[⟨1891,1920⟩] ++ #[]) peeled := .more (.last (by simp [peeled,Expr.k]))
        refine .conditional chain .nil ?_ (.closed (.scalar .literal)) ?_ ?_ ?_ ?_
        · intro r mem
          simp at mem
          subst r
          exact .cons .nil
        · intro ns arg loc
          cases loc
          exact .inl (.empty .set)
        · intro r mem
          simp at mem
          subst r
          exact .closed (.scalar .literal)
        · intro r mem
          simp at mem
          subst r
          exact _operands
        · apply BodyStmt.Paths.ScopedDefinition.closed
          change BodyStmt.Paths.ProductDefinition last
          refine .values (seq := false) (x := .mk (.int 7) ⟨1916,1917⟩) (xs := []) ?_
          intro x mem
          obtain rfl := List.mem_singleton.mp mem
          exact .scalar .integer
      let projection : SExpr := .mk (.component pair 0 ⟨1929,1930⟩) ⟨1871,1930⟩
      have _projection : BodyStmt.Paths.ScopedDefinition projection := by
        apply BodyStmt.Paths.ScopedDefinition.component
        apply BodyStmt.Paths.ScopedDefinition.tuple
        intro x mem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with eq | eq <;> subst x
        · exact _scopedBranch
        · exact .closed (.scalar .literal)
      let seed := { setup with consts := table.consts.insert "N" ⟨default,0,some projection,0,false⟩ }
      let .ok (_,recorded) := (Check.exprAt 48 projection (some (.set .int))).run seed
        | throw <| IO.userError "local read in a later inference seed failed to check"
      let caller := { recorded with body := table.body, inMono := table.inMono, within := table.within }
      let ctx := Cx.forCall caller 0 "test" "test"
      for x in [branch,arm,blank,middle,localPath,last] do
        unless ctx.tyAtRec 0 x.sp == some (.set .int) do
          throw <| IO.userError "later local inference seed lost a set layout"
      unless ctx.resAtRec 0 ⟨1908,1910⟩ == some (.local_ "xs") &&
          (ctx.tyAtRec 0 peeled.sp).isNone && (ctx.wantAtRec 0 peeled.sp).isNone do
        throw <| IO.userError "later seed lost its local resolution or recorded the peeled wrapper"
      checkTyped (matched nameN) none (.set [.int 3]) 19 (start := caller)
      -- The later seed runs early, but the peeled alternative is outside its scope.
      let escaped : SExpr := .mk (.path ⟨[⟨"xs",1915,1917⟩],⟨1915,1917⟩⟩) ⟨1915,1917⟩
      let badElse : SExpr := .mk (.block (.mk [] escaped ⟨1913,1920⟩)) ⟨1913,1920⟩
      let badArm : SExpr := .mk (.if_ second (.mk [seedBinding] localPath ⟨1899,1912⟩)
        (some badElse)) ⟨1891,1920⟩
      let bad : SExpr := .mk (.if_ first (.mk [] blank ⟨1881,1887⟩) (some badArm)) ⟨1872,1920⟩
      let .error err := (Check.exprAt 48 bad none).run seed
        | throw <| IO.userError "a later seed leaked its local into the peeled alternative"
      unless err.span == escaped.sp do
        throw <| IO.userError s!"expected rejection at the out-of-scope read, got {err.span.lo} {err.msg}"
  IO.println "Checked constant conditional recordings for direct, early block and early final visits"
  IO.println "Checked a named initializer in the inferred seed of a flattened constant conditional"
  IO.println "Checked a local read in a later constant inference seed with a peeled final block"
  checkScopedRows table (matched nameN)
  checkLocalUnary table (matched nameN)
  checkLocalProjection table (matched nameN)
  for choose in [true,false] do
    let test : SExpr := .mk (.bool choose) ⟨1936,1941⟩
    let yes : SExpr := .mk (.int 3) ⟨1944,1945⟩
    let no : SExpr := .mk (.int 7) ⟨1953,1954⟩
    let value : SExpr := .mk (.if_ test (.mk [] yes ⟨1942,1947⟩) (some no)) ⟨1933,1954⟩
    have _covered : BodyStmt.Paths.ProductDefinition value :=
      .branch (.scalar .literal) (.scalar .integer) (.scalar .integer)
    let setup := { table with
      consts := table.consts.insert "N" ⟨default,0,some value,0,false⟩
      constTys := table.constTys.insert "N" .int
      body := Check.freshBody (.const false), inMono := false, within := none }
    let .ok (_,assigned) := (Check.exprAt 32 value (some .int)).run setup
      | throw <| IO.userError "single conditional constant failed to check"
    let back := { assigned with body := table.body, inMono := table.inMono, within := table.within }
    checkTyped (matched nameN) none (.int (if choose then 3 else 7)) (start := back)
  IO.println "Checked both outcomes of a constant conditional with an ordinary alternative"
  -- Only the outer wrapper is skipped. The inner block has its own check.
  let answer : SExpr := .mk (.int 11) ⟨1980,1982⟩
  let inner : SExpr := .mk (.block (.mk [] answer ⟨1978,1984⟩)) ⟨1978,1984⟩
  let outer : SExpr := .mk (.block (.mk [] inner ⟨1976,1986⟩)) ⟨1976,1986⟩
  let choice : SExpr := .mk (.if_ (.mk (.bool false) ⟨1960,1965⟩)
    (.mk [] (.mk (.int 5) ⟨1968,1969⟩) ⟨1966,1971⟩) (some outer)) ⟨1957,1986⟩
  have _covered : BodyStmt.Paths.ProductDefinition choice :=
    .branch (.scalar .literal) (.scalar .integer) (.tailBlock (.tailBlock (.scalar .integer)))
  let setup := { table with
    consts := table.consts.insert "N" ⟨default,0,some choice,0,false⟩
    constTys := table.constTys.insert "N" .int
    body := Check.freshBody (.const false), inMono := false, within := none }
  let .ok (_,assigned) := (Check.exprAt 32 choice (some .int)).run setup
    | throw <| IO.userError "wrapped conditional constant failed to check"
  let back := { assigned with body := table.body, inMono := table.inMono, within := table.within }
  let cx := Cx.forCall back 0 "test" "test"
  unless (cx.tyAtRec 0 outer.sp).isNone && (cx.wantAtRec 0 outer.sp).isNone &&
      cx.tyAtRec 0 inner.sp == some .int && cx.tyAtRec 0 answer.sp == some .int do
    throw <| IO.userError "conditional must peel exactly one block"
  checkTyped (matched nameN) none (.int 11) (start := back)
  IO.println "Checked exactly one peeled block in a constant conditional alternative"
  let left : SExpr := .mk (.int 1) ⟨2010,2011⟩
  let middle : SExpr := .mk (.int 2) ⟨2014,2015⟩
  let right : SExpr := .mk (.int 3) ⟨2018,2019⟩
  let prior : SExpr := .mk (.binary .add left middle) ⟨2010,2015⟩
  let sum : SExpr := .mk (.binary .add prior right) ⟨2010,2019⟩
  let first : SStmt := .let_ (.mk (.path ⟨[⟨"x",2006,2007⟩],⟨2006,2007⟩⟩) ⟨2006,2007⟩)
    none sum ⟨2002,2020⟩
  let other : SExpr := .mk (.bool false) ⟨2029,2034⟩
  let second : SStmt := .let_ (.mk (.path ⟨[⟨"y",2025,2026⟩],⟨2025,2026⟩⟩) ⟨2025,2026⟩)
    none other ⟨2021,2035⟩
  let result : SExpr := .mk (.path ⟨[⟨"x",2036,2037⟩],⟨2036,2037⟩⟩) ⟨2035,2038⟩
  let value : SExpr := .mk (.block (.mk [first,second] result ⟨2000,2039⟩)) ⟨2000,2039⟩
  let setup := { table with
    consts := table.consts.insert "N" ⟨default,0,some value,0,false⟩
    constTys := table.constTys.insert "N" .int
    body := Check.freshBody (.const false), inMono := false, within := none }
  let .ok (_,assigned) := (Check.exprAt 32 value (some .int)).run setup
    | throw <| IO.userError "constant block with two bindings failed to check"
  let back := { assigned with body := table.body, inMono := table.inMono, within := table.within }
  let cx := Cx.forCall back 0 "test" "test"
  for x in [left,middle,right,sum,result,value] do
    unless cx.tyAtRec 0 x.sp == some .int do
      throw <| IO.userError "the constant block lost an integer recording"
  unless cx.tyAtRec 0 other.sp == some .bool && (cx.tyAtRec 0 prior.sp).isNone &&
      (cx.wantAtRec 0 prior.sp).isNone do
    throw <| IO.userError "the second binding or skipped arithmetic prefix has the wrong recording"
  unless cx.resAtRec 0 ⟨2036,2037⟩ == some (.local_ "x") &&
      (cx.resAtRec 0 result.sp).isNone do
    throw <| IO.userError "the constant local must resolve at the inner path span only"
  checkTyped (matched nameN) none (.int 6) 15 (start := back)
  IO.println "Checked a constant block with two bindings and an unrecorded arithmetic prefix"
  let answer : SExpr := .mk (.int 11) ⟨2036,2038⟩
  let closed : SExpr := .mk (.block (.mk [first,second] answer ⟨2000,2039⟩)) ⟨2000,2039⟩
  have _covered : BodyStmt.Paths.ProductDefinition closed := by
    refine .block (.cons (.cons .nil)) ?_ (.scalar .integer)
    rintro arg ⟨_,_,_,hit⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false,first,second] at hit
    rcases hit with eq | eq <;> cases eq
    · exact .binary (.binary (.scalar .integer) (.scalar .integer)) (.scalar .integer)
    · exact .scalar .literal
  let setup := { setup with consts := table.consts.insert "N" ⟨default,0,some closed,0,false⟩ }
  let .ok (_,assigned) := (Check.exprAt 32 closed (some .int)).run setup
    | throw <| IO.userError "closed constant block with two bindings failed to check"
  let back := { assigned with body := table.body, inMono := table.inMono, within := table.within }
  checkTyped (matched nameN) none (.int 11) 15 (start := back)
  IO.println "Checked inferred constant bindings with distinct initializer and tail layouts"
  let shadow : SStmt := .let_ (.mk (.path ⟨[⟨"x",2025,2026⟩],⟨2025,2026⟩⟩) ⟨2025,2026⟩)
    none other ⟨2021,2035⟩
  let replaced : SExpr := .mk (.block (.mk [first,shadow] result ⟨2000,2039⟩)) ⟨2000,2039⟩
  let setup := { setup with
    consts := table.consts.insert "N" ⟨default,0,some replaced,0,false⟩
    constTys := table.constTys.insert "N" .bool }
  have _shadowed : BodyStmt.Paths.ScopedDefinition replaced := by
    refine .block (.cons (.cons .nil)) ?_
    intro ns arg loc
    dsimp only [first,shadow] at loc
    cases loc with
    | first => exact .inl (.binary (.binary (.scalar .integer) (.scalar .integer)) (.scalar .integer))
    | later loc =>
      cases loc with
      | first => exact .inl (.scalar .literal)
      | later loc =>
        cases loc
        exact .inr (.read List.mem_cons_self)
  let .ok (_,assigned) := (Check.exprAt 32 replaced (some .bool)).run setup
    | throw <| IO.userError "the shadowing constant block failed to check"
  let back := { assigned with body := table.body, inMono := table.inMono, within := table.within }
  let cx := Cx.forCall back 0 "test" "test"
  unless cx.tyAtRec 0 sum.sp == some .int && cx.tyAtRec 0 result.sp == some .bool &&
      cx.resAtRec 0 ⟨2036,2037⟩ == some (.local_ "x") do
    throw <| IO.userError "the second x must shadow the integer binding at the tail"
  checkTyped (matched nameN) none (.bool false) 15 (start := back)
  IO.println "Checked that a Boolean binding shadows an integer in a constant block"
  let aliasRhs : SExpr := .mk (.path ⟨[⟨"x",2030,2031⟩],⟨2030,2031⟩⟩) ⟨2029,2032⟩
  let aliasPat : _root_.Surface.Pattern := .mk (.path ⟨[⟨"y",2025,2026⟩],⟨2025,2026⟩⟩) ⟨2025,2026⟩
  let aliasStmt : SStmt := .let_ aliasPat none aliasRhs ⟨2021,2033⟩
  let aliasTail : SExpr := .mk (.path ⟨[⟨"y",2036,2037⟩],⟨2036,2037⟩⟩) ⟨2035,2038⟩
  let copy : SExpr := .mk (.block (.mk [first,aliasStmt] aliasTail ⟨2000,2039⟩)) ⟨2000,2039⟩
  have _reads : BodyStmt.Paths.ScopedInputs [first,aliasStmt] aliasTail := by
    intro ns arg loc
    dsimp only [first,aliasStmt,aliasPat] at loc
    cases loc with
    | first => exact .inl (.binary (.binary (.scalar .integer) (.scalar .integer)) (.scalar .integer))
    | later loc =>
      cases loc with
      | first => exact .inr (.read List.mem_cons_self)
      | later loc =>
        cases loc
        exact .inr (.read List.mem_cons_self)
  have _copy : BodyStmt.Paths.ScopedDefinition copy := .block (.cons (.cons .nil)) _reads
  let setup := { setup with
    consts := table.consts.insert "N" ⟨default,0,some copy,0,false⟩
    constTys := table.constTys.insert "N" .int }
  let .ok (_,assigned) := (Check.exprAt 32 copy (some .int)).run setup
    | throw <| IO.userError "a constant initializer could not see the preceding x"
  let back := { assigned with body := table.body, inMono := table.inMono, within := table.within }
  let cx := Cx.forCall back 0 "test" "test"
  unless cx.resAtRec 0 ⟨2030,2031⟩ == some (.local_ "x") &&
      cx.resAtRec 0 ⟨2036,2037⟩ == some (.local_ "y") do
    throw <| IO.userError "the initializer and tail must read different bindings"
  checkTyped (matched nameN) none (.int 6) 15 (start := back)
  let early : SExpr := .mk (.path ⟨[⟨"y",2030,2031⟩],⟨2030,2031⟩⟩) ⟨2029,2032⟩
  let premature : SStmt := .let_ aliasPat none early ⟨2021,2033⟩
  let bad : SExpr := .mk (.block (.mk [first,premature] aliasTail ⟨2000,2039⟩)) ⟨2000,2039⟩
  let .error _ := (Check.exprAt 32 bad (some .int)).run setup
    | throw <| IO.userError "a binding became visible to its own initializer"
  IO.println "Checked preceding and premature local reads in inferred constant initializers"
  -- The same right-first outer pair uses a width hint only in
  -- the byte case. Its inner product checks the left factor first.
  for bits in [false,true] do
    let l : SExpr := .mk (.int 2) ⟨1880,1881⟩
    let x : SExpr := .mk (if bits then .bitVec "3u8" else .int 3) ⟨1885,1888⟩
    let y : SExpr := .mk (.int 4) ⟨1891,1892⟩
    let product : SExpr := .mk (.binary .mul x y) ⟨1884,1893⟩
    let value : SExpr := .mk (.binary .add l product) ⟨1880,1893⟩
    let ty := if bits then Check.Ty.bv false 8 else .int
    let setup := { table with
      consts := table.consts.insert "N" ⟨default,0,some value,0,false⟩
      constTys := table.constTys.insert "N" ty
      body := Check.freshBody (.const false), inMono := false, within := none }
    let .ok (_,assigned) := (Check.exprAt 32 value (some ty)).run setup
      | throw <| IO.userError "nested arithmetic in a constant failed to check"
    let back := { assigned with body := table.body, inMono := table.inMono, within := table.within }
    let cx := Cx.forCall back 0 "test" "test"
    for operand in [l,x,y,product] do
      unless cx.tyAtRec 0 operand.sp == some ty do
        throw <| IO.userError "nested arithmetic lost the common layout"
    let answer := if bits then TypedTLA.Val.bv .unsigned .w8 (BitVec.ofNat 8 14) else .int 14
    checkTyped (matched nameN) none answer 12 (start := back)
  IO.println "Checked nested constant products and sums at Int and inferred byte widths"
  -- A nested implication retains its own entry. Reassociating
  -- (false => true) => false would change the answer to true.
  for (op,answer) in [(_root_.Surface.BinaryOp.implies,false),(.and,false),(.or,true)] do
    let x : SExpr := .mk (.bool false) ⟨1881,1886⟩
    let y : SExpr := .mk (.bool true) ⟨1890,1894⟩
    let z : SExpr := .mk (.bool false) ⟨1899,1904⟩
    let antecedent : SExpr := .mk (.binary .implies x y) ⟨1880,1895⟩
    let value : SExpr := .mk (.binary op antecedent z) ⟨1880,1904⟩
    let setup := { table with
      consts := table.consts.insert "N" ⟨default,0,some value,0,false⟩
      constTys := table.constTys.insert "N" .bool
      body := Check.freshBody (.const false), inMono := false, within := none }
    let .ok (_,assigned) := (Check.exprAt 32 value (some .bool)).run setup
      | throw <| IO.userError "logical constant failed to check"
    let back := { assigned with body := table.body, inMono := table.inMono, within := table.within }
    let cx := Cx.forCall back 0 "test" "test"
    for operand in [x,y,antecedent,z] do
      unless cx.tyAtRec 0 operand.sp == some .bool do
        throw <| IO.userError "logical constant lost its checked operand"
    checkTyped (matched nameN) none (.bool answer) 12 (start := back)
  IO.println "Checked logical constant operands including a left-nested implication"
  -- Four terms leave two syntactic prefixes without exprAt calls.
  for logic in [false,true] do
    let leaf := fun n i => _root_.Surface.Expr.mk (if logic then .bool (n == (3 : Int)) else .int n) ⟨i,i+1⟩
    let op := if logic then _root_.Surface.BinaryOp.or else .add
    let x := leaf 1 1880
    let y := leaf 2 1884
    let z := leaf 3 1888
    let w := leaf 4 1892
    let two : SExpr := .mk (.binary op x y) ⟨1880,1885⟩
    let three : SExpr := .mk (.binary op two z) ⟨1880,1889⟩
    let value : SExpr := .mk (.binary op three w) ⟨1880,1893⟩
    let ty := if logic then Check.Ty.bool else .int
    let setup := { table with
      consts := table.consts.insert "N" ⟨default,0,some value,0,false⟩
      constTys := table.constTys.insert "N" ty
      body := Check.freshBody (.const false), inMono := false, within := none }
    let .ok (_,assigned) := (Check.exprAt 32 value (some ty)).run setup
      | throw <| IO.userError "flattened constant failed to check"
    let back := { assigned with body := table.body, inMono := table.inMono, within := table.within }
    let cx := Cx.forCall back 0 "test" "test"
    for operand in [x,y,z,w,value] do
      unless cx.tyAtRec 0 operand.sp == some ty do
        throw <| IO.userError "flattened constant lost a visited type"
    for omitted in [two,three] do
      unless (cx.tyAtRec 0 omitted.sp).isNone && (cx.wantAtRec 0 omitted.sp).isNone do
        throw <| IO.userError "a skipped constant prefix gained a type or conversion"
    checkTyped (matched nameN) none (if logic then .bool true else .int 10) 15 (start := back)
  IO.println "Checked absent type and conversion slots at both skipped constant prefixes"
  -- The left division is flattened. Its right sibling has the same
  -- operator but is visited in full. Flattening both would give 1.
  let dividend : SExpr := .mk (.bitVec "48u8") ⟨1880,1884⟩
  let half : SExpr := .mk (.int 2) ⟨1887,1888⟩
  let six : SExpr := .mk (.bitVec "6u8") ⟨1892,1895⟩
  let third : SExpr := .mk (.int 3) ⟨1898,1899⟩
  let firstDiv : SExpr := .mk (.binary .div dividend half) ⟨1880,1888⟩
  let lastDiv : SExpr := .mk (.binary .div six third) ⟨1892,1899⟩
  let quotient : SExpr := .mk (.binary .div firstDiv lastDiv) ⟨1880,1900⟩
  have _covered : BodyStmt.Paths.ProductDefinition quotient := by
    exact .binary (.binary (.scalar .digits) (.scalar .integer))
      (.binary (.scalar .digits) (.scalar .integer))
  let byte := Check.Ty.bv false 8
  let setup := { table with
    consts := table.consts.insert "N" ⟨default,0,some quotient,0,false⟩
    constTys := table.constTys.insert "N" byte
    body := Check.freshBody (.const false), inMono := false, within := none }
  let .ok (_,assigned) := (Check.exprAt 32 quotient (some byte)).run setup
    | throw <| IO.userError "byte division chain failed to check"
  let back := { assigned with body := table.body, inMono := table.inMono, within := table.within }
  let cx := Cx.forCall back 0 "test" "test"
  unless (cx.tyAtRec 0 firstDiv.sp).isNone && (cx.wantAtRec 0 firstDiv.sp).isNone do
    throw <| IO.userError "left quotient acquired a recording"
  for operand in [dividend,half,six,third,lastDiv,quotient] do
    unless cx.tyAtRec 0 operand.sp == some byte do
      throw <| IO.userError "division lost a checked byte operand"
  checkTyped (matched nameN) none (.bv .unsigned .w8 (BitVec.ofNat 8 12)) 12 (start := back)
  IO.println "Checked skipped left and visited right quotients in a byte constant"
  let .ok (_,post) := (Check.exprAt 32 (matched keyExpr) none).run warm
    | throw <| IO.userError "constant scrutinee failed to check"
  let cx := Cx.forCall post 0 "test" "test"
  let .error "translator: the constant K needs itself" :=
      tr 16 .empty (fun _ => none) { cx with consts := ["K"] } (matched keyExpr)
    | throw <| IO.userError "constant scrutinee bypassed the active stack"
  let packet := { warm with
    types := warm.types.push ⟨"Packet",.struct
      [⟨"flag",.bool⟩,⟨"mode",.def_ 0⟩,⟨"value",.def_ 1⟩]⟩
    typeUnits := warm.typeUnits.push 0
    names := warm.names.insert "Packet" (.def_ 2) }
  let row : SExpr := .mk (.struct (name "Packet" ⟨2890,2896⟩) []
    [(⟨"value",2900,2905⟩,some member),(⟨"flag",2907,2911⟩,some keyExpr),
     (⟨"mode",2913,2917⟩,some tag)] none) ⟨2890,2919⟩
  checkTyped row none (.pair (.bool true) (.pair (.inr (.bool false)) (.inl (.bool false))))
    (start := packet)
  let .ok (_,afterRow) := (Check.exprAt 32 row none).run packet
    | throw <| IO.userError "constructor and constant fields did not check"
  let cx := Cx.forCall afterRow 0 "test" "test"
  let .error "translator: the constant K needs itself" :=
      tr 16 .empty (fun _ => none) { cx with consts := ["K"] } row
    | throw <| IO.userError "field translation dropped the recursive constant stack"

private def checkJoinSpans (sites : SExpr → Except BodyLimits.Occurrence.Failure Unit) : IO Unit := do
  let root : Span := ⟨2000,2040⟩
  let nested : Span := ⟨2017,2040⟩
  let test : Span := ⟨2020,2024⟩
  let wrapper : Span := ⟨2035,2040⟩
  let choice := fun stamp =>
    let last := _root_.Surface.Expr.mk (.block (.mk [] (.mk (.int 2) ⟨2037,2038⟩) wrapper)) wrapper
    let next := _root_.Surface.Expr.mk (.if_ (.mk (.bool true) test)
      (.mk [] (.mk (.int 1) ⟨2027,2028⟩) ⟨2025,2030⟩) (some last)) stamp
    _root_.Surface.Expr.mk (.if_ (.mk (.bool false) ⟨2003,2008⟩)
      (.mk [] (.mk (.int 0) ⟨2011,2012⟩) ⟨2009,2014⟩) (some next)) root
  let .ok () := sites (choice nested)
    | throw <| IO.userError "distinct conditional join stamps failed the source walk"
  for collision in [root,test,wrapper] do
    let .error (.alias 0 (.expression,lo,hi)) := sites (choice collision)
      | throw <| IO.userError "source walk accepted an aliased conditional join stamp"
    unless lo == collision.lo && hi == collision.hi do
      throw <| IO.userError "wrong conditional join collision"
  IO.println "Checked nested join stamps against the root, a test and a peeled wrapper"

private def checkPayloadSpans (sites : SExpr → Except BodyLimits.Occurrence.Failure Unit) : IO Unit := do
  let name := fun (text : String) (s : Span) => _root_.Surface.Path.mk [⟨text,s⟩] s
  let pat := fun n s => Pattern.mk (.path (name n s)) s
  let parent : Span := ⟨2300,2320⟩
  let left : Span := ⟨2303,2304⟩
  let right : Span := ⟨2314,2315⟩
  let field : Ident := ⟨"x",left⟩
  let payloads := fun (second : Span) =>
    let children := [pat "x" left,pat "y" second]
    let ctor := name "A" ⟨2300,2301⟩
    [_root_.Surface.Pattern.mk (.positional ctor children) parent,
      .mk (.tuple children) parent,
      .mk (.named ctor [(field,none),(⟨"y",2306,2307⟩,some (pat "y" second))] false) parent]
  let matched := fun q => _root_.Surface.Expr.mk (.match_ (.mk (.bool true) ⟨2293,2297⟩)
    [.mk q (.mk (.bool false) ⟨2324,2329⟩) ⟨2300,2329⟩]) ⟨2290,2330⟩
  for q in payloads right do
    let .ok () := sites (matched q)
      | throw <| IO.userError "distinct pattern spans failed the source walk"
  for collision in [left,parent] do
    for q in payloads collision do
      let .error (.alias 0 (.pattern,lo,hi)) := sites (matched q)
        | throw <| IO.userError "source walk accepted conflicting pattern spans"
      unless lo == collision.lo && hi == collision.hi do
        throw <| IO.userError "source walk reported the wrong pattern collision"
  IO.println "Checked pattern occurrence budget for positional, tuple and shorthand sibling collisions"

private def checkMatchSubjects (seed : Check.St)
    (sites : SExpr → Except BodyLimits.Occurrence.Failure Unit) : IO Unit := do
  let name := fun (text : String) (s : Span) => _root_.Surface.Path.mk [⟨text,s⟩] s
  let pat := fun n s => Pattern.mk (.path (name n s)) s
  let read := fun n s => _root_.Surface.Expr.mk (.path (name n s)) s
  let first : SExpr := .mk (.set []) ⟨1724,1726⟩
  let item : SExpr := .mk (.path (name "item" ⟨1740,1744⟩)) ⟨1740,1744⟩
  let second : SExpr := .mk (.set [item]) ⟨1739,1745⟩
  let branches : List _root_.Surface.Arm := [
    .mk (.mk (.bool false) ⟨1715,1720⟩) first ⟨1715,1726⟩,
    .mk (.mk (.path (name "item" ⟨1729,1733⟩)) ⟨1729,1733⟩) second ⟨1729,1745⟩]
  let .ok (some 1,_) := (BodyExpr.armProbe branches).run seed
    | throw <| IO.userError "the second arm no longer supplies the initializer type"
  for flag in [false,true] do
    let input : SExpr := .mk (.bool flag) ⟨1707,1712⟩
    let init : SExpr := .mk (.match_ input branches) ⟨1700,1747⟩
    let .ok () := sites init | throw <| IO.userError "initializer arm sites overlap"
    for mono in [false,true] do
      let initial := { seed with inMono := mono }
      let .ok (_,post) := (Check.exprAt 32 init none).run initial
        | throw <| IO.userError "inferred match initializer failed to check"
      let cx := Cx.forCall post 0 "test" "test"
      unless cx.tyAtRec 0 input.sp == some .bool && cx.tyAtRec 0 item.sp == some .bool &&
          cx.tyAtRec 0 first.sp == some (.set .bool) && cx.tyAtRec 0 second.sp == some (.set .bool) do
        throw <| IO.userError "inferred match lost scrutinee or scoped arm types"
      let .ok () := BodyLimits.Failure.visit 1000
          ⟨BodyStmt.scanCx cx,Thunk.mk fun _ => some initial⟩ 16 (.value init)
        | throw <| IO.userError "inferred match failed to scan"
      let .ok term := tr 16 .empty (fun _ => none) cx init
        | throw <| IO.userError "inferred match failed to translate"
      let .ok actual := TypedTLA.evalM elabCfg .empty (fun _ => none) term.tm.e
        | throw <| IO.userError "inferred match failed to evaluate"
      unless actual == (if flag then .set [.bool true] else .set []) do
        throw <| IO.userError s!"match evaluated in the wrong arm or scope for {flag}: {repr actual}"
  IO.println "Checked match initializer inference order and scoped arm evaluation"
  -- The second arm is checked first and shadows the outer item.
  let innerPos : Span := ⟨1708,1712⟩
  let subject : SExpr := .mk (.path (name "item" innerPos)) ⟨1707,1713⟩
  let localMatch : SExpr := .mk (.match_ subject branches) ⟨1700,1747⟩
  for flag in [false,true] do
    let code := _root_.Surface.Block.mk
      [.let_ (pat "item" ⟨1670,1674⟩) none (.mk (.bool flag) ⟨1677,1682⟩) ⟨1666,1683⟩,
       .let_ (pat "result" ⟨1689,1695⟩) none localMatch ⟨1685,1748⟩]
      (read "result" ⟨1750,1756⟩) ⟨1665,1757⟩
    let wrapped : SExpr := .mk (.block code) ⟨1665,1757⟩
    let .ok () := sites wrapped | throw <| IO.userError "local match sites overlap"
    for mono in [false,true] do
      let initial := { seed with inMono := mono }
      let .ok (_,post) := (Check.exprAt 48 wrapped none).run initial
        | throw <| IO.userError "local match failed to check"
      let cx := Cx.forCall post 0 "test" "test"
      unless cx.resAtRec 0 innerPos == some (.local_ "item") &&
          (cx.resAtRec 0 subject.sp).isNone && cx.tyAtRec 0 subject.sp == some .bool &&
          cx.resAtRec 0 item.sp == some (.local_ "item") do
        throw <| IO.userError "local subject or arm read lost its own recording"
      let bound := cx.bind "item"
      let env := fun x => if x == bound.name "item" then some TypedTLA.Ty.bool else none
      let .error _ := tr 1 .empty env bound subject
        | throw <| IO.userError "local subject skipped its name step"
      let .ok ⟨.bool,_⟩ := tr 2 .empty env bound subject
        | throw <| IO.userError "local subject failed at two fuel"
      let .ok term := tr 32 .empty (fun _ => none) cx wrapped
        | throw <| IO.userError "local match failed to translate"
      let .ok result := TypedTLA.evalM elabCfg .empty (fun _ => none) term.tm.e
        | throw <| IO.userError "local match failed to evaluate"
      unless result == (if flag then .set [.bool true] else .set []) do
        throw <| IO.userError "arm binding changed the local subject"
  -- Returning the outer item here would produce {false}. Keep the
  -- same-name subject above as a separate resolution control.
  let pick : SExpr := .mk (.path (name "pick" innerPos)) ⟨1707,1713⟩
  let distinct : SExpr := .mk (.match_ pick branches) ⟨1700,1747⟩
  let captureBlock := _root_.Surface.Block.mk
    [.let_ (pat "item" ⟨1648,1652⟩) none (.mk (.bool false) ⟨1655,1660⟩) ⟨1644,1661⟩,
     .let_ (pat "pick" ⟨1670,1674⟩) none (.mk (.bool true) ⟨1677,1681⟩) ⟨1666,1683⟩,
     .let_ (pat "result" ⟨1689,1695⟩) none distinct ⟨1685,1748⟩]
    (read "result" ⟨1750,1756⟩) ⟨1643,1757⟩
  let capture : SExpr := .mk (.block captureBlock) ⟨1643,1757⟩
  let .ok () := sites capture | throw <| IO.userError "arm capture sites overlap"
  for mono in [false,true] do
    checkTyped capture none (.set [.bool true]) (start := { seed with inMono := mono })
  IO.println "Checked local scrutinee resolution before an inferred arm shadows its name"

#eval show IO Unit from do
  let seed : Check.St :=
    { units := #[default], model := default, record := true, within := some "test" }
  let start := { seed with
    types := #[⟨"Box",.struct [⟨"n",.int⟩,⟨"flag",.bool⟩]⟩]
    typeUnits := #[0]
    names := seed.names.insert "Box" (.def_ 0)
    derived := [(0,"flag","Box::flag",.int),(0,"extra","Box::extra",.int)] }
  let path := _root_.Surface.Path.mk [⟨"Box",801,804⟩] ⟨801,804⟩
  let box : SExpr := .mk (.struct path []
    [(⟨"flag",806,810⟩,some (.mk (.bool true) ⟨812,816⟩)),
     (⟨"n",818,819⟩,some (.mk (.int 7) ⟨821,822⟩))] none) ⟨801,824⟩
  let access := fun name => _root_.Surface.Expr.mk (.field box ⟨name,825,829⟩) ⟨801,829⟩
  let .ok (v,st) := (Check.exprAt 32 (access "flag") none).run start
    | throw <| IO.userError "stored field did not check"
  let c := Cx.forCall st 0 "test" "test"
  unless v.ty == .bool && (c.resAtRec 0 ⟨825,829⟩).isNone do
    throw <| IO.userError "derived field shadowed the stored field"
  let scan := fun (cx : Cx) => BodyLimits.Failure.visit 1000
    ⟨BodyStmt.scanCx cx,Thunk.mk fun _ => some start⟩ 16 (.value (access "flag"))
  let .ok () := scan c
    | throw <| IO.userError "stored field failed to scan"
  let project := fun (name : String) (want : Option Check.Ty) (expected : TypedTLA.Val) => do
    let e := access name
    let .ok (_,post) := (Check.exprAt 32 e want).run start
      | throw <| IO.userError s!"projection of {name} did not check"
    let cx := Cx.forCall post 0 "test" "test"
    unless cx.wantAtRec 0 e.sp == want do
      throw <| IO.userError s!"wrong conversion recorded for {name}"
    let .ok () := BodyLimits.Failure.visit 1000
        ⟨BodyStmt.scanCx cx,Thunk.mk fun _ => some start⟩ 16 (.value e)
      | throw <| IO.userError s!"projection of {name} failed to scan"
    let .ok term := tr 16 .empty (fun _ => none) cx e
      | throw <| IO.userError s!"projection of {name} failed to translate"
    let .ok actual := TypedTLA.evalM elabCfg .empty (fun _ => none) term.tm.e
      | throw <| IO.userError s!"projection of {name} failed to evaluate"
    unless actual == expected do
      throw <| IO.userError s!"projection of {name} evaluated to {repr actual}"
  project "flag" none (.bool true)
  project "n" (some .nat) (.int 7)
  IO.println "Checked stored fields in declaration order with and without a conversion"
  let polluted := { st with resAt := st.resAt.insert (0,825,829) (.fn "Box::flag") }
  let .error ⟨.limit .siteConflict,0,"test",⟨825,829⟩,_⟩ := scan { c with st := polluted }
    | throw <| IO.userError "stored field accepted an inherited resolution"
  let .ok (other,after) := (Check.exprAt 32 (access "extra") none).run start
    | throw <| IO.userError "missing stored field failed to resolve a derived field"
  let some (.fn "Box::extra") := after.resAt.get? (0,825,829)
    | throw <| IO.userError "derived field did not record its key"
  unless other.ty == .int do throw <| IO.userError "wrong derived field type"
  IO.println "Checked stored fields, inherited resolution rejection and derived fallback"
  let key := "Box::extra"
  let inner : SExpr := .mk (.field (.mk .selfValue ⟨910,914⟩) ⟨"n",915,916⟩) ⟨910,916⟩
  let fn : _root_.Surface.FnItem := ⟨false,.fn,⟨"extra",881,886⟩,some ⟨.move,887,891⟩,[],
    .mk (.path ⟨[⟨"Int",896,899⟩],⟨896,899⟩⟩ []) ⟨896,899⟩,
    .mk [] inner ⟨908,918⟩,⟨878,918⟩,[]⟩
  let setup := { start with
    derived := [(0,"extra",key,.int)]
    callables := start.callables.insert key (.fn [.def_ 0] .int)
    fnDefs := start.fnDefs.insert key (fn,0)
    within := some key
    body := {ctx := .fn, hasSelf := true, selfTy := .def_ 0} }
  let .ok (_,recorded) := (Check.exprAt 32 inner (some .int)).run setup
    | throw <| IO.userError "failed to check the derived field body"
  let extra := access "extra"
  for mono in [false,true] do
    let caller := { recorded with within := some "test", body := start.body, inMono := mono }
    let .ok (_,checked) := (Check.exprAt 32 extra none).run caller
      | throw <| IO.userError "derived field did not check"
    let cx := Cx.forCall checked 0 "test" "test"
    let member : Span := ⟨825,829⟩
    let some (.fn k) := cx.resAtRec 0 member
      | throw <| IO.userError "missing derived dispatch"
    unless k == key && cx.derivedKey (.def_ 0) "extra" == some k do
      throw <| IO.userError "derived key disagrees with checker dispatch"
    let scanExtra := fun (c : Cx) => BodyLimits.Failure.visit 1000
      ⟨BodyStmt.scanCx c,Thunk.mk fun _ => some caller⟩ 32 (.value extra)
    let .ok () := scanExtra cx
      | throw <| IO.userError "failed to scan the derived invocation"
    let .ok term := tr 32 .empty (fun _ => none) cx extra
      | throw <| IO.userError "failed to translate the derived invocation"
    let .ok (.int 7) := TypedTLA.evalM elabCfg .empty (fun _ => none) term.tm.e
      | throw <| IO.userError "derived invocation lost its receiver"
    let .ok (_,conflict) := (Check.noteRes member (.fn "Other::extra")).run checked
      | throw <| IO.userError "failed to record a conflicting method"
    let .error ⟨.limit .siteConflict,0,"test",⟨825,829⟩,_⟩ := scanExtra { cx with st := conflict }
      | throw <| IO.userError "conflicting method resolution survived scanning"
  IO.println "Checked ordinary and specialized derived fields with a stored receiver projection"
  let boxName := fun s => _root_.Surface.Path.mk [⟨"Box",s⟩] s
  let later : SExpr := .mk (.struct (boxName ⟨835,838⟩) []
    [(⟨"n",840,841⟩,some (.mk (.int 19) ⟨843,845⟩)),
     (⟨"flag",847,851⟩,some (.mk (.bool false) ⟨853,858⟩))] none) ⟨835,860⟩
  for mono in [false,true] do
    let caller := { recorded with within := some "test", body := start.body, inMono := mono }
    for member in ["n","extra"] do
      for update in [false,true] do
        let prior := if update then [] else
          [(Ident.mk "flag" ⟨777,781⟩,some (_root_.Surface.Expr.mk (.bool true) ⟨783,787⟩))]
        let row : SExpr := .mk (.struct (boxName ⟨770,773⟩) []
          (prior ++ [(⟨"n",798,799⟩,some (access member))]) (if update then some later else none))
          ⟨770,862⟩
        let .ok (_,post) := (Check.exprAt 32 row none).run caller
          | throw <| IO.userError "nested field access failed to check"
        let cx := Cx.forCall post 0 "test" "test"
        let expected := if member == "n" then none else some (_root_.Surface.Check.Res.fn key)
        unless cx.resAtRec 0 ⟨825,829⟩ == expected do
          throw <| IO.userError "nested field access confused stored and derived dispatch"
        let .ok () := BodyLimits.Failure.visit 1000
            ⟨BodyStmt.scanCx cx,Thunk.mk fun _ => some caller⟩ 32 (.value row)
          | throw <| IO.userError "nested field access failed to scan"
        let .ok term := tr 32 .empty (fun _ => none) cx row
          | throw <| IO.userError "nested field access failed to translate"
        unless TypedTLA.evalM elabCfg .empty (fun _ => none) term.tm.e ==
            .ok (.pair (.int 7) (.bool (!update))) do
          throw <| IO.userError "nested field used the wrong receiver or lost a sibling"
  IO.println "Checked stored and derived field overrides after a sibling or above a computed base"
  let decl : _root_.Surface.Item := .struct ⟨⟨"Box",850,853⟩,[],
    [⟨⟨"n",858,859⟩,fn.ret,⟨858,864⟩⟩],[fn],⟨844,919⟩⟩
  let both := { seed with units := #[⟨⟨[decl]⟩,"root.spock","",none,[]⟩,
                                      ⟨⟨[decl]⟩,"leaf.spock","leaf::",none,[]⟩] }
  let .ok (_,declared) := BodyHistory.declarations.run both
    | throw <| IO.userError "failed to register same-named structs in separate units"
  let qualified := Cx.forCall declared 0 "test" "test"
  for name in ["Box","leaf::Box"] do
    let some (.def_ owner) := declared.names.get? name
      | throw <| IO.userError s!"missing owner {name}"
    let .ok (some (method,.int),_) := (Check.derivedField owner "extra").run declared
      | throw <| IO.userError s!"missing registered field for {name}"
    unless method == s!"{name}::extra" && qualified.derivedKey (.def_ owner) "extra" == some method do
      throw <| IO.userError s!"incorrect derived method key for {name}"
  IO.println "Checked derived method registration across same-named owners in distinct units"
  let name := fun (text : String) (s : Span) => _root_.Surface.Path.mk [⟨text,s⟩] s
  let pat := fun n s => Pattern.mk (.path (name n s)) s
  let read := fun n s => _root_.Surface.Expr.mk (.path (name n s)) s
  let ann : _root_.Surface.TypeExpr := .mk (.path (name "Int" ⟨795,798⟩) []) ⟨795,798⟩
  let block := fun (rhs : SExpr) => _root_.Surface.Block.mk
    [.let_ (pat "first" ⟨764,769⟩) none (.mk (.int 0) ⟨772,773⟩) ⟨760,774⟩,
     .let_ (pat "value" ⟨788,793⟩) (some ann) rhs ⟨784,830⟩,
     .let_ (pat "last" ⟨835,839⟩) none (read "value" ⟨842,847⟩) ⟨831,848⟩]
    (read "last" ⟨849,853⟩) ⟨759,855⟩
  let sites := fun e => BodyLimits.Occurrence.check
    [⟨[.fn { fn with selfParam := none, body := block e }]⟩] 0
  for rhs in [access "n",extra] do
    let .ok () := sites rhs
      | throw <| IO.userError "distinct receiver and field slots rejected"
    let .error (.alias 0 (.expression,801,824)) := sites (.mk rhs.k box.sp)
      | throw <| IO.userError "receiver aliased to its field passed the occurrence check"
    for mono in [false,true] do
      let caller := { recorded with within := some "test", body := start.body, inMono := mono }
      let .ok (_,pred) := (Check.blockAt 32 (block rhs) (some .int)).run caller
        | throw <| IO.userError "annotated field failed in value block"
      let .ok (_,action) := (Check.stepBlockAt 32 (block rhs) .int).run caller
        | throw <| IO.userError "annotated field failed in action block"
      for post in [pred,action] do
        let cx := Cx.forCall post 0 "test" "test"
        unless cx.tyAtRec 0 box.sp == some (.def_ 0) && cx.tyAtRec 0 rhs.sp == some .int do
          throw <| IO.userError "field initializer lost the receiver or field type in the suffix"
  IO.println "Checked receiver slots through annotated value and action lets and rejected span aliases"
  checkJoinSpans sites
  let left : Span := ⟨951,955⟩
  let middle : Span := ⟨981,985⟩
  let right : Span := ⟨1011,1015⟩
  let typed := fun n (offset : Nat) t (loc : Span) =>
    let ty : Span := ⟨offset+10,offset+13⟩
    _root_.Surface.Stmt.let_ (pat n ⟨offset+4,offset+8⟩)
      (some (.mk (.path (name t ty) []) ty)) (.mk .selfValue loc) ⟨offset,offset+21⟩
  for (pre,post) in [(left,right),(middle,right),(left,middle)] do
    let separate := pre != middle && post != middle
    let code := _root_.Surface.Block.mk
      [typed "first" 935 "Nat" pre, typed "value" 965 "Int" middle, typed "last" 995 "Nat" post]
      (read "value" ⟨1020,1025⟩) ⟨934,1026⟩
    let check := BodyLimits.Occurrence.check [⟨[.fn { fn with body := code }]⟩] 0
    if separate then
      let .ok () := check | throw <| IO.userError "separate initializer addresses were rejected"
    else
      let .error (.alias 0 (.expression,981,985)) := check
        | throw <| IO.userError "an aliased conversion escaped the occurrence check"
    for mono in [false,true] do
      let initial : Check.St :=
        { units := #[default], model := default, record := true, within := some "test",
          inMono := mono, body := { ctx := .action, hasSelf := true, selfTy := .int } }
      let .ok (_,pred) := (Check.blockAt 32 code (some .int)).run initial
        | throw <| IO.userError "value conversion sequence failed"
      let .ok (_,action) := (Check.stepBlockAt 32 code .int).run initial
        | throw <| IO.userError "action conversion sequence failed"
      for final in [pred,action] do
        let cx := Cx.forCall final 0 "test" "test"
        let unused := BodyQuant.wantAddress cx middle (if mono then none else some "test")
        unless cx.wantAtRec 0 pre == some .nat && cx.wantAtRec 0 post == some .nat &&
            cx.wantAtRec 0 middle == (if separate then none else some .nat) &&
            (BodyQuant.wantSlot unused final).isNone do
          throw <| IO.userError "neighboring conversions changed the wrong initializer or owner"
  IO.println "Checked prefix and suffix conversions in value and action blocks"
  let outer : Span := ⟨1030,1063⟩
  for aliasing in [false,true] do
    let loc : Span := if aliasing then outer else ⟨1050,1054⟩
    let nested : SExpr := .mk (.block (.mk [typed "inner" 1034 "Nat" loc]
      (.mk .selfValue ⟨1057,1061⟩) outer)) outer
    if aliasing then
      let .error (.alias 0 (.expression,1030,1063)) := sites nested
        | throw <| IO.userError "a nested binding shared the block expression slot"
    else
      let .ok () := sites nested
        | throw <| IO.userError "disjoint nested binding rejected"
    for mono in [false,true] do
      let initial : Check.St :=
        { units := #[default], model := default, record := true, within := some "test",
          inMono := mono, body := { ctx := .action, hasSelf := true, selfTy := .int } }
      let .ok (_,inside) := (Check.exprBodyAt 32 nested (some .int)).run initial
        | throw <| IO.userError "nested conversion failed before the block stamp"
      let cx := Cx.forCall inside 0 "test" "test"
      unless cx.wantAtRec 0 loc == some .nat && (cx.wantAtRec 0 outer).isSome == aliasing do
        throw <| IO.userError "wrong conversion destination at the nested block exit"
  IO.println "Checked nested binding conversions before the initializer stamp"
  let container : Span := ⟨1070,1085⟩
  let first : SExpr := .mk .selfValue ⟨1071,1075⟩
  for aliasing in [false,true] do
    let last : SExpr := .mk .selfValue (if aliasing then container else ⟨1080,1084⟩)
    let items := [first,last]
    for (kind,want) in [(ExprKind.tuple items,Check.Ty.tuple [.nat,.nat]),
        (.seq items,.seq .nat),(.set items,.set .nat),(.map [(first,last)],.map .nat .nat)] do
      let rhs : SExpr := .mk kind container
      if aliasing then
        let .error (.alias 0 (.expression,1070,1085)) := sites rhs
          | throw <| IO.userError "a collection child shared the parent slot"
      else
        let .ok () := sites rhs
          | throw <| IO.userError "disjoint collection children rejected"
      for mono in [false,true] do
        let initial : Check.St :=
          { units := #[default], model := default, record := true, within := some "test",
            inMono := mono, body := { ctx := .action, hasSelf := true, selfTy := .int } }
        let .ok (_,inside) := (Check.exprBodyAt 32 rhs (some want)).run initial
          | throw <| IO.userError "collection child check failed before the parent stamp"
        let cx := Cx.forCall inside 0 "test" "test"
        unless cx.wantAtRec 0 first.sp == some .nat && cx.wantAtRec 0 last.sp == some .nat &&
            (cx.wantAtRec 0 container).isSome == aliasing do
          throw <| IO.userError "a collection conversion reached the wrong destination"
  IO.println "Checked tuple, sequence, set and map conversions before the parent stamp"
  let accessSite : Span := ⟨1090,1132⟩
  for aliasing in [false,true] do
    let loc : Span := if aliasing then accessSite else ⟨1110,1114⟩
    let nested : SExpr := .mk (.block (.mk [typed "inner" 1094 "Nat" loc]
      (.mk .selfValue ⟨1117,1121⟩) ⟨1092,1123⟩)) ⟨1092,1123⟩
    let base : SExpr := .mk (.seq [nested]) ⟨1091,1124⟩
    let indexed : SExpr := .mk (.index base (.mk (.int 0) ⟨1125,1126⟩)) accessSite
    if aliasing then
      let .error (.alias 0 (.expression,1090,1132)) := sites indexed
        | throw <| IO.userError "nested index alias escaped the occurrence check"
    else
      let .ok () := sites indexed
        | throw <| IO.userError "separate nested index sites rejected"
    for mono in [false,true] do
      let initial : Check.St :=
        { units := #[default], model := default, record := true, within := some "test",
          inMono := mono, body := { ctx := .action, hasSelf := true, selfTy := .int } }
      let .ok (_,inside) := (Check.exprBodyAt 32 indexed (some .int)).run initial
        | throw <| IO.userError "index with a scoped sequence element failed"
      let cx := Cx.forCall inside 0 "test" "test"
      unless cx.wantAtRec 0 loc == some .nat && (cx.wantAtRec 0 accessSite).isSome == aliasing &&
          (cx.wantAtRec 0 base.sp).isNone && (cx.wantAtRec 0 nested.sp).isNone do
        throw <| IO.userError "an inner conversion reached the wrong operand site"
  IO.println "Checked conversion inside a block in an indexed sequence"
  let ifSite : Span := ⟨1140,1220⟩
  let branch : Span := ⟨1160,1220⟩
  let condition := fun (pos : Nat) => _root_.Surface.Expr.mk (.bool false) ⟨pos,pos+5⟩
  for aliasing in [false,true] do
    let loc : Span := if aliasing then ifSite else ⟨1188,1192⟩
    let later := _root_.Surface.Block.mk [typed "inner" 1172 "Nat" loc]
      (.mk (.set [.mk .selfValue ⟨1195,1199⟩]) ⟨1194,1200⟩) ⟨1170,1202⟩
    let alternative : SExpr := .mk (.if_ (condition 1163) later
      (some (.mk (.set []) ⟨1214,1216⟩))) branch
    let rhs : SExpr := .mk (.if_ (condition 1143)
      (.mk [] (.mk (.set []) ⟨1150,1152⟩) ⟨1149,1153⟩) (some alternative)) ifSite
    if aliasing then
      let .error (.alias 0 (.expression,1140,1220)) := sites rhs
        | throw <| IO.userError "a branch conversion shared the conditional slot"
    else
      let .ok () := sites rhs | throw <| IO.userError "distinct conditional slots rejected"
    for mono in [false,true] do
      let initial : Check.St :=
        { units := #[default], model := default, record := true, within := some "test",
          inMono := mono, body := { ctx := .action, hasSelf := true, selfTy := .int } }
      for hint in [none,some (Check.Ty.set .int)] do
        let .ok (_,inside) := (Check.exprBodyAt 32 rhs hint).run initial
          | throw <| IO.userError "conditional conversion check failed"
        let cx := Cx.forCall inside 0 "test" "test"
        unless cx.wantAtRec 0 loc == some .nat && (cx.wantAtRec 0 ifSite).isSome == aliasing &&
            cx.tyAtRec 0 branch == some (.set .int) && (cx.wantAtRec 0 branch).isNone do
          throw <| IO.userError "the branch stamp changed a conditional destination"
  IO.println "Checked conditional conversion slots with direct and later branch inference"
  let membership : Span := ⟨1240,1298⟩
  let target := _root_.Surface.Expr.mk (.int 1) ⟨1290,1291⟩
  for (tail,domain) in [(ExprKind.selfValue,ExprKind.set [target]),
      (.bitVec "1i8",.set [target]),(.selfValue,.set []),
      (.selfValue,.range (.mk (.int 0) ⟨1286,1287⟩) target true)] do
    let inner : Span := ⟨1260,1264⟩
    let nested : SExpr := .mk (.block (.mk [typed "inner" 1244 "Nat" inner]
      (.mk .selfValue ⟨1268,1272⟩) ⟨1242,1274⟩)) ⟨1242,1274⟩
    let tuple : SExpr := .mk (.tuple [nested,.mk tail ⟨1275,1279⟩]) ⟨1241,1280⟩
    let lhs : SExpr := .mk (.component tuple 1 ⟨1281,1282⟩) ⟨1241,1282⟩
    let rhs : SExpr := .mk domain ⟨1285,1294⟩
    let expr : SExpr := .mk (.binary .in_ lhs rhs) membership
    let .ok () := sites expr | throw <| IO.userError "membership sites overlap"
    for mono in [false,true] do
      let initial : Check.St :=
        { units := #[default], model := default, record := true, within := some "test",
          inMono := mono, body := { ctx := .action, hasSelf := true, selfTy := .int } }
      let inside ← match (Check.exprBodyAt 32 expr (some .bool)).run initial with
        | .ok (_,post) => pure post
        | .error err => throw <| IO.userError s!"membership at {err.span.lo} failed with {err.msg}"
      let cx := Cx.forCall inside 0 "test" "test"
      unless cx.wantAtRec 0 inner == some .nat && (cx.wantAtRec 0 membership).isNone &&
          (cx.wantAtRec 0 lhs.sp).isNone && (cx.wantAtRec 0 rhs.sp).isNone do
        throw <| IO.userError "a membership probe changed an unrelated destination"
  IO.println "Checked nested conversion slots for all membership probe orders"
  let comparison : Span := ⟨1300,1360⟩
  let nestedSite : Span := ⟨1326,1330⟩
  let small : SExpr := .mk (.int 0) ⟨1302,1303⟩
  let elem : SExpr := .mk .selfValue ⟨1342,1346⟩
  let nonempty : SExpr := .mk (.set [elem]) ⟨1341,1347⟩
  let empty : SExpr := .mk (.set []) ⟨1302,1304⟩
  let comparisons := [_root_.Surface.BinaryOp.eq,.ne,.le]
  let numeric := [_root_.Surface.BinaryOp.lt,.gt,.ge,.xor,.shl,.shr,.add,.mul,.div,.rem]
  let bits : SExpr := .mk (.bitVec "1i8") ⟨1342,1345⟩
  for (first,last,ops) in [(small,elem,comparisons),(empty,nonempty,comparisons),
      (small,bits,numeric)] do
    let nested : SExpr := .mk (.block (.mk [typed "inner" 1310 "Nat" nestedSite]
      last ⟨1308,1350⟩)) ⟨1308,1350⟩
    for (l,r) in [(first,nested),(nested,first)] do
      for op in ops do
        let expr : SExpr := .mk (.binary op l r) comparison
        let .ok () := sites expr | throw <| IO.userError "comparison sites overlap"
        for mono in [false,true] do
          let initial := { seed with
            inMono := mono
            body := { ctx := .action, hasSelf := true, selfTy := .int } }
          let .ok (_,inside) := (Check.exprBodyAt 32 expr none).run initial
            | throw <| IO.userError s!"binary pair failed to check {repr op}"
          let cx := Cx.forCall inside 0 "test" "test"
          unless cx.wantAtRec 0 nestedSite == some .nat && (cx.wantAtRec 0 comparison).isNone &&
              (cx.tyAtRec 0 l.sp).isSome && (cx.tyAtRec 0 r.sp).isSome do
            throw <| IO.userError "comparison lost an operand stamp or changed the destination"
  IO.println "Checked comparison and numeric destinations in both sibling orders"
  let chainSite : Span := ⟨1400,1498⟩
  let intermediate : Span := ⟨1401,1464⟩
  let localSite : Span := ⟨1430,1434⟩
  let singleton := fun (pos : Nat) => ExprKind.set [.mk (.int 1) ⟨pos,pos+1⟩]
  for (op,atom,hint) in [(_root_.Surface.BinaryOp.and,fun (_ : Nat) => ExprKind.bool true,none),
      (.add,fun _ => .int 1,none),(.sub,fun _ => .int 1,none),
      (.union,singleton,none),(.intersect,singleton,some (Check.Ty.set .int)),
      (.concat,fun _ => .seq [],some (.seq .int))] do
    let first : SExpr := .mk (atom 1403) ⟨1402,1406⟩
    let nested : SExpr := .mk (.block (.mk [typed "inner" 1410 "Nat" localSite]
      (.mk (atom 1443) ⟨1442,1446⟩) ⟨1408,1450⟩)) ⟨1408,1450⟩
    let left : SExpr := .mk (.binary op first nested) intermediate
    let last : SExpr := .mk (atom 1481) ⟨1480,1484⟩
    let expr : SExpr := .mk (.binary op left last) chainSite
    let .ok () := sites expr | throw <| IO.userError "chain sites overlap"
    for mono in [false,true] do
      let initial := { seed with
        inMono := mono
        body := { ctx := .action, hasSelf := true, selfTy := .int } }
      let .ok (_,inside) := (Check.exprBodyAt 32 expr hint).run initial
        | throw <| IO.userError "flattened initializer failed to check"
      let cx := Cx.forCall inside 0 "test" "test"
      unless cx.wantAtRec 0 localSite == some .nat && (cx.wantAtRec 0 chainSite).isNone &&
          (cx.tyAtRec 0 intermediate).isNone && (cx.tyAtRec 0 first.sp).isSome &&
          (cx.tyAtRec 0 nested.sp).isSome && (cx.tyAtRec 0 last.sp).isSome do
        throw <| IO.userError "flattened initializer stamped the wrong operands"
  IO.println "Checked actual operand stamps inside logical, arithmetic and typed chains"
  let matchSite : Span := ⟨1500,1570⟩
  let convert : Span := ⟨1534,1538⟩
  let ref : SExpr := .mk (.path (name "inner" ⟨1542,1547⟩)) ⟨1542,1547⟩
  let body : SExpr := .mk (.block (.mk [typed "inner" 1514 "Nat" convert] ref
    ⟨1512,1550⟩)) ⟨1512,1550⟩
  let expr : SExpr := .mk (.match_ (.mk (.bool true) ⟨1502,1506⟩)
    [.mk (.mk .wild ⟨1508,1509⟩) body ⟨1508,1550⟩]) matchSite
  let .ok () := sites expr | throw <| IO.userError "match and path sites overlap"
  checkPayloadSpans sites
  for mono in [false,true] do
    let initial := { seed with
      inMono := mono
      body := { ctx := .action, hasSelf := true, selfTy := .int } }
    let .ok (_,inside) := (Check.exprBodyAt 32 expr none).run initial
      | throw <| IO.userError "match initializer failed to check"
    let cx := Cx.forCall inside 0 "test" "test"
    unless cx.wantAtRec 0 convert == some .nat && (cx.wantAtRec 0 matchSite).isNone &&
        (cx.wantAtRec 0 ref.sp).isNone && cx.tyAtRec 0 ref.sp == some .nat do
      throw <| IO.userError "match or path changed the nested destination"
  IO.println "Checked match initializer and local path conversion slots"
  checkMatchSubjects seed sites
  let flag : SExpr := .mk (.bool true) ⟨1756,1760⟩
  let yes : SExpr := .mk (.bool true) ⟨1781,1785⟩
  let wild := _root_.Surface.Pattern.mk .wild ⟨1774,1775⟩
  let alt := _root_.Surface.Pattern.mk (.or [.mk (.bool false) ⟨1765,1770⟩,wild]) ⟨1764,1776⟩
  let outer := _root_.Surface.Pattern.mk (.or [alt]) ⟨1763,1777⟩
  for (pattern,fuel) in [(wild,4),(alt,6),(outer,7)] do
    let init : SExpr := .mk (.match_ flag [.mk pattern yes ⟨1763,1785⟩]) ⟨1750,1787⟩
    let .ok () := sites init | throw <| IO.userError "alternative sites overlap"
    checkTyped init none (.bool true) fuel
  IO.println "Checked ordered initializer fuel for wildcards and nested alternatives"
  let late : SExpr := .mk (.unary .not (.mk (.bool true) ⟨1800,1804⟩)) ⟨1799,1804⟩
  let stop : SExpr := .mk (.match_ flag [.mk wild yes ⟨1774,1785⟩,
    .mk (.mk (.bool true) ⟨1790,1794⟩) late ⟨1790,1804⟩]) ⟨1750,1806⟩
  let .ok () := sites stop | throw <| IO.userError "wildcard prefix sites overlap"
  checkTyped stop none (.bool true) 4
  let continueMatch : SExpr := .mk (.match_ flag [
    .mk (.mk (.bool false) ⟨1770,1775⟩) yes ⟨1770,1785⟩,
    .mk (.mk (.bool true) ⟨1790,1794⟩) late ⟨1790,1804⟩]) ⟨1750,1806⟩
  let .ok () := sites continueMatch | throw <| IO.userError "conditional prefix sites overlap"
  checkTyped continueMatch none (.bool false) 7
  IO.println "Checked that an ordered wildcard skips an unaffordable suffix"
  let slot : Span := ⟨1790,1794⟩
  let rows := [_root_.Surface.Arm.mk wild yes ⟨1774,1785⟩,
    .mk (pat "late" slot) late ⟨1790,1804⟩]
  let expr : SExpr := .mk (.match_ flag rows) ⟨1750,1806⟩
  for mono in [false,true] do
    let initial : Check.St :=
      { units := #[default], model := default, record := true, within := some "test", inMono := mono }
    let .ok (_,st) := (Check.exprAt 32 expr none).run initial
      | throw <| IO.userError "late pattern did not check after wildcard"
    let scan := fun (post : Check.St) =>
      let c := Cx.forCall post 0 "test" "test"
      BodyLimits.Failure.visit 1000 ⟨BodyStmt.scanCx c,Thunk.mk fun _ => some initial⟩ 4 (.value expr)
    let .ok () := scan st | throw <| IO.userError "unchanged late pattern failed replay"
    let owner := if mono then some "test" else none
    let key := (owner,0,slot.lo,slot.hi)
    let changed := { st with patternRoles := st.patternRoles.insert key (.bool,.ctor .bool 0) }
    let .error ⟨.limit .patternReplay,_,_,pos,_⟩ := scan changed
      | throw <| IO.userError "wildcard hid a later pattern role mismatch"
    unless pos == slot do throw <| IO.userError "pattern replay reported the wrong site"
    let .ok (n,advanced) := (Check.exprAt 10 (.mk (.int 7) ⟨1810,1811⟩) (some .nat)).run st
      | throw <| IO.userError "intervening literal failed"
    unless n.ty == .nat do throw <| IO.userError "intervening literal did not narrow"
    let .ok (_,stamped) := (Check.exprAt 10 (.mk (.bool true) ⟨1820,1824⟩) (some .bool)).run advanced
      | throw <| IO.userError "intervening Boolean did not check"
    let .ok (.bind,after) := (Check.patternAt 9 (pat "next" ⟨1812,1816⟩) .int none).run stamped
      | throw <| IO.userError "disjoint pattern did not bind"
    let .ok () := scan after
      | throw <| IO.userError "intervening writes changed the earlier role"
    let .error ⟨.limit .patternReplay,_,_,missing,_⟩ := scan { after with patternRoles := {} }
      | throw <| IO.userError "clearing only the role table escaped replay"
    unless missing == slot do throw <| IO.userError "missing role reported at the wrong site"
  IO.println "Checked pattern roles through a narrowed value and a disjoint pattern in both recording modes"
  IO.println "Checked pattern replay before ordered wildcard selection in both recording modes"
  let either := Pattern.mk (.or [
    .mk (.tuple [.mk (.bool true) ⟨2031,2035⟩,pat "ms" ⟨2037,2039⟩]) ⟨2030,2040⟩,
    .mk (.tuple [pat "ms" ⟨2044,2046⟩,.mk (.bool true) ⟨2048,2052⟩]) ⟨2043,2053⟩]) ⟨2030,2053⟩
  let nestedEither := Pattern.mk (.or [either]) ⟨2029,2054⟩
  for pattern in [either,nestedEither] do
    for (l,r,result) in [(true,true,true),(true,false,false),(false,true,false),(false,false,true)] do
      let pair : SExpr := .mk (.tuple [.mk (.bool l) ⟨2010,2015⟩,
        .mk (.bool r) ⟨2017,2022⟩]) ⟨2009,2023⟩
      let expr : SExpr := .mk (.match_ pair [
        .mk pattern (read "ms" ⟨2057,2059⟩) ⟨2029,2059⟩,
        .mk (.mk .wild ⟨2062,2063⟩) (.mk (.bool true) ⟨2067,2071⟩) ⟨2062,2071⟩]) ⟨2000,2073⟩
      let .ok () := sites expr | throw <| IO.userError "tuple alternative sites overlap"
      checkTyped expr none (.bool result)
  IO.println "Checked ordered alternatives binding ms from different tuple positions"
  let left := Pattern.mk (.tuple [.mk (.bool true) ⟨2111,2115⟩,
    pat "a" ⟨2117,2118⟩,pat "b" ⟨2120,2121⟩]) ⟨2110,2122⟩
  let right := fun last => Pattern.mk (.tuple [.mk (.bool false) ⟨2126,2131⟩,
    pat "b" ⟨2133,2134⟩,last]) ⟨2125,2138⟩
  let choices := fun last => Pattern.mk (.or [left,right last]) ⟨2110,2138⟩
  let last := pat "a" ⟨2136,2137⟩
  for bit in [true,false] do
    let arg : SExpr := .mk (.tuple [.mk (.bool bit) ⟨2081,2086⟩,
      .mk (.bool false) ⟨2088,2093⟩,.mk (.bool true) ⟨2095,2099⟩]) ⟨2080,2100⟩
    let expr : SExpr := .mk (.match_ arg [
      .mk (choices last) (read "a" ⟨2142,2143⟩) ⟨2110,2143⟩]) ⟨2074,2145⟩
    let .ok () := sites expr | throw <| IO.userError "sibling export sites overlap"
    checkTyped expr none (.bool (!bit))
  let .error missing := (Check.patternAt 32 (choices (.mk .wild ⟨2136,2137⟩))
      (.tuple [.bool,.bool,.bool]) none).run seed
    | throw <| IO.userError "later sibling omitted a and inherited the first binding"
  let .error changed := (Check.patternAt 32 (choices last) (.tuple [.bool,.bool,.int]) none).run seed
    | throw <| IO.userError "later sibling changed an exported type"
  unless missing.msg == "every alternative must bind a, with one type" &&
      changed.msg == "every alternative must bind b, with one type" do
    throw <| IO.userError s!"unexpected sibling rejection {missing.msg}, {changed.msg}"
  IO.println "Checked reordered sibling bindings and rejected missing or mistyped exports"
  let deep := Pattern.mk (.or [
    .mk (.tuple [.mk (.bool true) ⟨2171,2175⟩,pat "ms" ⟨2177,2179⟩]) ⟨2170,2180⟩,
    .mk (.or [
      .mk (.tuple [pat "ms" ⟨2185,2187⟩,.mk (.bool true) ⟨2189,2193⟩]) ⟨2184,2194⟩,
      .mk (.tuple [.mk (.bool false) ⟨2198,2203⟩,pat "ms" ⟨2205,2207⟩]) ⟨2197,2208⟩
    ]) ⟨2183,2209⟩]) ⟨2170,2209⟩
  for (l,r) in [(true,true),(true,false),(false,true),(false,false)] do
    let pair : SExpr := .mk (.tuple [.mk (.bool l) ⟨2154,2159⟩,
      .mk (.bool r) ⟨2161,2166⟩]) ⟨2153,2167⟩
    let expr : SExpr := .mk (.match_ pair [
      .mk deep (read "ms" ⟨2213,2215⟩) ⟨2170,2215⟩]) ⟨2146,2217⟩
    let .ok () := sites expr | throw <| IO.userError "nested sibling sites overlap"
    checkTyped expr none (.bool (l && r))
  IO.println "Checked a nested later sibling with both outer alternatives shadowing ms"
  let q : BodyLimits.ScanCx := ⟨BodyStmt.scanCx (Cx.forCall seed 0 "test" "test"),
    Thunk.mk fun _ => some seed⟩
  let ctor : Check.Ctor := ⟨"C",[⟨"x",.bool⟩,⟨"x",.option .bool⟩,⟨"None",.option .bool⟩]⟩
  let ctorPath := name "C" ⟨1800,1801⟩
  let skip := _root_.Surface.Pattern.mk (.path (name "D" ⟨1792,1793⟩)) ⟨1792,1793⟩
  let named := fun key => _root_.Surface.Pattern.mk
    (.named ctorPath [(⟨key,1803,1807⟩,none)] true) ⟨1800,1809⟩
  let args := fun ps => _root_.Surface.Pattern.mk (.positional ctorPath ps) ⟨1800,1820⟩
  let choose := fun (p : _root_.Surface.Pattern) fuel =>
    let rows := [_root_.Surface.Arm.mk skip flag ⟨1792,1799⟩,.mk p yes ⟨1800,1826⟩]
    (BodyLayout.ArmPlan.probe q fuel rows ctor,
      ctorArm ctor.name (ctor.fields.map q.toCx.patternField) fuel rows)
  let .some (.selected,found) := (choose (named "x") 1).1
    | throw <| IO.userError "named shorthand failed to select its arm"
  let .ok ([(0,"x")],bound) := (choose (named "x") 1).2
    | throw <| IO.userError "named shorthand missed the first duplicate field"
  unless found.sp == yes.sp && bound.sp == yes.sp do
    throw <| IO.userError "a skipped constructor supplied the match body"
  let localPat := _root_.Surface.Pattern.mk (.path (name "v" ⟨1810,1811⟩)) ⟨1810,1811⟩
  let (.some (.selected,_),.ok ([(1,"v")],_)) := choose (args [wild,localPat,wild]) 1
    | throw <| IO.userError "positional binding changed its field index"
  for refused in [named "None",named "missing",args [wild]] do
    let (.some (.retry,_),.error msg) := choose refused 1
      | throw <| IO.userError "a nested constructor or malformed payload skipped the retry"
    if msg == exhausted then throw <| IO.userError "a retry exhausted the flat matcher"
  let nested := _root_.Surface.Pattern.mk (.or [skip,named "x"]) ⟨1791,1810⟩
  let (.some (.exhausted pos,_),.error msg) := choose nested 1
    | throw <| IO.userError "an exhausted alternative retried or selected a later arm"
  unless msg == exhausted && pos == skip.sp do
    throw <| IO.userError "nested alternative lost the exhaustion site"
  let (.some (.selected,_),.ok ([(0,"x")],_)) := choose nested 2
    | throw <| IO.userError "a paid alternative did not reach the named pattern"
  IO.println "Checked flat match field order, skipped constructors, retries and exhaustion"
  let emptyCase := _root_.Surface.Arm.mk (pat "None" ⟨1850,1854⟩)
    (.mk (.bool false) ⟨1858,1863⟩) ⟨1850,1863⟩
  let somePath := name "Some" ⟨1866,1870⟩
  let bindCase := _root_.Surface.Arm.mk
    (.mk (.positional somePath [pat "v" ⟨1871,1872⟩]) ⟨1866,1873⟩)
    (read "v" ⟨1877,1878⟩) ⟨1866,1878⟩
  let testCase := _root_.Surface.Arm.mk
    (.mk (.positional somePath [.mk (.bool true) ⟨1871,1875⟩]) ⟨1866,1876⟩)
    (.mk (.bool true) ⟨1880,1884⟩) ⟨1866,1884⟩
  let otherwise := _root_.Surface.Arm.mk (.mk .wild ⟨1886,1887⟩)
    (.mk (.bool false) ⟨1891,1896⟩) ⟨1886,1896⟩
  for retry in [false,true] do
    let rows := if retry then [emptyCase,testCase,otherwise] else [emptyCase,bindCase]
    unless flatNames q.toCx (.option .bool) rows do
      throw <| IO.userError "option initializer skipped the flat strategy"
    let some (.selected,_) := BodyLayout.ArmPlan.probe q 14 rows ⟨"None",[]⟩
      | throw <| IO.userError "first constructor failed before reaching the payload"
    match retry, BodyLayout.ArmPlan.probe q 14 rows ⟨"Some",[⟨"0",.bool⟩]⟩ with
    | false, some (.selected,_) | true, some (.retry,_) => pure ()
    | _,_ => throw <| IO.userError "unexpected second constructor strategy"
    for value in [false,true] do
      let arg : SExpr := .mk (.bool value) ⟨1841,1846⟩
      let opt : SExpr := .mk (.call (read "Some" ⟨1836,1840⟩) [.mk none arg]) ⟨1836,1847⟩
      let expr : SExpr := .mk (.match_ opt rows) ⟨1830,1898⟩
      let .ok () := sites expr | throw <| IO.userError "option match sites overlap"
      checkTyped expr none (.bool value)
      checkMatchRow expr value opt.sp
  IO.println "Checked flat payload binding and ordered retry after a successful constructor"
  IO.println "Checked flat and retried matches over a computed match base in both recording modes"
  let alternatives := _root_.Surface.Pattern.mk
    (.or [pat "None" ⟨1850,1854⟩,.mk .wild ⟨1857,1858⟩]) ⟨1850,1858⟩
  let zeroRows := [_root_.Surface.Arm.mk alternatives
    (.mk (.bool true) ⟨1862,1866⟩) ⟨1850,1866⟩]
  unless flatNames q.toCx (.option .bool) zeroRows do
    throw <| IO.userError "zero-write alternatives skipped the flat strategy"
  for ctor in ([⟨"None",[]⟩,⟨"Some",[⟨"0",.bool⟩]⟩] : List Check.Ctor) do
    let some (.selected,_) := BodyLayout.ArmPlan.probe q 14 zeroRows ctor
      | throw <| IO.userError "zero-write alternatives retried"
    let .ok ([],_) := ctorArm ctor.name (ctor.fields.map q.toCx.patternField) 2 zeroRows
      | throw <| IO.userError "a nullary constructor or wildcard wrote a payload"
  let present : SExpr := .mk (.call (read "Some" ⟨1836,1840⟩)
    [.mk none (.mk (.bool false) ⟨1841,1846⟩)]) ⟨1836,1847⟩
  let zeroExpr : SExpr := .mk (.match_ present zeroRows) ⟨1830,1868⟩
  let .ok () := sites zeroExpr | throw <| IO.userError "zero-write match sites overlap"
  checkTyped zeroExpr none (.bool true)
  IO.println "Checked zero writes for a flat None head and its later wildcard"
  let shifted := _root_.Surface.Pattern.mk
    (.path ⟨[⟨"v",1872,1873⟩],⟨1871,1874⟩⟩) ⟨1871,1874⟩
  let shiftedRow := _root_.Surface.Arm.mk
    (.mk (.positional somePath [shifted]) ⟨1866,1875⟩)
    (read "v" ⟨1879,1880⟩) ⟨1866,1880⟩
  let shiftedRows := [emptyCase,shiftedRow]
  let some (.selected,_) := BodyLayout.ArmPlan.probe q 14 shiftedRows ⟨"Some",[⟨"0",.bool⟩]⟩
    | throw <| IO.userError "field with distinct identifier span retried"
  for flag in [false,true] do
    let option : SExpr := .mk (.call (read "Some" ⟨1836,1840⟩)
      [.mk none (.mk (.bool flag) ⟨1841,1846⟩)]) ⟨1836,1847⟩
    let shiftedExpr : SExpr := .mk (.match_ option shiftedRows) ⟨1830,1882⟩
    let .ok () := sites shiftedExpr | throw <| IO.userError "field binding sites overlap"
    checkTyped shiftedExpr none (.bool flag)
  IO.println "Checked flat field binding with distinct path and identifier spans"
  let payload : Check.Ctor := ⟨"C",[⟨"flag",.bool⟩,⟨"p",.int⟩]⟩
  let skipField := _root_.Surface.Pattern.mk (.positional ctorPath
    [.mk .wild ⟨1803,1804⟩,pat "value" ⟨1806,1811⟩]) ⟨1800,1812⟩
  let skipRows := [_root_.Surface.Arm.mk skipField (read "value" ⟨1816,1821⟩) ⟨1800,1821⟩]
  let .ok ([(1,"value")],_) := ctorArm payload.name (payload.fields.map q.toCx.patternField) 1 skipRows
    | throw <| IO.userError "wildcard shifted the following positional binding"
  IO.println "Checked positional payload index after a skipped wildcard"
  let bits : List Check.Field := [⟨"0",.bool⟩,⟨"1",.bool⟩]
  let tags : List Check.Ctor := [⟨"A",bits⟩,⟨"B",bits⟩]
  let pairSeed := { seed with
    types := #[⟨"Pair",.variant tags⟩], typeUnits := #[0]
    names := seed.names.insert "Pair" (.def_ 0)
    ctors := (seed.ctors.insert "A" [(0,0)]).insert "B" [(0,1)] }
  let aPat := _root_.Surface.Pattern.mk (.positional (name "A" ⟨2010,2011⟩)
    [pat "x" ⟨2012,2013⟩,.mk .wild ⟨2015,2016⟩]) ⟨2010,2017⟩
  let bPat := _root_.Surface.Pattern.mk (.positional (name "B" ⟨2020,2021⟩)
    [.mk .wild ⟨2022,2023⟩,pat "x" ⟨2025,2026⟩]) ⟨2020,2027⟩
  let shared := [_root_.Surface.Arm.mk (.mk (.or [aPat,bPat]) ⟨2010,2027⟩)
    (read "x" ⟨2031,2032⟩) ⟨2010,2032⟩]
  let pairCx := Cx.forCall pairSeed 0 "test" "test"
  unless flatNames pairCx (.def_ 0) shared do
    throw <| IO.userError "constructor siblings missed flat dispatch"
  for (tag,index) in [("A",0),("B",1)] do
    let .ok ([(i,"x")],_) := ctorArm tag (bits.map pairCx.patternField) 2 shared
      | throw <| IO.userError "flat sibling did not export x"
    unless i == index do throw <| IO.userError "flat sibling reused the other field index"
    let pair : SExpr := .mk (.call (read tag ⟨1986,1987⟩)
      [.mk none (.mk (.bool false) ⟨1988,1993⟩),.mk none (.mk (.bool true) ⟨1995,1999⟩)]) ⟨1986,2000⟩
    let matched : SExpr := .mk (.match_ pair shared) ⟨1980,2034⟩
    let .ok () := sites matched | throw <| IO.userError "flat sibling sites overlap"
    checkTyped matched none (.bool (index == 1)) (start := pairSeed)
  IO.println "Checked flat sibling exports at different constructor field indices"
  let labels : List Check.Field := [⟨"x",.bool⟩,⟨"y",.bool⟩]
  let labelled := { pairSeed with
    types := #[⟨"Pair",.variant [⟨"A",labels⟩,⟨"B",labels⟩]⟩] }
  let shorthand := _root_.Surface.Pattern.mk (.named (name "A" ⟨2080,2081⟩)
    [(⟨"y",2082,2083⟩,some (.mk .wild ⟨2085,2086⟩)),(⟨"x",2088,2089⟩,none)] false) ⟨2080,2090⟩
  let renamed := _root_.Surface.Pattern.mk (.named (name "B" ⟨2093,2094⟩)
    [(⟨"y",2095,2096⟩,some (pat "x" ⟨2098,2099⟩)),(⟨"x",2101,2102⟩,some (.mk .wild ⟨2104,2105⟩))]
    false) ⟨2093,2106⟩
  let namedRows := [_root_.Surface.Arm.mk (.mk (.or [shorthand,renamed]) ⟨2080,2106⟩)
    (read "x" ⟨2110,2111⟩) ⟨2080,2111⟩]
  let namedCx := Cx.forCall labelled 0 "test" "test"
  unless flatNames namedCx (.def_ 0) namedRows do
    throw <| IO.userError "named siblings missed flat dispatch"
  for (tag,index) in [("A",0),("B",1)] do
    let .ok ([(i,"x")],_) := ctorArm tag (labels.map namedCx.patternField) 2 namedRows
      | throw <| IO.userError "named sibling did not export x"
    unless i == index do throw <| IO.userError "named sibling lost the declaration index"
    let pair : SExpr := .mk (.struct (name tag ⟨2046,2047⟩) []
      [(⟨"x",2048,2049⟩,some (.mk (.bool false) ⟨2051,2056⟩)),
       (⟨"y",2058,2059⟩,some (.mk (.bool true) ⟨2061,2065⟩))] none) ⟨2046,2066⟩
    let matched : SExpr := .mk (.match_ pair namedRows) ⟨2040,2113⟩
    let .ok () := sites matched | throw <| IO.userError "named sibling sites overlap"
    checkTyped matched none (.bool (index == 1)) (start := labelled)
  IO.println "Checked named sibling exports with shorthand, renaming and reordered wildcards"
  for duplicate in [false,true] do
    let second := if duplicate then "A" else "B"
    let decls : List _root_.Surface.CtorDecl :=
      [⟨⟨"A",2130,2131⟩,.none,⟨2130,2131⟩⟩,⟨⟨second,2134,2135⟩,.none,⟨2134,2135⟩⟩]
    let item : _root_.Surface.TypeItem := ⟨⟨"Tags",2123,2127⟩,[],.variant decls,⟨2118,2136⟩⟩
    let source := { seed with
      units := #[{ (default : Check.SrcUnit) with file := ⟨[.type item]⟩ }] }
    let .ok (_,declared) := Check.declareTypes.run source
      | throw <| IO.userError "failed to reserve the direct tag row"
    let genericItem := { item with typeParams := [⟨"T",2128,2129⟩] }
    let generic := { seed with genericTypes := seed.genericTypes.insert "Tags" (genericItem,0) }
    let direct := (Check.defineTypes.run declared).map Prod.snd
    let instanceRow := ((Check.instTysAt 32 "Tags" [.int] ⟨2140,2149⟩).run generic).map Prod.snd
    for result in [direct,instanceRow] do
      match duplicate,result with
      | false,.ok post =>
        let some (Check.TypeDef.mk _ (.variant cs)) := (post : Check.St).types[0]?
          | throw <| IO.userError "missing tag row"
        unless cs.map Check.Ctor.name == ["A","B"] do
          throw <| IO.userError "distinct constructor names changed order"
      | true,.error diag =>
        unless diag.msg == "Tags has two constructors A" do
          throw <| IO.userError s!"unexpected duplicate diagnostic {diag.msg}"
      | _,_ => throw <| IO.userError "constructor check disagreed with declaration names"
  IO.println "Checked distinct and duplicate tags in direct and instantiated variants"
  let param : _root_.Surface.TypeExpr := .mk (.path (name "T" ⟨2170,2171⟩) []) ⟨2170,2171⟩
  let errTy : _root_.Surface.TypeExpr := .mk (.path (name "Bool" ⟨2172,2176⟩) []) ⟨2172,2176⟩
  let nested : _root_.Surface.TypeExpr :=
    .mk (.path (name "Result" ⟨2163,2169⟩) [param,errTy]) ⟨2163,2177⟩
  let wrapped : _root_.Surface.TypeItem := ⟨⟨"Outer",2150,2155⟩,[⟨"T",2156,2157⟩],
    .variant [⟨⟨"Wrap",2158,2162⟩,.positional [nested],⟨2158,2178⟩⟩],⟨2145,2179⟩⟩
  let genericSeed := { seed with genericTypes := seed.genericTypes.insert "Outer" (wrapped,0) }
  let .ok (.def_ 0,post) := (Check.instTysAt 32 "Outer" [.int] ⟨2180,2190⟩).run genericSeed
    | throw <| IO.userError "outer specialization lost its reserved row"
  let #[⟨_,.variant [⟨"Wrap",[⟨"0",.def_ 1⟩]⟩]⟩,
        ⟨_,.variant [⟨"Ok",[⟨"0",.int⟩]⟩,⟨"Err",[⟨"0",.bool⟩]⟩]⟩] := post.types
    | throw <| IO.userError "outer type overwrote the nested result or lost its substitution"
  let .ok (.def_ 1,again) := (Check.resultTy .int .bool).run post
    | throw <| IO.userError "cached result lookup returned a different row"
  unless again.types.size == 2 do throw <| IO.userError "cached result allocated another row"
  IO.println "Checked nested Result allocation, payload substitution and cached reuse"
  let emptySeed := { seed with
    types := #[⟨"Empty",.struct []⟩], typeUnits := #[0]
    names := seed.names.insert "Empty" (.def_ 0) }
  let empty : SExpr := .mk (.struct (name "Empty" ⟨2200,2205⟩) [] [] none) ⟨2200,2208⟩
  let .ok (_,recorded) := (Check.exprAt 32 empty none).run emptySeed
    | throw <| IO.userError "empty struct literal did not check"
  let emptyCx := Cx.forCall recorded 0 "test" "test"
  let scanEmpty := fun fuel => BodyLimits.Failure.visit 1000
    ⟨BodyStmt.scanCx emptyCx,Thunk.mk fun _ => some emptySeed⟩ fuel (.value empty)
  let .error ⟨.limit .bodyFuel,_,_,_,_⟩ := scanEmpty 1
    | throw <| IO.userError "scanner skipped the empty field list"
  let .error msg := tr 1 .empty (fun _ => none) emptyCx empty
    | throw <| IO.userError "empty field translation cost no fuel"
  unless msg == exhausted do throw <| IO.userError s!"unexpected empty struct error {msg}"
  let .ok () := scanEmpty 2 | throw <| IO.userError "empty field scan exceeded two steps"
  let .ok term := tr 2 .empty (fun _ => none) emptyCx empty
    | throw <| IO.userError "empty field translation exceeded two steps"
  unless term.ty == Front.tupTy [] do throw <| IO.userError "empty struct lost its tuple layout"
  IO.println "Checked empty struct field-list fuel at one and two steps"
  let .ok (_,localBox) := (Check.bind "b" (.def_ 0)).run start
    | throw <| IO.userError "could not bind the spread source"
  for (x,computed) in [(read "b" ⟨2220,2221⟩,false),(box,true)] do
    let e : SExpr := .mk (.struct (name "Box" ⟨2210,2213⟩) []
      [(⟨"n",2215,2216⟩,some (.mk (.int 42) ⟨2217,2219⟩))] (some x)) ⟨2210,2223⟩
    let .ok (_,post) := (Check.exprAt 32 e none).run localBox
      | throw <| IO.userError "struct spread did not check"
    let cx := (Cx.forCall post 0 "test" "test").bind "b"
    let .ok (.def_ 0) := cx.checkTy x.sp
      | throw <| IO.userError "struct spread lost its recorded owner"
    let .ok () := BodyLimits.Failure.visit 1000
        ⟨BodyStmt.scanCx cx,Thunk.mk fun _ => some localBox⟩ 16 (.value e)
      | throw <| IO.userError "struct spread did not scan"
    let env : TypedTLA.TyEnv := fun _ => none
    let .ok t := tr 16 .empty (env.extend (cx.name "b") (Front.tupTy [.int,.bool])) cx e
      | throw <| IO.userError "struct spread failed to translate"
    let bound := match t.tm.e with
      | .letIn tmp .. => tmp == cx.temp "base"
      | _ => false
    unless bound == computed do throw <| IO.userError "spread used the wrong binding strategy"
    let val := fun y => if y == cx.name "b" then some (TypedTLA.Val.pair (.int 0) (.bool false)) else none
    let .ok (.pair (.int 42) (.bool flag)) := TypedTLA.evalM elabCfg .empty val t.tm.e
      | throw <| IO.userError "spread lost the override"
    unless flag == computed do throw <| IO.userError "spread inherited from the wrong base"
  IO.println "Checked variable and computed struct spreads with inherited and overridden fields"
  let inheritBox := fun fields => _root_.Surface.Expr.mk
    (.struct (name "Box" ⟨2230,2233⟩) [] fields (some box)) ⟨2230,2250⟩
  let inherited := inheritBox []
  let .ok (_,copied) := (Check.exprAt 32 inherited (some (.def_ 0))).run start
    | throw <| IO.userError "fully inherited row failed its declared expectation"
  let copiedCx := Cx.forCall copied 0 "test" "test"
  unless (copiedCx.wantAtRec 0 inherited.sp).isNone && (copiedCx.wantAtRec 0 box.sp).isNone do
    throw <| IO.userError "nominal update introduced a conversion"
  checkTyped inherited (some (.def_ 0)) (.pair (.int 7) (.bool true)) (start := start)
  let overrideFlag := inheritBox [(⟨"flag",2235,2239⟩,some (.mk (.bool false) ⟨2240,2245⟩))]
  checkTyped overrideFlag none (.pair (.int 7) (.bool false)) (start := start)
  IO.println "Checked fully inherited and Boolean override rows at nominal type"
  let .ok (_,shortBox) := (Check.bind "n" .int).run localBox
    | throw <| IO.userError "could not bind shorthand n"
  for (x,flag) in [(read "b" ⟨2270,2271⟩,false),(box,true)] do
    let e : SExpr := .mk (.struct (name "Box" ⟨2260,2263⟩) []
      [(⟨"n",2265,2266⟩,none)] (some x)) ⟨2260,2272⟩
    let .ok (_,post) := (Check.exprAt 32 e none).run shortBox
      | throw <| IO.userError "spread with shorthand did not check"
    let cx := ((Cx.forCall post 0 "test" "test").bind "b").bind "n"
    let some (.local_ "n") := cx.resAtRec 0 ⟨2265,2266⟩
      | throw <| IO.userError "shorthand lost its resolution"
    let .ok () := BodyLimits.Failure.visit 1000
        ⟨BodyStmt.scanCx cx,Thunk.mk fun _ => some shortBox⟩ 16 (.value e)
      | throw <| IO.userError "spread with shorthand did not scan"
    let env : TypedTLA.TyEnv := fun _ => none
    let types := (env.extend (cx.name "b") (Front.tupTy [.int,.bool])).extend (cx.name "n") .int
    let .ok t := tr 16 .empty types cx e
      | throw <| IO.userError "spread with shorthand failed to translate"
    let val := fun y => if y == cx.name "b" then some (TypedTLA.Val.pair (.int 0) (.bool false))
      else if y == cx.name "n" then some (.int 53) else none
    let .ok (.pair (.int 53) (.bool got)) := TypedTLA.evalM elabCfg .empty val t.tm.e
      | throw <| IO.userError "spread shadowed a local shorthand"
    unless got == flag do throw <| IO.userError "shorthand changed the inherited field"
  IO.println "Checked local shorthand under direct and computed struct spreads"
  let bits := { seed with
    types := #[⟨"Flags",.struct [⟨"a",.bool⟩,⟨"b",.bool⟩]⟩]
    typeUnits := #[0]
    names := seed.names.insert "Flags" (.def_ 0) }
  let flags := fun entries => _root_.Surface.Expr.mk
    (.struct (name "Flags" ⟨2280,2285⟩) [] entries none) ⟨2280,2306⟩
  let second := (Ident.mk "b" ⟨2287,2288⟩,some (_root_.Surface.Expr.mk (.bool true) ⟨2289,2293⟩))
  let first := (Ident.mk "a" ⟨2295,2296⟩,some (_root_.Surface.Expr.mk (.bool false) ⟨2297,2302⟩))
  checkTyped (flags [second,first]) (some (.def_ 0)) (.pair (.bool false) (.bool true)) (start := bits)
  let .error _ := (Check.exprAt 32 (flags [second]) (some (.def_ 0))).run bits
    | throw <| IO.userError "direct row inherited a missing field without a spread"
  IO.println "Checked reordered Boolean fields and a missing field without a spread"
  let choices := { pairSeed with
    types := #[⟨"Pair",.variant [⟨"A",[]⟩,⟨"B",[⟨"a",.bool⟩,⟨"b",.bool⟩]⟩]⟩] }
  let choice := fun tag entries => _root_.Surface.Expr.mk
    (.struct (name tag ⟨2280,2281⟩) [] entries none) ⟨2280,2306⟩
  checkTyped (choice "A" []) none (.inl (.bool false)) (start := choices)
  checkTyped (choice "B" [second,first]) none (.inr (.pair (.bool false) (.bool true)))
    (start := choices)
  let .error _ := (Check.exprAt 32 (choice "B" []) none).run choices
    | throw <| IO.userError "the second tag accepted the first tag's empty payload"
  IO.println "Checked nullary and reordered named payloads at distinct constructor indices"
  let shortChoice := { pairSeed with
    types := #[⟨"Pair",.variant [⟨"A",[]⟩,⟨"B",[⟨"D",.def_ 1⟩,⟨"a",.bool⟩]⟩]⟩,
      ⟨"Tag",.variant [⟨"C",[]⟩,⟨"D",[]⟩]⟩]
    typeUnits := #[0,0]
    names := pairSeed.names.insert "Tag" (.def_ 1)
    ctors := (pairSeed.ctors.insert "C" [(1,0)]).insert "D" [(1,1)] }
  checkTyped (choice "B" [(⟨"D",2287,2288⟩,none),first]) none
    (.inr (.pair (.inr (.bool false)) (.bool false))) (start := shortChoice)
  IO.println "Checked a nullary constructor shorthand inside a named payload"
  let rhs := choice "B" [(⟨"D",2287,2288⟩,none),first]
  let .ok (_,shadow) := (Check.bind "D" (.def_ 1)).run shortChoice
    | throw <| IO.userError "could not shadow the nullary tag"
  for (input,localD) in [(shortChoice,false),(shadow,true)] do
    let .ok (none,_) := (Check.actionCallAt 32 rhs).run input
      | throw <| IO.userError "named payload took the action dispatch branch"
    let .ok ((),post) := (Check.stepStmtAt 33 (.let_ (pat "result" ⟨2272,2278⟩) none rhs
        ⟨2268,2307⟩)).run input
      | throw <| IO.userError "action let with a shorthand failed to check"
    let root := Cx.forCall post 0 "test" "test"
    let cx := if localD then root.bind "D" else root
    let env : TypedTLA.TyEnv := fun _ => none
    let env := if localD then env.extend (cx.name "D") (Front.sumTy [.bool,.bool]) else env
    let .ok () := BodyLimits.Failure.visit 1000
        ⟨BodyStmt.scanCx cx,Thunk.mk fun _ => some input⟩ 16 (.value rhs)
      | throw <| IO.userError "action shorthand failed to scan"
    let .ok t := tr 16 .empty env cx rhs
      | throw <| IO.userError "action shorthand failed to translate"
    let val := fun y => if localD && y == cx.name "D" then some (TypedTLA.Val.inl (.bool false)) else none
    let .ok (.inr (.pair tag (.bool false))) := TypedTLA.evalM elabCfg .empty val t.tm.e
      | throw <| IO.userError "action shorthand lost its named payload"
    unless tag == (if localD then .inl (.bool false) else .inr (.bool false)) do
      throw <| IO.userError "action shorthand selected the wrong source"
  IO.println "Checked an action let with a free tag and a shadowing shorthand local"
  let computedFlag : SExpr := .mk (.unary .not (.mk (.bool false) ⟨2298,2303⟩)) ⟨2297,2303⟩
  let mixed := choice "B" [(⟨"D",2287,2288⟩,none),(⟨"a",2295,2296⟩,some computedFlag)]
  checkTyped mixed none (.inr (.pair (.inr (.bool false)) (.bool true))) (start := shortChoice)
  let wrong := choice "B" [(⟨"D",2287,2288⟩,none),(⟨"a",2295,2296⟩,some (read "D" ⟨2297,2298⟩))]
  let .error _ := (Check.exprAt 32 wrong none).run shortChoice
    | throw <| IO.userError "explicit field accepted the shorthand field's type"
  IO.println "Checked a computed explicit field after a shorthand in source order"
  let key : Span := ⟨2290,2291⟩
  for same in [false,true] do
    let flag := if same then key else (⟨2297,2302⟩ : Span)
    let e := choice "B" [(⟨"D",2287,2288⟩,some (read "D" key)),
      (⟨"a",2295,2296⟩,some (.mk (.bool false) flag))]
    let run := (Check.stepStmtAt 33 (.let_ (pat "result" ⟨2272,2278⟩) none e
      ⟨2268,2307⟩)).run shortChoice
    if same then
      let .error err := run | throw <| IO.userError "conflicting field types shared a slot"
      unless err.msg == "check: two expressions at this span have different types" do
        throw <| IO.userError s!"unexpected field collision diagnostic {err.msg}"
    else
      let .ok ((),post) := run | throw <| IO.userError "distinct field types failed to check"
      let cx := Cx.forCall post 0 "test" "test"
      unless cx.tyAtRec 0 key == some (.def_ 1) && cx.tyAtRec 0 flag == some .bool do
        throw <| IO.userError "the suffix changed a distinct field recording"
      checkTyped e none (.inr (.pair (.inr (.bool false)) (.bool false))) (start := shortChoice)
  IO.println "Checked explicit field slots across a later field and the named constructor write"
  let fixed := { pairSeed with
    types := #[⟨"Pair",.variant [⟨"A",[]⟩,⟨"B",[⟨"lo",.bv true 8⟩,⟨"hi",.bv false 16⟩]⟩]⟩] }
  let neg : SExpr := .mk (.unary .neg (.mk (.int 128) ⟨2298,2301⟩)) ⟨2297,2301⟩
  let fixedRow := choice "B" [(⟨"hi",2283,2285⟩,some (.mk (.int 65535) ⟨2286,2291⟩)),
    (⟨"lo",2293,2295⟩,some neg)]
  let .ok (_,post) := (Check.exprAt 32 fixedRow none).run fixed
    | throw <| IO.userError "fixed-width named fields did not check"
  let cx := Cx.forCall post 0 "test" "test"
  let sc : BodyLimits.ScanCx := ⟨BodyStmt.scanCx cx,Thunk.mk fun _ => some fixed⟩
  let .error { kind := .limit .bodyFuel, .. } := BodyLimits.Failure.visit 1000 sc 3 (.value fixedRow)
    | throw <| IO.userError "immediate fields did not spend the destination budget"
  let .error msg := tr 3 .empty (fun _ => none) cx fixedRow
    | throw <| IO.userError "immediate fields translated at three fuel"
  unless msg == exhausted do throw <| IO.userError s!"unexpected field refusal {msg}"
  let .ok () := BodyLimits.Failure.visit 1000 sc 4 (.value fixedRow)
    | throw <| IO.userError "immediate fields needed a recursive value scan"
  let .ok t := tr 4 .empty (fun _ => none) cx fixedRow
    | throw <| IO.userError "immediate fields needed recursive value translation"
  let .ok value := TypedTLA.evalM elabCfg .empty (fun _ => none) t.tm.e
    | throw <| IO.userError "could not evaluate the fixed-width pair"
  unless value == .inr (.pair (.bv .signed .w8 (BitVec.ofNat 8 128))
      (.bv .unsigned .w16 (BitVec.ofNat 16 65535))) do
    throw <| IO.userError s!"immediate field sign, width or value changed {repr value}"
  IO.println "Checked signed and unsigned immediate fields at four fuel and rejected three"
  let dest := Check.Ty.tuple [.nat,.int]
  let natural := { pairSeed with
    types := #[⟨"Pair",.variant [⟨"A",[]⟩,⟨"B",[⟨"ns",dest⟩,⟨"a",.bool⟩]⟩]⟩] }
  let ns := read "ns" ⟨2290,2292⟩
  let row := choice "B" [(⟨"ns",2286,2288⟩,some ns),first]
  for (src,want) in [(Check.Ty.tuple [.nat,.nat],none),(.tuple [.int,.nat],some dest)] do
    let .ok (_,input) := (Check.bind "ns" src).run natural
      | throw <| IO.userError "could not bind the tuple field input"
    let .ok (_,post) := (Check.exprAt 32 row none).run input
      | throw <| IO.userError "tuple field with nested Nat failed to check"
    let cx := (Cx.forCall post 0 "test" "test").bind "ns"
    unless cx.tyAtRec 0 ns.sp == some src && cx.wantAtRec 0 ns.sp == want do
      throw <| IO.userError "tuple field lost the distinction between widening and narrowing"
    let .ok () := BodyLimits.Failure.visit 1000
        ⟨BodyStmt.scanCx cx,Thunk.mk fun _ => some input⟩ 16 (.value row)
      | throw <| IO.userError "nested Nat field failed to scan"
    let env : TypedTLA.TyEnv := fun _ => none
    let .ok term := tr 16 .empty (env.extend (cx.name "ns") (Front.tupTy [.int,.int])) cx row
      | throw <| IO.userError "nested Nat field failed to translate"
    let evaluate := fun n =>
      let val := fun y => if y == cx.name "ns" then some (TypedTLA.Val.pair (.int n) (.int 11)) else none
      TypedTLA.evalM elabCfg .empty val term.tm.e
    let .ok (.inr (.pair (.pair (.int 7) (.int 11)) (.bool false))) := evaluate 7
      | throw <| IO.userError "nested Nat field changed its tuple components"
    if want.isSome then
      let .err := evaluate (-1)
        | throw <| IO.userError "nested Int to Nat conversion accepted a negative first component"
  IO.println "Checked named tuple fields with and without a recorded Nat conversion"
  IO.println "Checked negative Int rejection at the nested Nat field conversion"
  let swap := _root_.Surface.Pattern.mk (.named ctorPath
    [(⟨"p",1803,1804⟩,none),(⟨"flag",1806,1810⟩,none)] false) ⟨1800,1811⟩
  let rows := [_root_.Surface.Arm.mk swap (read "p" ⟨1816,1817⟩) ⟨1800,1817⟩]
  let .ok (binds,_) := ctorArm payload.name (payload.fields.map q.toCx.patternField) 1 rows
    | throw <| IO.userError "reordered field shorthand failed to bind"
  unless binds == [(1,"p"),(0,"flag")] do
    throw <| IO.userError "flat bindings used pattern order as payload order"
  let pv := generated "p"
  let ts : List TypedTLA.Ty := [.bool,.int]
  let pair := fieldLets (Φ := .empty) q.toCx ts pv binds
  let env : TypedTLA.TyEnv := fun _ => none
  let .ok projected := wrapLets pair.1 (env.extend pv (Front.tupTy ts))
      (fun _ => varAt (q.toCx.name "p") .int)
    | throw <| IO.userError "source p shadowed the generated payload during projection"
  let term := Tm.letIn pv (Tm.pair (.boolLit false) (.intLit 42)) projected
  let .ok (.int 42) := TypedTLA.evalM elabCfg .empty (fun _ => none) term.e
    | throw <| IO.userError "flat binding read the wrong payload projection"
  IO.println "Checked reordered flat projections under a source binder named p"
  let genericDef : _root_.Surface.TypeItem :=
    ⟨⟨"Maybe",1580,1585⟩,[⟨"T",1586,1587⟩],.variant [
      ⟨⟨"Absent",1590,1596⟩,.none,⟨1590,1596⟩⟩,
      ⟨⟨"Present",1600,1607⟩,.positional [.mk (.path (name "T" ⟨1608,1609⟩) [])
        ⟨1608,1609⟩],⟨1600,1610⟩⟩],⟨1580,1611⟩⟩
  let family := name "Maybe" ⟨1620,1625⟩
  let argTy : _root_.Surface.TypeExpr := .mk (.path (name "Int" ⟨1628,1631⟩) []) ⟨1628,1631⟩
  let member : SExpr := .mk (.genericPath family [argTy] (some ⟨"Absent",1634,1640⟩)) ⟨1620,1640⟩
  let .ok () := sites member | throw <| IO.userError "generic member sites overlap"
  for mono in [false,true] do
    let initial := { seed with
      inMono := mono
      genericTypes := seed.genericTypes.insert "Maybe" (genericDef,0) }
    let .ok (_,warm) := (Check.exprBodyAt 32 member none).run initial
      | throw <| IO.userError "generic member failed to instantiate"
    let .ok (_,again) := (Check.exprBodyAt 32 member none).run warm
      | throw <| IO.userError "generic member failed on a cached instance"
    for inside in [warm,again] do
      let cx := Cx.forCall inside 0 "test" "test"
      unless inside.types.size == 1 && cx.resAtRec 0 family.span == some (.ctor (.def_ 0) 0) &&
          (cx.wantAtRec 0 member.sp).isNone && (cx.tyAtRec 0 member.sp).isNone do
        throw <| IO.userError "generic resolution changed an initializer slot before its stamp"
      let .error _ := tr 1 .empty (fun _ => none) cx member
        | throw <| IO.userError "generic member skipped the name step"
      let .ok _ := tr 2 .empty (fun _ => none) cx member
        | throw <| IO.userError "generic constructor failed with two fuel"
  IO.println "Checked generic member slots on initial and cached instantiation"
  let keyPos : Span := ⟨1720,1721⟩
  let keyExpr : SExpr := .mk (.path (name "K" keyPos)) ⟨1719,1722⟩
  let val : SExpr := .mk (.bool true) ⟨1740,1744⟩
  let localPos : Span := ⟨1781,1786⟩
  let rhs : SExpr := .mk (.path (name "first" localPos)) ⟨1780,1787⟩
  let nat : _root_.Surface.TypeExpr := .mk (.path (name "Nat" ⟨1773,1776⟩) []) ⟨1773,1776⟩
  let code := _root_.Surface.Block.mk
    [typed "first" 1746 "Int" ⟨1761,1765⟩,
     .let_ (pat "y" ⟨1770,1771⟩) (some nat) rhs ⟨1766,1788⟩]
    (read "y" ⟨1790,1791⟩) ⟨1745,1792⟩
  for mono in [false,true] do
    let initial := { seed with
      inMono := mono
      body := { ctx := .action, hasSelf := true, selfTy := .int }
      consts := seed.consts.insert "K" ⟨default,0,some val,0,false⟩
      constTys := seed.constTys.insert "K" .bool }
    let .ok (_,stamped) := (Check.exprAt 32 val none).run initial
      | throw <| IO.userError "constant value failed to check"
    let .ok (_,post) := (Check.exprAt 32 keyExpr none).run stamped
      | throw <| IO.userError "constant path failed to check"
    let cx := Cx.forCall post 0 "test" "test"
    unless cx.resAtRec 0 keyPos == some (.const "K") && (cx.resAtRec 0 keyExpr.sp).isNone &&
        cx.tyAtRec 0 keyExpr.sp == some .bool do
      throw <| IO.userError "constant resolution used the wrong span"
    let .ok ⟨.bool,_⟩ := tr 16 .empty (fun _ => none) cx keyExpr
      | throw <| IO.userError "constant path failed to translate"
    let .error _ := tr 16 .empty (fun _ => none) { cx with consts := ["K"] } keyExpr
      | throw <| IO.userError "recursive constant passed the stack check"
    let .ok (_,pred) := (Check.blockAt 32 code (some .nat)).run initial
      | throw <| IO.userError "converted lexical path failed in a value block"
    let .ok (_,act) := (Check.stepBlockAt 32 code .nat).run initial
      | throw <| IO.userError "converted lexical path failed in an action block"
    for post in [pred,act] do
      let cx := (Cx.forCall post 0 "test" "test").bind "first"
      let env := fun x => if x == cx.name "first" then some TypedTLA.Ty.int else none
      unless cx.resAtRec 0 localPos == some (.local_ "first") && cx.wantAtRec 0 rhs.sp == some .nat do
        throw <| IO.userError "local resolution or conversion lost in the suffix"
      let .error _ := tr 2 .empty env cx rhs
        | throw <| IO.userError "local path skipped the conversion step"
      let .ok ⟨.int,_⟩ := tr 3 .empty env cx rhs
        | throw <| IO.userError "converted local failed with three fuel"
      let .ok (_,conflict) := (Check.noteRes localPos (.local_ "other")).run post
        | throw <| IO.userError "second local write failed"
      let .error problem := BodyLimits.resolution (Cx.forCall conflict 0 "test" "test") localPos
        | throw <| IO.userError "two different local names passed the same resolution slot"
      unless problem.kind == .limit .siteConflict do
        throw <| IO.userError "wrong limit for conflicting local names"
    let tag : SExpr := .mk (.path (name "Quiet" ⟨1810,1815⟩)) ⟨1809,1816⟩
    let table := { initial with
      types := #[⟨"Mode",.variant [⟨"Loud",[⟨"0",.int⟩]⟩,⟨"Quiet",[]⟩]⟩]
      typeUnits := #[0]
      ctors := initial.ctors.insert "Quiet" [(0,1)] }
    let .ok (_,post) := (Check.exprAt 32 tag none).run table
      | throw <| IO.userError "singleton constructor table missed a nullary path"
    let cx := Cx.forCall post 0 "test" "test"
    unless cx.resAtRec 0 ⟨1810,1815⟩ == some (.ctor (.def_ 0) 1) do
      throw <| IO.userError "wrong singleton constructor index"
    let .ok _ := tr 2 .empty (fun _ => none) cx tag
      | throw <| IO.userError "singleton nullary constructor did not translate"
    checkPathFields table genericDef member val keyExpr tag
  IO.println "Checked plain and generic nullary match subjects with fresh and cached instances"
  IO.println "Checked constant, nullary and generic constructor fields in both recording modes"
  IO.println "Checked local, constant and generic initializer paths at separate name and type spans"
  let wrapSite : Span := ⟨1490,1575⟩
  let record : SExpr := .mk (.struct (name "Box" ⟨1490,1493⟩) []
    [(⟨"n",1494,1495⟩,some body),
     (⟨"flag",1552,1556⟩,some (.mk (.bool true) ⟨1558,1562⟩))] none) wrapSite
  let call : SExpr := .mk (.call (read "use" ⟨1490,1493⟩) [.mk none body]) wrapSite
  let receiver : SExpr := .mk (.seq [body]) ⟨1500,1551⟩
  let method : SExpr := .mk (.method receiver ⟨"len",1552,1555⟩ []) wrapSite
  for rhs in [record,call,method] do
    let .ok () := sites rhs | throw <| IO.userError "wrapper sites overlap"
    let .error (.alias 0 (.expression,1534,1538)) := sites (.mk rhs.k convert)
      | throw <| IO.userError "initializer shared its nested conversion span"
    for mono in [false,true] do
      let initial := { start with
        inMono := mono
        callables := start.callables.insert "use" (.fn [.int] .int)
        body := { ctx := .action, hasSelf := true, selfTy := .int } }
      let inside ← match (Check.exprBodyAt 48 rhs none).run initial with
        | .ok (_,post) => pure post
        | .error err => throw <| IO.userError s!"initializer at {err.span.lo} failed with {err.msg}"
      let cx := Cx.forCall inside 0 "test" "test"
      unless cx.wantAtRec 0 convert == some .nat && (cx.wantAtRec 0 wrapSite).isNone &&
          (cx.tyAtRec 0 wrapSite).isNone && (cx.tyAtRec 0 body.sp).isSome do
        throw <| IO.userError "field, actual or receiver changed the parent destination"
  IO.println "Checked nested conversion slots in struct fields, call arguments and method receivers"
  let pair : SExpr := .mk (.tuple [.mk (.bool true) ⟨804,808⟩,.mk (.bool false) ⟨809,814⟩]) ⟨803,815⟩
  let seq : SExpr := .mk (.seq [pair]) ⟨802,816⟩
  let idx : SExpr := .mk (.index seq (.mk (.int 0) ⟨817,818⟩)) ⟨802,819⟩
  let member : SExpr := .mk (.component idx 0 ⟨820,821⟩) ⟨802,821⟩
  let invert : SExpr := .mk (.unary .not member) ⟨801,821⟩
  let body := _root_.Surface.Block.mk
    [.let_ (pat "value" ⟨788,793⟩) none invert ⟨784,822⟩] (read "value" ⟨823,828⟩) ⟨783,829⟩
  let tupleTy := Check.Ty.tuple [.bool,.bool]
  for mono in [false,true] do
    let .ok (_,post) := (Check.blockAt 32 body (some .bool)).run { seed with inMono := mono }
      | throw <| IO.userError "nested projection initializer failed"
    let cx := Cx.forCall post 0 "test" "test"
    unless cx.tyAtRec 0 seq.sp == some (.seq tupleTy) && cx.tyAtRec 0 idx.sp == some tupleTy &&
        cx.tyAtRec 0 member.sp == some .bool do
      throw <| IO.userError "nested projection lost a base or operand recording"
    let .ok term := tr 32 .empty (fun _ => none) cx invert
      | throw <| IO.userError "nested projection failed to translate"
    let .ok (.bool false) := TypedTLA.evalM elabCfg .empty (fun _ => none) term.tm.e
      | throw <| IO.userError "wrong negated projection"
  IO.println "Checked nested index, component and negation operand slots"

open BodyHistory.Slots BodyStmt.Guard.Observed in
/-- At the same span as the pattern, a literal may stamp a type and
convert to Nat. A successful receiver read may stamp its type too. -/
theorem sameSpanRoles (c : Cx) (s : Span) (k : Focus) (d : Nat) :
    SiteWalk c s k (Check.exprAt d (.mk (.int 1) s) (some .nat)) ∧
    SiteWalk c s k (Check.exprAt d (.mk .selfValue s) none) := by
  constructor <;> apply Intrinsic.walk <;> intro impossible <;> exact False.elim impossible

open BodyHistory.Slots BodyStmt.Guard.Observed in
/-- A match in both child positions leaves no expression premises if
its leaves are literals. Pattern support is checked at use time. -/
theorem nestedBranchRoles (c : Cx) (s t : Span) (k : Focus) (p q : _root_.Surface.Pattern)
    (w : Option Check.Ty) :
    let inner : SExpr := .mk (.match_ (.mk (.bool true) t) [.mk p (.mk (.bool false) t) t]) t
    Alias.Branches c s k 12 (.mk (.match_ inner [.mk q inner s]) s) w := by
  intro inner
  have leaves (hint) : Alias.Branches c s k 9 inner hint := by
    rw [Alias.Branches]
    simp only [inner,_root_.Surface.Expr.k,List.mem_singleton,forall_eq,BodyExpr.armBody]
    constructor
    · rw [Alias.Branches]; exact True.intro
    · intro w
      rw [Alias.Branches]; exact True.intro
  rw [Alias.Branches]
  simp only [_root_.Surface.Expr.k,List.mem_singleton,forall_eq,BodyExpr.armBody]
  exact ⟨leaves none,leaves⟩

open BodyHistory.Slots BodyStmt.Guard.Observed in
/-- Neither the collection path nor the projected literal key needs a child premise. -/
theorem indexedBranchRoles (c : Cx) (s : Span) (k : Focus) (p : _root_.Surface.Path)
    (w : Option Check.Ty) :
    let zero : SExpr := .mk (.int 0) s
    let key : SExpr := .mk (.component (.mk (.tuple [zero,zero]) s) 0 s) s
    Alias.Branches c s k 15 (.mk (.tuple [.mk (.range zero zero true) s,
      .mk (.index (.mk (.path p) s) key) s]) s) w := by
  intro zero key
  rw [Alias.Branches]
  simp only [_root_.Surface.Expr.k,List.mem_cons,List.not_mem_nil,or_false]
  intro e mem hint
  rcases mem with rfl | rfl <;> rw [Alias.Branches]
  · simp [zero,_root_.Surface.Expr.k,Alias.Branches]
  · constructor
    · rw [Alias.Branches]; exact True.intro
    · intro t
      rw [Alias.Branches]
      simp only [key,_root_.Surface.Expr.k]
      rw [Alias.Branches]
      simp only [_root_.Surface.Expr.k,List.mem_cons,List.not_mem_nil,or_false,or_self,forall_eq]
      simp [zero,Alias.Branches,_root_.Surface.Expr.k]

open BodyHistory.Slots BodyStmt.Guard.Observed in
/-- The signed minimum may skip its magnitude. The other negation
visits the receiver and can record a derived field at the same span. -/
theorem unaryFieldRoles (c : Cx) (s : Span) (k : Focus) (f : _root_.Surface.Ident) :
    SiteWalk c s k (Check.exprAt 12 (.mk (.unary .neg (.mk (.int 128) s)) s) (some (.bv true 8))) ∧
    Alias.Branches c s k 12 (.mk (.unary .not (.mk (.field (.mk .selfValue s) f) s)) s) none := by
  constructor
  · apply Intrinsic.walk
    intro _ j eq
    have : j = 10 := by omega
    subst j
    apply SiteWalk.unary
    apply Intrinsic.walk
    intro impossible
    exact False.elim impossible
  · simp [Alias.Branches,_root_.Surface.Expr.k]

open BodyHistory.Slots BodyStmt.Guard.Observed in
theorem collectionBranchRoles (c : Cx) (s : Span) (k : Focus) (p : _root_.Surface.Pattern)
    (w : Option Check.Ty) :
    let key : SExpr := .mk (.bool true) s
    let empty : SExpr := .mk (.set []) s
    let full : SExpr := .mk (.set [.mk (.int 0) s]) s
    let seed : SExpr := .mk (.match_ key [.mk p full s]) s
    let row : SExpr := .mk (.tuple [.mk (.seq [empty,seed]) s,.mk (.set [empty,seed]) s]) s
    Alias.Branches c s k 24 (.mk (.map [(key,row)]) s) w := by
  intro key empty full seed row
  have seeded (hint) : Alias.Branches c s k 14 seed hint := by
    rw [Alias.Branches]
    simp only [seed,_root_.Surface.Expr.k,List.mem_singleton,forall_eq,BodyExpr.armBody]
    constructor
    · rw [Alias.Branches]
      exact True.intro
    · intro w
      rw [Alias.Branches]
      simp only [full,_root_.Surface.Expr.k,List.mem_singleton,forall_eq]
      intro hint
      rw [Alias.Branches]
      exact True.intro
  have item (e : SExpr) (mem : e ∈ [empty,seed]) (hint) : Alias.Branches c s k 14 e hint := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · rw [Alias.Branches]
      intro a mem
      contradiction
    · exact seeded hint
  have values (hint) : Alias.Branches c s k 21 row hint := by
    rw [Alias.Branches]
    simp only [row,_root_.Surface.Expr.k]
    intro e mem w
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl <;> rw [Alias.Branches] <;> exact item
  rw [Alias.Branches]
  simp only [_root_.Surface.Expr.k,List.mem_singleton,forall_eq]
  refine ⟨?_,values⟩
  intro hint
  rw [Alias.Branches]
  exact True.intro

#eval show IO Unit from do
  -- Deliberately collide pattern spans so the first recorded type reveals
  -- visit order. This probes the checker before occurrence selection.
  let b : Check.St :=
    { units := #[default], model := default, record := true, within := some "test" }
  let pos : Span := ⟨3330,3331⟩
  let p := Pattern.mk (.path ⟨[⟨"x",pos⟩],pos⟩) pos
  let flag : SExpr := .mk (.match_ (.mk (.int 0) ⟨3323,3324⟩)
    [.mk p (.mk (.bool true) ⟨3335,3339⟩) ⟨3330,3339⟩]) ⟨3317,3340⟩
  let empty : SExpr := .mk (.set []) ⟨3343,3345⟩
  let first : SExpr := .mk (.if_ flag (.mk [] empty ⟨3342,3346⟩)
    (some (.mk (.set []) ⟨3352,3354⟩))) ⟨3314,3354⟩
  let full : SExpr := .mk (.set [.mk (.int 1) ⟨3376,3377⟩]) ⟨3375,3378⟩
  let seed : SExpr := .mk (.match_ (.mk (.bool true) ⟨3362,3366⟩)
    [.mk p full ⟨3369,3378⟩]) ⟨3356,3379⟩
  let observed := fun (st : Check.St) => st.patternRoles.get? (none,0,pos.lo,pos.hi)
  for (kind,ty) in [(ExprKind.seq [first,seed],Check.Ty.seq (.set .int)),
      (.set [first,seed],.set (.set .int))] do
    for (want,expected) in [(none,Check.Ty.bool),(some ty,.int)] do
      let .ok (v,z) := (Check.exprAt 40 (.mk kind ⟨3313,3380⟩) want).run b
        | throw <| IO.userError "collection order control failed to check"
      unless v.ty == ty && observed z == some (expected,.binding) do
        throw <| IO.userError "expected a later Boolean seed or a direct integer visit"
  let .ok (_,z) := (Check.exprAt 40 (.mk (.map [(flag,seed)]) ⟨3313,3381⟩) none).run b
    | throw <| IO.userError "map order control failed to check"
  unless observed z == some (.int,.binding) do
    throw <| IO.userError "map recorded its value before its key"
  IO.println "Checked pattern recording for direct and seeded collection visits and map key order"

open BodyHistory.Slots BodyStmt.Guard.Observed in
/-- The membership probe stops one wrapper earlier than the ordinary
visit. A paired comparison instead spends two further checker steps. -/
theorem probeBranchRoles (c : Cx) (s : Span) (k : Focus) (x : SExpr)
    (regular : ∀ hint, Alias.Branches c s k 10 x hint)
    (literal : Alias.Branches c s k 11 x (some (Check.probeTy .int)))
    (paired : ∀ hint, Alias.Branches c s k 8 x hint) :
    let zero : SExpr := .mk (.int 0) s
    Alias.Branches c s k 14 (.mk (.binary .in_ x (.mk (.set [zero]) s)) s) none ∧
    Alias.Branches c s k 14 (.mk (.binary .le x zero) s) none := by
  intro zero
  constructor <;> rw [Alias.Branches]
  · refine ⟨regular,?_,literal⟩
    simp [zero,Alias.Branches,_root_.Surface.Expr.k]
  · refine ⟨paired,?_⟩
    simp [zero,Alias.Branches,_root_.Surface.Expr.k]

open BodyHistory.Slots BodyStmt.Guard.Observed in
/-- The receiver and reachable's starting node skip callArgsAt.
Self dispatch adds one step before the parameter check. -/
theorem methodBranchRoles (c : Cx) (s : Span) (k : Focus) (m : _root_.Surface.Ident)
    (recv arg : SExpr) (w : Option Check.Ty)
    (input : Alias.Branches c s k 10 recv none)
    (direct : ∀ hint, Alias.Branches c s k 10 arg hint)
    (params : ∀ t, Alias.Branches c s k 9 arg (some t))
    (fallback : ∀ t, Alias.Branches c s k 8 arg (some t)) :
    Alias.Branches c s k 14 (.mk (.method recv m [.mk none arg]) s) w := by
  rw [Alias.Branches]
  refine ⟨input,?_,?_,?_⟩
  · intro label x one
    cases one
    exact direct
  · intro label x mem
    cases List.mem_singleton.mp mem
    exact params
  · intro label x mem
    cases List.mem_singleton.mp mem
    exact fallback

open BodyHistory.Slots BodyStmt.Guard.Observed in
/-- An unparameterized literal with shorthand has just the explicit
field and the spread as recursive obligations. -/
theorem structBranchRoles (c : Cx) (s : Span) (k : Focus) (p : _root_.Surface.Path)
    (a b : _root_.Surface.Ident) (value base : SExpr) (w : Option Check.Ty)
    (field : ∀ t, Alias.Branches c s k 10 value (some t))
    (spread : ∀ id, Alias.Branches c s k 10 base (some (.def_ id))) :
    Alias.Branches c s k 14 (.mk (.struct p [] [(a,none),(b,some value)] (some base)) s) w := by
  rw [Alias.Branches]
  refine ⟨fun h => (h rfl).elim,?_,?_⟩
  · intro f x mem t
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨_,bad⟩ | ⟨_,eq⟩
    · contradiction
    · cases eq; exact field t
  · intro x eq id
    cases eq; exact spread id

open BodyHistory.Slots BodyStmt.Guard.Observed in
theorem guardedBranchRoles (c : Cx) (s : Span) (k : Focus)
    (p : _root_.Surface.Pattern) (x guard body fallback : SExpr)
    (input : Alias.Branches c s k 9 x none)
    (test : Alias.Branches c s k 9 guard (some .bool))
    (left : ∀ w, Alias.Branches c s k 9 body w)
    (right : ∀ w, Alias.Branches c s k 9 fallback w) :
    Alias.Branches c s k 12 (.mk (.guardedMatch x
      [(.mk p body s,some guard),(.mk (.mk .wild s) fallback s,none)]) s) none := by
  rw [Alias.Branches]
  refine ⟨input,?_⟩
  intro row mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact ⟨fun _ eq => by cases eq; exact test,left⟩
  · exact ⟨fun _ eq => by contradiction,right⟩

open BodyHistory.Slots BodyStmt.Guard.Observed in
/-- A single path key receives the domain type without a key expression check. -/
theorem mapBranchRoles (c : Cx) (s : Span) (k : Focus) (x : _root_.Surface.Ident)
    (domain value : SExpr) (kt vt : Check.Ty)
    (input : Alias.Branches c s k 8 domain (some (.set kt)))
    (item : Alias.Branches c s k 10 value (some vt)) :
    let path : _root_.Surface.Path := ⟨[x],s⟩
    let bs : List SBinder := [.mk (.mk (.path path) s) (.in_ domain) s]
    Alias.Branches c s k 14 (.mk (.mapOf (.mk (.path path) s) value bs) s)
      (some (.map kt vt)) := by
  intro path bs
  rw [Alias.Branches]
  refine ⟨?_,?_,item⟩
  · intro bp psp dom pos eq kp h
    simp only [bs,List.cons.injEq,_root_.Surface.Binder.mk.injEq] at eq
    obtain ⟨⟨_,rfl,_⟩,_⟩ := eq
    exact input
  · intro xs h; contradiction

open BodyHistory.Slots BodyStmt.Guard.Observed in
theorem tupleMapBranchRoles (c : Cx) (s : Span) (k : Focus)
    (keys : List SExpr) (bs : List SBinder) (value : SExpr) (kt vt : Check.Ty)
    (groups : Alias.BinderInputs c s k 8 (Alias.Branches c s k 8) bs)
    (key : Alias.Branches c s k 10 (.mk (.tuple keys) s) none)
    (item : Alias.Branches c s k 10 value (some vt)) :
    Alias.Branches c s k 14 (.mk (.mapOf (.mk (.tuple keys) s) value bs) s)
      (some (.map kt vt)) := by
  rw [Alias.Branches]
  refine ⟨?_,fun _ _ => ⟨groups,key⟩,item⟩
  intro _ _ _ _ _ _ h
  contradiction

open BodyHistory.Slots BodyStmt.Guard.Observed in
/-- The domain uses two more steps than the guard and projection.
Both containers pass their element type to the projection. -/
theorem comprehensionRoles (c : Cx) (s : Span) (k : Focus) (p : _root_.Surface.Pattern)
    (domain guard value : SExpr) (t : Check.Ty)
    (input : Alias.Branches c s k 9 domain none)
    (test : Alias.Branches c s k 11 guard (some .bool))
    (item : Alias.Branches c s k 11 value (some t)) :
    let bs : List SBinder := [.mk p (.in_ domain) s]
    Alias.Branches c s k 14 (.mk (.setOf value bs (some guard)) s) (some (.set t)) ∧
    Alias.Branches c s k 14 (.mk (.seqOf value bs (some guard)) s) (some (.seq t)) := by
  intro bs
  have groups : Alias.BinderInputs c s k 9 (Alias.Branches c s k 9) bs := by
    constructor
    · intro a e pos mem
      simp only [bs,List.mem_singleton,_root_.Surface.Binder.mk.injEq] at mem
      obtain ⟨_,h,_⟩ := mem
      cases h; exact input
    · intro a x pos mem
      simp [bs] at mem
  constructor <;> rw [Alias.Branches] <;> exact ⟨groups,fun f h => by cases h; exact test,item⟩

open BodyHistory.Slots BodyStmt.Guard.Observed in
/-- A typed binder and a value domain share a depth. The predicate
tail uses one more checker step and inherits a Boolean expectation. -/
theorem quantBranchRoles (c : Cx) (s : Span) (k : Focus) (p q : _root_.Surface.Pattern)
    (t : _root_.Surface.TypeExpr) (input tail : SExpr)
    (ty : SiteWalk c s k (Check.tyAt 9 t)) (dom : Alias.Branches c s k 9 input none)
    (body : Alias.Branches c s k 10 tail (some .bool)) :
    Alias.Branches c s k 14 (.mk (.quant .all [.mk p (.type t) s,.mk q (.in_ input) s]
      (.mk [] tail s)) s) none := by
  rw [Alias.Branches]
  refine ⟨⟨?_,?_⟩,⟨by simp,body⟩⟩
  · intro a e pos mem
    simp only [List.mem_cons,List.not_mem_nil,or_false,_root_.Surface.Binder.mk.injEq] at mem
    rcases mem with ⟨_,bad,_⟩ | ⟨_,h,_⟩
    · contradiction
    · cases h; exact dom
  · intro a x pos mem
    simp only [List.mem_cons,List.not_mem_nil,or_false,_root_.Surface.Binder.mk.injEq] at mem
    rcases mem with ⟨_,h,_⟩ | ⟨_,bad,_⟩
    · cases h; exact ty
    · contradiction

open BodyHistory.Slots BodyStmt.Guard.Observed in
/-- A method inside a call can be checked directly, as a parameter,
or as an action with separate receiver and argument depths. -/
theorem callBranchRoles (c : Cx) (s : Span) (k : Focus) (p : _root_.Surface.Path)
    (m : _root_.Surface.Ident) (recv arg : SExpr) (w : Option Check.Ty)
    (direct : ∀ hint, Alias.Branches c s k 10 (.mk (.method recv m [.mk none arg]) s) hint)
    (params : ∀ t, Alias.Branches c s k 9 (.mk (.method recv m [.mk none arg]) s) (some t))
    (input : Alias.Branches c s k 9 recv none)
    (actual : ∀ t, Alias.Branches c s k 8 arg (some t)) :
    let action : SExpr := .mk (.method recv m [.mk none arg]) s
    Alias.Branches c s k 14 (.mk (.call (.mk (.path p) s) [.mk none action]) s) w := by
  intro action
  rw [Alias.Branches]
  refine ⟨?_,?_,?_⟩
  · intro _ _ _ h; contradiction
  · intro label x mem
    cases List.mem_singleton.mp mem
    exact params
  · intro label x mem
    cases List.mem_singleton.mp mem
    refine ⟨direct,input,?_⟩
    intro label x mem
    cases List.mem_singleton.mp mem
    exact actual

open BodyHistory.Slots BodyStmt.Guard.Observed in
theorem nonValueRoles (c : Cx) (s : Span) (k : Focus) (d : Nat)
    (w : Option Check.Ty) (kind : _root_.Surface.ExprKind)
    (bad : BodyLayout.NonValue kind ∨ (∃ p ts, kind = .genericPath p ts none) ∨
      ∃ x, kind = .try_ x) : Alias.Branches c s k d (.mk kind s) w := by
  match d with
  | 0 | 1 | 2 => simp only [Alias.Branches]
  | d+3 =>
    rw [Alias.Branches]
    rcases bad with form | ⟨_,_,rfl⟩ | ⟨_,rfl⟩
    · cases form <;> first | exact True.intro | intro bad; contradiction
    · exact True.intro
    · exact True.intro

open BodyHistory.Slots BodyStmt.Guard.Observed in
/-- The final empty else block is unwrapped. Its tail runs at test
depth while the then tail spends one step on blockAt. -/
theorem ifBranchRoles (c : Cx) (s : Span) (k : Focus) (test yes last : SExpr)
    (w : Option Check.Ty)
    (check : Alias.Branches c s k 10 test (some .bool))
    (body : ∀ hint, Alias.Branches c s k 9 yes hint)
    (final : ∀ hint, Alias.Branches c s k 10 last hint) :
    let other : SExpr := .mk (.block (.mk [] last s)) s
    Alias.Branches c s k 14 (.mk (.if_ test (.mk [] yes s) (some other)) s) w := by
  intro other
  rw [Alias.Branches]
  simp only [_root_.Surface.Expr.k]
  intro rs ps e chain
  cases chain with
  | last stop => exact (stop _ _ _ rfl).elim
  | more rest =>
    unfold other at rest
    cases rest with
    | last =>
      refine ⟨?_,final⟩
      intro r mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨check,fun hint => ⟨by simp,body hint⟩⟩

open BodyHistory.Slots BodyStmt.Guard.Observed in
/-- The annotation uses its own type check. Both the initializer and
the tail enter the same depth, but only the tail inherits the hint. -/
theorem blockBranchRoles (c : Cx) (s : Span) (k : Focus) (p : _root_.Surface.Pattern)
    (ann : _root_.Surface.TypeExpr) (rhs tail : SExpr) (w : Option Check.Ty)
    (ty : SiteWalk c s k (Check.tyAt 10 ann))
    (value : ∀ hint, Alias.Branches c s k 10 rhs hint)
    (last : Alias.Branches c s k 10 tail w) :
    Alias.Branches c s k 14 (.mk (.block (.mk [.let_ p (some ann) rhs s] tail s)) s) w := by
  rw [Alias.Branches]
  simp only [_root_.Surface.Expr.k,Alias.BlockInputs,List.mem_singleton,_root_.Surface.Stmt.let_.injEq]
  refine ⟨?_,last⟩
  rintro _ _ _ _ ⟨rfl,rfl,rfl,rfl⟩
  refine ⟨?_,value⟩
  rintro t h
  cases h
  exact ty

open BodyHistory.Slots BodyStmt.Guard.Observed in
/-- Only the first pair changes depth when union has a set hint. -/
theorem typedBranchRoles (c : Cx) (s t u : Span) (k : Focus) (p : _root_.Surface.Path)
    (w : Option Check.Ty)
    (pair : ∀ pos, pos = s ∨ pos = t → ∀ hint,
      Alias.Branches c s k (11-BodyStmt.Want.firstCost w) (.mk (.call (.mk (.path p) p.span) []) pos) hint)
    (last : ∀ hint, Alias.Branches c s k 9 (.mk (.call (.mk (.path p) p.span) []) u) hint) :
    let x : SExpr := .mk (.call (.mk (.path p) p.span) []) s
    let y : SExpr := .mk (.call (.mk (.path p) p.span) []) t
    let z : SExpr := .mk (.call (.mk (.path p) p.span) []) u
    let l : SExpr := .mk (.binary .union x y) ⟨s.lo,t.hi⟩
    Alias.Branches c s k 14 (.mk (.binary .union l z) ⟨s.lo,u.hi⟩) w := by
  intro x y z l
  rw [Alias.Branches]
  change ∀ e cost, BodyStmt.Want.TypedLeaf .union w (.mk (.binary .union l z) ⟨s.lo,u.hi⟩) e cost →
    ∀ hint, Alias.Branches c s k (11-cost) e hint
  intro e cost leaf hint
  unfold l x at leaf
  cases leaf with
  | start stop => exact (stop rfl).elim
  | later => exact last hint
  | left prior =>
    cases prior with
    | later bad => contradiction
    | left prev => cases prev
    | start _ side =>
      rcases side with rfl | rfl
      · exact pair s (.inl rfl) hint
      · exact pair t (.inr rfl) hint

open BodyHistory.Slots BodyStmt.Guard.Observed in
/-- A call at the head of a flattened sum is visited at the same depth
as the last literal. A single addition reaches it through pairAt. -/
theorem chainBranchRoles (c : Cx) (s t u : Span) (k : Focus) (p : _root_.Surface.Path)
    (flat : ∀ hint, Alias.Branches c s k 10 (.mk (.call (.mk (.path p) p.span) []) s) hint)
    (pair : ∀ hint, Alias.Branches c s k 8 (.mk (.call (.mk (.path p) p.span) []) s) hint) :
    let x : SExpr := .mk (.call (.mk (.path p) p.span) []) s
    let y : SExpr := .mk (.int 1) t
    let z : SExpr := .mk (.int 2) u
    let l : SExpr := .mk (.binary .add x y) ⟨s.lo,t.hi⟩
    Alias.Branches c s k 14 (.mk (.binary .add l z) ⟨s.lo,u.hi⟩) none ∧
      Alias.Branches c s k 14 l none := by
  intro x y z l
  constructor
  · rw [Alias.Branches]
    change (∀ e, BodyStmt.Want.ChainLeaf .add l e → ∀ hint, Alias.Branches c s k 10 e hint) ∧
      (∀ hint, Alias.Branches c s k 10 z hint)
    constructor
    · intro e leaf hint
      unfold l x at leaf
      cases leaf with
      | first stop => exact (stop.elim (by nofun) (fun bad => bad rfl)).elim
      | left _ prior => cases prior; exact flat hint
      | right => simp [y,Alias.Branches,_root_.Surface.Expr.k]
    · simp [z,Alias.Branches,_root_.Surface.Expr.k]
  · rw [Alias.Branches]
    change (∀ hint, Alias.Branches c s k 8 x hint) ∧ (∀ hint, Alias.Branches c s k 8 y hint)
    constructor
    · exact pair
    · simp [y,Alias.Branches,_root_.Surface.Expr.k]

open BodyStmt BodyStmt.Guard.Observed BodyHistory.Slots in
/-- An arm occurrence excludes a collision in a constant's assigned
value, even when the assignment comes from a different source unit. -/
theorem matchAssignmentApart {rs : RequestRoots st} {act d b xs tail n Γ c endState}
    {x e : SExpr} {arms : List _root_.Surface.Arm} {p : _root_.Surface.Pattern} {loc s : Span}
    {name row value}
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs act d b xs tail n Γ c)
    (slot : SlotInSuffix (.mk (.match_ x arms) s) endState (if act then rs.state else .bool)
      tail act d b xs)
    (mem : _root_.Surface.Arm.mk p e loc ∈ arms)
    (found : c.st.consts.get? name = some row) (hit : row.value = some value) :
    Good ((BodyStmt.Guard.Observed.site c p.sp).home row.valueUnit) value := by
  have charge := selectedCharge selected here slot (matchCharge mem (fun _ => patternCost p))
  obtain ⟨_,_,checked⟩ := here.checked
  rw [← here.finalState] at checked
  obtain ⟨w⟩ := BodyHistory.checkedHistory checked
  obtain ⟨ph⟩ := BodyHistory.phases w
  exact charge.assignment ph (by rw [here.finalState]; exact BodyLimits.roots_spanInjective selected)
    found hit

open BodyStmt BodyStmt.Guard.Observed in
/-- At the boundary of a selected initializer the watched arm slot
starts empty and its post-match read survives the entire suffix. -/
theorem matchLetReads {rs : RequestRoots st} {act d b xs tail n Γ c z u v w pat ann pos}
    {x e : SExpr} {arms : List _root_.Surface.Arm} {p : _root_.Surface.Pattern} {loc s : Span}
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs act (if act then d+1 else d) b
      (.let_ pat ann (.mk (.match_ x arms) s) pos :: xs) tail n Γ c)
    (start : BeforeRhs (p := pat) act d b ann (.mk (.match_ x arms) s) w z)
    (run : (Check.exprAt d (.mk (.match_ x arms) s) w).run z = .ok (v,u))
    (mem : _root_.Surface.Arm.mk p e loc ∈ arms) :
    slot (scanCx c) p.sp z = none ∧ slot (scanCx c) p.sp c.st = slot (scanCx c) p.sp u := by
  obtain ⟨_,pre,post⟩ := matchIntervals selected here start run
    (Registration.phases (scanCx c)) mem (fun _ => patternCost p)
  exact ⟨vacant pre,survives post⟩

open BodyHistory.Slots BodyLimits.Occurrence BodyStmt.Guard.Observed in
/-- A lower-bound match at home cannot bind the watched pattern in a
supported alias, regardless of the spans of the surrounding expressions. -/
theorem excludesAliasCollision {c : Cx} {p : _root_.Surface.Pattern} {x e hi : SExpr}
    {loc s t : Span} {closed : Bool} :
    ¬ Good ((BodyStmt.Guard.Observed.site c p.sp).home c.unit)
      (TypeExpr.mk (.range (.mk (.match_ x [.mk p e loc]) s) hi closed) t) := by
  intro src
  rcases (Good.trange src).1 with bad | apart
  · contradiction
  obtain ⟨n,away⟩ := apart ⟨rfl,rfl⟩
  rw [visit.eq_def] at away
  dsimp only at away
  have rows : ByRole.Grows p.sp
      ([_root_.Surface.Arm.mk p e loc].forM fun a => visit n (.arm a)) .pattern :=
    ByRole.growsList fun _ => ByRole.growsVisit
  have rest := (away.seq ByRole.growsAdd (ByRole.Grows.seq ByRole.growsVisit rows)).2
  have row := (rest.seq ByRole.growsVisit rows).2.each (fun _ => ByRole.growsVisit) _ (.head _)
  cases n with
  | zero =>
    obtain ⟨_,_,run,_⟩ := row
    rw [visit] at run
    contradiction
  | succ n =>
    rw [visit.eq_def] at row
    obtain ⟨a,b,run,same⟩ := (row.seq ByRole.growsVisit ByRole.growsVisit).1
    have cost := patternCost p a b run
    change b.count (ByRole.pin p.sp .pattern) = a.count (ByRole.pin p.sp .pattern) at same
    omega

#eval show IO Unit from do
  let watched : Span := ⟨3110,3111⟩
  let path : _root_.Surface.Path := ⟨[⟨"A",3130,3131⟩,⟨"K",3133,3134⟩],3130,3134⟩
  for collision in [false,true] do
    let pos := if collision then watched else (⟨3112,3113⟩ : Span)
    let pat := Pattern.mk (.path ⟨[⟨"x",pos⟩],pos⟩) pos
    let lo : SExpr := .mk (.match_ (.mk (.bool true) ⟨3105,3109⟩)
      [.mk pat (.mk (.int 0) ⟨3117,3118⟩) ⟨3110,3118⟩]) ⟨3100,3120⟩
    let ty := TypeExpr.mk (.range lo (.mk (.int 1) ⟨3123,3124⟩) true) ⟨3100,3124⟩
    let b : Check.St :=
      { units := #[default], model := default, record := true, within := some "test"
        names := ({} : Std.HashMap String Check.TypeName).insert "A" (.alias ty 0) }
    let slot := fun (st : Check.St) (s : Span) => st.patternRoles.get? (none,0,s.lo,s.hi)
    unless (slot b watched).isNone && (b.aliasTys.get? "A").isNone do
      throw <| IO.userError "alias control requires empty role and alias slots"
    for mono in [true,false] do
      let input := { b with inMono := mono, synthetic := !mono }
      let .ok (_,direct) := (Check.tyAt 40 ty).run input
        | throw <| IO.userError "caller range annotation failed"
      let .ok (none,decl) := (Check.resolveCtorAt 40 path none).run input
        | throw <| IO.userError "alias lookup from a specialized caller failed"
      let owned := fun (q : Check.St) => q.patternRoles.get? (some "test",0,pos.lo,pos.hi)
      unless owned direct == some (.bool,.binding) && (slot direct pos).isNone &&
          (owned decl).isNone && slot decl pos == some (.bool,.binding) &&
          decl.inMono == mono && decl.synthetic == !mono && decl.within == some "test" do
        throw <| IO.userError "annotation or alias range used the wrong recording owner"
    let .ok (none,z) := (Check.resolveCtorAt 40 path none).run b
      | throw <| IO.userError "A::K did not resolve to a non-constructor"
    unless (z.aliasTys.get? "A").isSome && slot z pos == some (.bool,.binding) &&
        (slot z watched).isSome == collision do
      throw <| IO.userError "uncached alias bound recorded the wrong pattern site"
    let otherUnit := { b with units := #[default,default], names := b.names.insert "A" (.alias ty 1) }
    let .ok (none,remote) := (Check.resolveCtorAt 40 path none).run otherUnit
      | throw <| IO.userError "uncached alias in a second unit failed"
    unless (slot remote watched).isNone &&
        remote.patternRoles.get? (none,1,pos.lo,pos.hi) == some (.bool,.binding) do
      throw <| IO.userError "alias bound did not isolate the pattern by unit"
    let link := TypeExpr.mk (.path ⟨[⟨"B",3140,3141⟩],3140,3141⟩ []) ⟨3140,3141⟩
    let second : Span := ⟨3150,3151⟩
    let hi : SExpr := .mk (.match_ (.mk (.bool false) ⟨3143,3148⟩)
      [.mk (.mk (.path ⟨[⟨"y",second⟩],second⟩) second)
        (.mk (.int 2) ⟨3155,3156⟩) ⟨3150,3156⟩]) ⟨3142,3157⟩
    let other := TypeExpr.mk (.range (.mk (.int 0) ⟨3136,3137⟩) hi false) ⟨3136,3157⟩
    let pair := TypeExpr.mk (.tuple [ty,other]) ⟨3099,3158⟩
    let chain := { b with names := (b.names.insert "A" (.alias link 0)).insert "B" (.alias pair 0) }
    let .ok (none,last) := (Check.resolveCtorAt 40 path none).run chain
      | throw <| IO.userError "uncached chain to a tuple of ranges failed"
    let some (.tuple [.range ..,.range ..]) := last.aliasTys.get? "B"
      | throw <| IO.userError "terminal alias did not cache the tuple"
    unless last.aliasTys.get? "A" == last.aliasTys.get? "B" && last.aliasStack.isEmpty &&
        slot last pos == some (.bool,.binding) && slot last second == some (.bool,.binding) &&
        (slot last watched).isSome == collision do
      throw <| IO.userError "alias chain lost a bound observation or left a pending key"
    let localTrait := TypeExpr.mk (.anyTrait ⟨[⟨"Witness",3161,3168⟩],3161,3168⟩ []) ⟨3159,3168⟩
    let imported := TypeExpr.mk (.path ⟨[⟨"lib",3170,3173⟩,⟨"B",3175,3176⟩],3170,3176⟩ [])
      ⟨3170,3176⟩
    let result := TypeExpr.mk (.path ⟨[⟨"Result",3090,3096⟩],3090,3096⟩ [localTrait,imported])
      ⟨3090,3177⟩
    let root : Check.SrcUnit := { (default : Check.SrcUnit) with uses := [("lib",1)] }
    let lib : Check.SrcUnit := { (default : Check.SrcUnit) with pre := "lib::" }
    let names := ((b.names.insert "A" (.alias result 0)).insert "B" (.alias ty 0)).insert
      "lib::B" (.alias other 1)
    let state := { b with names, units := #[root,lib], plain := [("Witness","B")] }
    let okPath : _root_.Surface.Path := ⟨[⟨"A",3180,3181⟩,⟨"Ok",3183,3185⟩],3180,3185⟩
    let .ok (some (.def_ 0,0),post) := (Check.resolveCtorAt 40 okPath none).run state
      | throw <| IO.userError "trait and qualified alias arguments failed to resolve A::Ok"
    let some (.def_ 0) := post.aliasTys.get? "A"
      | throw <| IO.userError "alias did not allocate the Result variant"
    unless slot post pos == some (.bool,.binding) && (slot post second).isNone &&
        post.patternRoles.get? (none,1,second.lo,second.hi) == some (.bool,.binding) &&
        (slot post watched).isSome == collision && post.cur == 0 && post.aliasStack.isEmpty do
      throw <| IO.userError "trait or qualified alias recorded outside its declaration unit"
    let useG := TypeExpr.mk (.path ⟨[⟨"lib",3190,3193⟩,⟨"G",3195,3196⟩],3190,3196⟩ [ty])
      ⟨3190,3199⟩
    let param := TypeExpr.mk (.path ⟨[⟨"T",3211,3212⟩],3211,3212⟩ []) ⟨3211,3212⟩
    let item : _root_.Surface.TypeItem :=
      ⟨⟨"G",3200,3201⟩,[⟨"T",3202,3203⟩],.variant [
        ⟨⟨"K",3209,3210⟩,.positional [param],3209,3213⟩,
        ⟨⟨"P",3215,3216⟩,.named [⟨⟨"n",3217,3218⟩,other,3217,3220⟩],3215,3221⟩],3200,3221⟩
    let generic := { state with
      names := (state.names.insert "A" (.alias useG 0)).insert "D" (.alias useG 0)
      genericTypes := state.genericTypes.insert "lib::G" (item,1) }
    let .ok (some (.def_ 0,0),cold) := (Check.resolveCtorAt 40 path none).run generic
      | throw <| IO.userError "generic alias A::K failed on a cache miss"
    let some ⟨_,.variant [⟨"K",[⟨_,.range ..⟩]⟩,⟨"P",[⟨"n",.range ..⟩]⟩]⟩ := cold.types[0]?
      | throw <| IO.userError "generic alias lost its positional substitution or named payload"
    unless slot cold pos == some (.bool,.binding) && (slot cold second).isNone &&
        cold.patternRoles.get? (none,1,second.lo,second.hi) == some (.bool,.binding) &&
        cold.tySubst.isEmpty && cold.cur == 0 do
      throw <| IO.userError "generic alias confused argument and payload units or leaked its substitution"
    let dPath : _root_.Surface.Path := ⟨[⟨"D",3222,3223⟩,⟨"P",3225,3226⟩],3222,3226⟩
    let .ok (some (.def_ 0,1),warm) := (Check.resolveCtorAt 40 dPath none).run cold
      | throw <| IO.userError "second alias failed to use the existing generic instance"
    unless warm.types.size == 1 && warm.aliasTys.get? "D" == some (.def_ 0) &&
        warm.patternRoles.size == cold.patternRoles.size do
      throw <| IO.userError "generic cache hit duplicated a type or binding"
    -- Retain the identical range key but leave both role slots empty.
    let .ok (some (.def_ 0,0),silent) := (Check.resolveCtorAt 40 path none).run
        { generic with record := false }
      | throw <| IO.userError "failed to prime the instance without recording"
    unless silent.patternRoles.isEmpty && silent.types.size == 1 && !silent.monoTypes.isEmpty &&
        (silent.aliasTys.get? "D").isNone do
      throw <| IO.userError "cache control needs a primed instance and an unchecked second alias"
    let .ok (some (.def_ 0,0),cached) := (Check.resolveCtorAt 40 path none).run
        { silent with record := true }
      | throw <| IO.userError "primed alias did not resolve"
    unless cached.patternRoles.isEmpty do
      throw <| IO.userError "an alias hit repeated the argument or payload check"
    let .ok (some (.def_ 0,1),replayed) := (Check.resolveCtorAt 40 dPath none).run cached
      | throw <| IO.userError "second alias did not resolve the primed instance"
    unless replayed.types.size == 1 && replayed.patternRoles.size == 1 &&
        slot replayed pos == some (.bool,.binding) do
      throw <| IO.userError "an instance hit must check its argument and skip its payload"
    let tag : _root_.Surface.TypeItem :=
      ⟨⟨"Tag",3980,3983⟩,[⟨"T",3984,3985⟩],.variant [
        ⟨⟨"Unit",3989,3993⟩,.none,3989,3993⟩,
        ⟨⟨"Data",3995,3999⟩,.positional [other],3995,4002⟩],3980,4003⟩
    let tags := { state with genericTypes := state.genericTypes.insert "lib::Tag" (tag,1) }
    let base : _root_.Surface.Path := ⟨[⟨"lib",4010,4013⟩,⟨"Tag",4015,4018⟩],4010,4018⟩
    let member := fun (name : String) =>
      _root_.Surface.Expr.mk (.genericPath base [ty] (some ⟨name,4026,4030⟩)) ⟨4010,4030⟩
    let .ok (v,resolved) := (Check.exprAt 40 (member "Unit") none).run tags
      | throw <| IO.userError "nullary member of an imported generic variant failed"
    let some (.ctor (.def_ 0) 0) := resolved.resAt.get? (0,4010,4018)
      | throw <| IO.userError "generic member did not record its constructor at the path"
    unless v.ty == .def_ 0 && slot resolved pos == some (.bool,.binding) &&
        resolved.patternRoles.get? (none,1,second.lo,second.hi) == some (.bool,.binding) &&
        (slot resolved second).isNone && resolved.cur == 0 && resolved.tySubst.isEmpty do
      throw <| IO.userError "generic member lost caller or declaration pattern sites"
    for bad in ["Data","Missing"] do
      let .error _ := (Check.exprAt 40 (member bad) none).run resolved
        | throw <| IO.userError "generic value path accepted a payload or unknown member"
    let key : _root_.Surface.Path := ⟨[⟨"lib",4040,4043⟩,⟨"C",4045,4046⟩],4040,4046⟩
    let read : SExpr := .mk (.path key) ⟨4040,4046⟩
    let row : Check.ConstDef := ⟨⟨⟨"C",4050,4051⟩,other,none,4050,4058⟩,1,none,1,false⟩
    let fresh := { state with consts := state.consts.insert "lib::C" row }
    let .ok (v,checked) := (Check.exprAt 40 read none).run fresh
      | throw <| IO.userError "constant with an imported range type failed"
    let some (.const "lib::C") := checked.resAt.get? (0,4040,4046)
      | throw <| IO.userError "imported constant did not resolve at the caller"
    unless checked.constTys.get? "lib::C" == some v.ty && checked.constStack.isEmpty &&
        checked.patternRoles.get? (none,1,second.lo,second.hi) == some (.bool,.binding) &&
        (slot checked second).isNone && checked.cur == 0 do
      throw <| IO.userError "constant type lost its declaration site or leaked the constant stack"
    let .ok (_,primed) := (Check.exprAt 40 read none).run { fresh with record := false }
      | throw <| IO.userError "failed to prime the constant type without recording"
    let .ok (again,hit) := (Check.exprAt 40 read none).run { primed with record := true }
      | throw <| IO.userError "cached constant type failed"
    unless again.ty == v.ty && hit.patternRoles.isEmpty && hit.constStack.isEmpty do
      throw <| IO.userError "cached constant type repeated its bound check"
    let .error _ := (Check.exprAt 40 read none).run { fresh with constStack := ["lib::C"] }
      | throw <| IO.userError "recursive constant type accepted on a cache miss"
    let givenRow := { row with value := some lo, valueUnit := 0 }
    let supplied := { fresh with consts := fresh.consts.insert "lib::C" givenRow
                                 constOrder := ["lib::C"] }
    let .ok ([],both) := Check.defineConsts.run supplied
      | throw <| IO.userError "imported range and supplied constant value failed"
    unless both.patternRoles.get? (none,1,second.lo,second.hi) == some (.bool,.binding) &&
        (slot both second).isNone && slot both pos == some (.bool,.binding) &&
        (both.patternRoles.get? (none,1,pos.lo,pos.hi)).isNone &&
        (slot both watched).isSome == collision && both.cur == 0 do
      throw <| IO.userError "constant type and value recorded at the wrong units"
  IO.println "Checked declaration and assignment units across both constant loops"
  IO.println "Checked imported constant type recording on a miss, a hit and a cycle"
  IO.println "Checked generic member argument and payload observations in distinct units"
  IO.println "Checked argument reevaluation on an instance hit and no replay on an alias hit"
  IO.println "Checked generic alias arguments and both payload forms on a miss and a hit"
  IO.println "Checked local trait and imported alias dispatch inside Result arguments"
  IO.println "Checked disjoint and colliding lower-bound patterns during uncached alias resolution"
  IO.println "Checked caller and declaration pattern owners for the same range annotation"

#eval show IO Unit from do
  let pos : Span := ⟨2200,2206⟩
  let ident := fun (text : String) => _root_.Surface.Ident.mk text pos
  let abstractType := fun name => _root_.Surface.Item.type ⟨ident name,[],.atoms,pos⟩
  let model : Check.ResolvedModel := ⟨ident "M",pos,[
    .atoms (ident "Color") (["shared","red"].map ident) pos,
    .atoms (ident "Shape") (["square","circle","shared"].map ident) pos]⟩
  let start := fun name =>
    let src : Check.SrcUnit := { (default : Check.SrcUnit) with file := ⟨[
      abstractType "Color",abstractType "Shape",.struct ⟨ident name,[],[],[],pos⟩,
      .type ⟨ident "Tag",[],.variant [⟨ident "Quiet",.none,pos⟩],pos⟩]⟩ }
    ({ units := #[src], model := model } : Check.St)
  let .ok ((),post) := BodyLayout.ConstantRows.headers.run (BodyEntry.recordingStart (start "Box"))
    | throw <| IO.userError "declarations after two atom types failed"
  unless post.atoms.get? "shared" == some [(0,0),(1,2)] &&
      Front.lay post Front.layDepth (.def_ 0) == some .atom &&
      Front.lay post Front.layDepth (.def_ 1) == some .atom do
    throw <| IO.userError "defining Box and Tag displaced an atom owner or label index"
  let .error diag := Check.declareTypes.run (BodyEntry.recordingStart (start "Shape"))
    | throw <| IO.userError "struct replaced an existing atom owner"
  unless diag.msg == "type Shape is declared twice" do
    throw <| IO.userError "unexpected duplicate atom owner diagnostic"
  IO.println "Checked shared atom owners through type and callable declarations"

#eval show IO Unit from do
  let sp : SpecItem := ⟨⟨"S",2100,2101⟩,[],⟨2095,2103⟩⟩
  let unit : Check.SrcUnit := { (default : Check.SrcUnit) with pre := "lib::", file := ⟨[.spec sp]⟩ }
  let start : Check.St := { units := #[default,unit], model := default }
  let .ok ((),registered) := Check.declareSpecs.run start
    | throw <| IO.userError "spec registration failed"
  let some (decl,1) := registered.specs.get? "lib::S"
    | throw <| IO.userError "registered spec lost its source unit"
  unless decl.name.text == "S" && decl.span == sp.span do
    throw <| IO.userError "registered spec lost its source declaration"
  let .error diag := Check.declareSpecs.run registered
    | throw <| IO.userError "spec registration overwrote a live key"
  unless diag.msg == "spec S is declared twice" do
    throw <| IO.userError "unexpected duplicate spec diagnostic"
  IO.println "Checked spec origin after registration and rejected a duplicate key"

#eval show IO Unit from do
  let start : Check.St :=
    { units := #[default], model := default, record := true, within := some "f"
      monoOrigin := ({} : Std.HashMap Nat (String × List Check.Ty)).insert 0 ("$Result",[.bool,.bool]) }
  let .ok ((),input) := (Check.bind "r" (.def_ 0)).run start
    | throw <| IO.userError "could not bind Result argument"
  let read := fun (s : Span) => _root_.Surface.Expr.mk (.path ⟨[⟨"r",s⟩],s⟩) s
  let x := Pattern.mk (.path ⟨[⟨"x",4305,4306⟩],4305,4306⟩) ⟨4305,4306⟩
  let p := Pattern.mk (.path ⟨[⟨"p",4321,4322⟩],4321,4322⟩) ⟨4321,4322⟩
  let inner : SExpr := .mk (.match_ (.mk (.bool true) ⟨4314,4318⟩)
    [.mk p (read ⟨4326,4327⟩) ⟨4321,4327⟩]) ⟨4309,4329⟩
  for propagate in [false,true] do
    let rhs := if propagate then _root_.Surface.Expr.mk (.try_ inner) ⟨4309,4330⟩ else inner
    let body := _root_.Surface.Block.mk [.let_ x none rhs ⟨4301,4331⟩] (read ⟨4332,4333⟩) ⟨4300,4334⟩
    let .ok (v,post) := (Check.fnBlock body (.def_ 0)).run input
      | throw <| IO.userError s!"function operand rejected, propagation={propagate}"
    unless v.ty == .def_ 0 && post.patternRoles.get? (none,0,4321,4322) == some (.bool,.binding) &&
        (post.patternRoles.get? (none,0,4305,4306)).isNone && (post.body.scopes.map (·.map fun (n,t,_) => (n,t))) == [[("r",.def_ 0)]] do
      throw <| IO.userError s!"wrong pattern slot or scope after function, propagation={propagate}"
  IO.println "Checked ordinary and propagating function operands and scoped pattern writes"

#eval show IO Unit from do
  let start : Check.St :=
    { units := #[default], model := default, record := true, within := some "act" }
  let .ok ((),input) := (Check.bind "r" (.option .bool)).run start
    | throw <| IO.userError "could not bind Option argument"
  let p := Pattern.mk (.path ⟨[⟨"None",4410,4414⟩],4410,4414⟩) ⟨4410,4414⟩
  let rhs : SExpr := .mk (.path ⟨[⟨"r",4417,4418⟩],4417,4418⟩) ⟨4417,4418⟩
  for guard in [true,false] do
    let loc : Span := ⟨4400,4419⟩
    let line : SStmt := if guard then .requireLet p rhs loc else .let_ p none rhs loc
    let body := _root_.Surface.Block.mk [line] (.mk (.bool true) ⟨4420,4424⟩) ⟨4399,4425⟩
    let .ok ((),post) := (Check.stepBlock body .bool).run input
      | throw <| IO.userError s!"action line failed, guard={guard}"
    let ty := Check.Ty.option .bool
    unless post.patternRoles.get? (none,0,4410,4414) ==
        (if guard then some (ty,.ctor ty 0) else none) && post.patternRoles.size == (if guard then 1 else 0) do
      throw <| IO.userError s!"wrong None role after action line, guard={guard}"
  IO.println "Checked that require-let observes None and an action let only binds the name"

#eval show IO Unit from do
  let start : Check.St :=
    { units := #[default], model := default, record := true, within := some "act" }
  let arm := fun (i : Nat) =>
    let s : Span := ⟨i,i+1⟩
    let p := Pattern.mk (.path ⟨[⟨"x",s⟩],s⟩) s
    let result := _root_.Surface.Expr.mk (.path ⟨[⟨"x",i+5,i+6⟩],i+5,i+6⟩) ⟨i+5,i+6⟩
    _root_.Surface.Expr.mk (.match_ (.mk (.bool false) ⟨i-8,i-3⟩)
      [.mk p result ⟨i,i+6⟩]) ⟨i-14,i+8⟩
  let tail : SExpr := .mk (.if_ (.mk (.bool true) ⟨4450,4454⟩)
    (.mk [] (arm 4471) ⟨4456,4480⟩) (some (arm 4500))) ⟨4447,4508⟩
  let body := _root_.Surface.Block.mk [] tail ⟨4446,4509⟩
  let .ok ((),first) := (Check.stepBlock body .bool).run start
    | throw <| IO.userError "conditional action failed"
  let .ok ((),second) := (Check.stepBlock body .bool).run
      { first with within := some "inst", inMono := true }
    | throw <| IO.userError "specialized conditional action failed"
  for i in [4471,4500] do
    unless first.patternRoles.get? (none,0,i,i+1) == some (.bool,.binding) &&
        second.patternRoles.get? (none,0,i,i+1) == some (.bool,.binding) &&
        second.patternRoles.get? (some "inst",0,i,i+1) == some (.bool,.binding) do
      throw <| IO.userError s!"lost action branch or owner at {i}"
  IO.println "Checked both action branches and their pattern owners under repeated syntax"
  for mono in [true,false] do
    let .ok ((),fresh) := (Check.stepBlock body .bool).run
        { start with within := some "other", inMono := mono, synthetic := !mono }
      | throw <| IO.userError "neighboring action failed on a fresh table"
    for i in [4471,4500] do
      unless (fresh.patternRoles.get? (none,0,i,i+1)).isNone &&
          (fresh.patternRoles.get? (some "act",0,i,i+1)).isNone &&
          fresh.patternRoles.get? (some "other",0,i,i+1) == some (.bool,.binding) do
        throw <| IO.userError s!"neighbor wrote another owner's pattern at {i}, mono={mono}"
  IO.println "Checked empty ordinary slots across queued and synthetic actions"

open BodyHistory.Slots in
#eval show IO Unit from do
  let watched : Span := ⟨4600,4601⟩
  let name := fun (s : Span) => Pattern.mk (.path ⟨[⟨"x",s⟩],s⟩) s
  let expr := fun (s : Span) (i : Nat) =>
    _root_.Surface.Expr.mk (.match_ (.mk (.bool true) ⟨i,i+4⟩)
      [.mk (name s) (.mk (.int 0) ⟨i+12,i+13⟩) ⟨i+6,i+13⟩]) ⟨i-6,i+14⟩
  for where_ in ["separate","prefix","binder","annotation","suffix","tail"] do
    let site := fun place i => if where_ == place then watched else (⟨i,i+1⟩ : Span)
    let prior : SStmt := .requireLet (name (site "prefix" 4520)) (.mk (.bool true) ⟨4524,4528⟩) ⟨4510,4529⟩
    let lower := expr (site "annotation" 4550) 4544
    let ann := TypeExpr.mk (.range lower (.mk (.int 1) ⟨4562,4563⟩) true) ⟨4538,4563⟩
    let selected : SStmt := .let_ (name (site "binder" 4535)) (some ann)
      (expr watched 4594) ⟨4530,4610⟩
    let later : SStmt := .let_ (name (site "suffix" 4620)) none (.mk (.int 0) watched) ⟨4615,4626⟩
    let some ((),keys) := (suffixSites 10 [prior,selected,later] (expr (site "tail" 4650) 4644)).run []
      | throw <| IO.userError s!"match-let occurrence walk failed at {where_}"
    unless keys.count (ByRole.pin watched .pattern) == (if where_ == "separate" then 1 else 2) &&
        keys.count (ByRole.pin watched .expression) == 1 do
      throw <| IO.userError s!"wrong match-let occurrence charge at {where_}"
  IO.println "Checked match-let pattern charges across the prefix, binder, annotation and suffix"

#eval show IO Unit from do
  let pos : Span := ⟨4710,4711⟩
  let pat := Pattern.mk (.path ⟨[⟨"x",pos⟩],pos⟩) pos
  let lo : SExpr := .mk (.match_ (.mk (.bool true) ⟨4705,4709⟩)
    [.mk pat (.mk (.int 0) ⟨4717,4718⟩) ⟨4710,4718⟩]) ⟨4700,4720⟩
  let ty := TypeExpr.mk (.range lo (.mk (.int 1) ⟨4723,4724⟩) true) ⟨4700,4724⟩
  let item : StructItem := ⟨⟨"G",4680,4681⟩,[⟨"T",4682,4683⟩],[],[],4680,4686⟩
  let seed : Check.St := { units := #[default], model := default, record := true }
  let st := { seed with genericStructs := seed.genericStructs.insert "G" (item,0) }
  -- Discover the instance name separately so the setting runs with a cold cache.
  let .ok (.def_ id,warm) := (Check.instGeneric "G" [ty] pos).run st
    | throw <| IO.userError "generic model setting failed to instantiate"
  let some d := warm.types[id]? | throw <| IO.userError "generic setting lost its definition"
  let make := d.name ++ "::make"
  let plain := fun (name : String) (s : Span) => _root_.Surface.Expr.mk (.path ⟨[⟨name,s⟩],s⟩) s
  let generic : SExpr := .mk (.genericPath ⟨[⟨"G",4698,4699⟩],4698,4699⟩
    [ty] (some ⟨"make",4727,4731⟩)) ⟨4698,4731⟩
  for cold in [false,true] do
    let key := if cold then make else "start"
    let init := if cold then generic else plain "start" ⟨4698,4703⟩
    let b := { st with callables := (st.callables.insert key (.action [] .bool)).insert "step" (.action [.bool] .bool) }
    let settings := [("init",init),("next",plain "step" ⟨4740,4744⟩)]
    let .ok ((ik,"step",.bool),post) := (Check.behavior settings "model" ⟨"M",4670,4671⟩).run b
      | throw <| IO.userError s!"model actions failed, generic={cold}"
    unless ik == key && post.patternRoles.get? (none,0,pos.lo,pos.hi) ==
        (if cold then some (.bool,.binding) else none) do
      throw <| IO.userError s!"model action setting lost the range pattern distinction, generic={cold}"
  IO.println "Checked pattern writes for generic and plain model action settings"

#eval show IO Unit from do
  let seed : Check.St := { units := #[default], model := default, record := true }
  let .ok ((),b) := (Check.bind "outer" .bool).run seed
    | throw <| IO.userError "could not seed model capture"
  let arg := TypeExpr.mk (.path ⟨[⟨"Bool",4803,4807⟩],4803,4807⟩ []) ⟨4803,4807⟩
  let ps : List _root_.Surface.Param := [.mk ⟨"s",4800,4801⟩ arg ⟨4800,4807⟩]
  let pat := Pattern.mk (.path ⟨[⟨"x",4820,4821⟩],4820,4821⟩) ⟨4820,4821⟩
  let body : SExpr := .mk (.match_ (.mk (.path ⟨[⟨"s",4816,4817⟩],4816,4817⟩) ⟨4816,4817⟩)
    [.mk pat (.mk (.path ⟨[⟨"outer",4825,4830⟩],4825,4830⟩) ⟨4825,4830⟩)
      ⟨4820,4830⟩]) ⟨4810,4832⟩
  let wrapped : SExpr := .mk (.block (.mk [] body ⟨4809,4833⟩)) ⟨4809,4833⟩
  for e in [body,wrapped] do
    for act in [false,true] do
      let checker := if act then Check.liftAction ps e .bool
        else Check.liftFn ps e .bool (some .bool) "predicate"
      let .error _ := checker.run seed
        | throw <| IO.userError "model closure accepted an absent capture"
      let .ok ((),z) := checker.run b
        | throw <| IO.userError s!"capturing model closure failed, action={act}"
      unless z.patternRoles.get? (none,0,4820,4821) == some (.bool,.binding) &&
          (z.body.scopes.map (·.map fun (n,t,_) => (n,t))) == [[("outer",.bool)]] do
        throw <| IO.userError s!"model closure lost the arm binding or leaked its scope, action={act}"
  IO.println "Checked lifted function and fairness action captures, pattern writes and scope restoration"

#eval show IO Unit from do
  let seed : Check.St := { units := #[default,default], model := default, record := true }
  let name := fun (n : String) (s : Span) => _root_.Surface.Expr.mk (.path ⟨[⟨n,s⟩],s⟩) s
  let closureOf := fun (ty : String) (i : Nat) =>
    let arg := TypeExpr.mk (.path ⟨[⟨ty,i+2,i+6⟩],i+2,i+6⟩ []) ⟨i+2,i+6⟩
    let pat := Pattern.mk (.path ⟨[⟨"x",i+16,i+17⟩],i+16,i+17⟩) ⟨i+16,i+17⟩
    let body : SExpr := .mk (.match_ (name "s" ⟨i+13,i+14⟩)
      [.mk pat (name "x" ⟨i+21,i+22⟩) ⟨i+16,i+22⟩]) ⟨i+7,i+24⟩
    _root_.Surface.Expr.mk (.closure [.mk ⟨"s",i,i+1⟩ arg ⟨i,i+6⟩] body) ⟨i-1,i+24⟩
  let closure := closureOf "Bool"
  let ref := name "condition" ⟨5010,5019⟩
  let ret := TypeExpr.mk (.path ⟨[⟨"Fairness",4860,4868⟩],4860,4868⟩ []) ⟨4860,4868⟩
  for op in ["weakly_fair","strongly_fair"] do
    let tail : SExpr := .mk (.call (name op ⟨4870,4883⟩)
      [.mk (some ⟨"changes",4885,4892⟩) (closure 4900),.mk none (closure 4930)]) ⟨4870,4955⟩
    let fn : _root_.Surface.FnItem := ⟨false,.fn,⟨"condition",4840,4849⟩,none,[],ret,
      .mk [] tail ⟨4869,4956⟩,⟨4837,4956⟩,[]⟩
    let b := { seed with callables := seed.callables.insert "condition" (.formula fn true 1) }
    for e in [ref,.mk (.call ref []) ⟨5010,5021⟩] do
      let .ok (_,post) := (Check.fair e .bool 0).run b
        | throw <| IO.userError s!"imported {op} failed with named changes first"
      unless post.cur == 0 && post.patternRoles.size == 2 &&
          [4916,4946].all (fun i => post.patternRoles.get? (none,1,i,i+1) == some (.bool,.binding)) do
        throw <| IO.userError s!"imported {op} lost a closure binding or its declaring unit"
    let .error _ := (Check.fair (.mk (.call ref [.mk none (closure 4930)]) ⟨5010,5021⟩) .bool 0).run b
      | throw <| IO.userError "imported fairness accepted a spurious argument"
  IO.println "Checked imported fairness paths and calls with action and changes closures"
  let b : SBinder := .mk (.mk (.path ⟨[⟨"q",5100,5101⟩],5100,5101⟩) ⟨5100,5101⟩)
    (.type (.mk (.path ⟨[⟨"Bool",5103,5107⟩],5103,5107⟩ []) ⟨5103,5107⟩)) ⟨5100,5107⟩
  let pair : SExpr := .mk (.binary .and (closure 5110)
    (.mk (.unary .not (closure 5140)) ⟨5138,5164⟩)) ⟨5109,5164⟩
  for kind in [(.all : _root_.Surface.Quant),.exists_] do
    let e : SExpr := .mk (.quant kind [b] (.mk [] pair ⟨5108,5165⟩)) ⟨5093,5165⟩
    let .ok (_,z) := (Check.temporal e .bool 0 false none).run seed
      | throw <| IO.userError "quantified conjunction of state predicates failed"
    unless z.patternRoles.size == 2 && (z.body.scopes.map (·.length)) == (seed.body.scopes.map (·.length)) &&
        [5126,5156].all (fun i => z.patternRoles.get? (none,0,i,i+1) == some (.bool,.binding)) do
      throw <| IO.userError "temporal scope leaked or an operand lost its pattern"
  IO.println "Checked both temporal operands and scope exit through a quantified predicate"
  let goal := closure 5250
  let wrap := fun (op : String) (args : List _root_.Surface.Arg) =>
    _root_.Surface.Expr.mk (.call (name op ⟨5230,5240⟩) args) ⟨5230,5275⟩
  let eventually := wrap "eventually" [.mk none goal]
  for op in ["almost_surely","positively_all","positively_exists"] do
    let call := fun args => _root_.Surface.Expr.mk (.call (name op ⟨5200,5217⟩) args) ⟨5200,5276⟩
    let prob := call [.mk none eventually]
    let .ok (.prob,z) := (Check.temporal prob .bool 0 false none).run seed
      | throw <| IO.userError s!"{op} failed to select the inner predicate"
    unless z.patternRoles.size == 1 && z.patternRoles.get? (none,0,5266,5267) == some (.bool,.binding) do
      throw <| IO.userError s!"{op} skipped the selected predicate's match"
    let named := wrap "eventually" [.mk (some ⟨"p",5242,5243⟩) goal]
    let extra := wrap "eventually" [.mk none goal,.mk none goal]
    for (bad,changes,msg) in [
        (prob,some 1,"within(k) does not bound probability properties"),
        (call [],none,"a probability property takes one `eventually(P)` argument"),
        (call [.mk none (wrap "always" [.mk none goal])],none,"a probability property needs `eventually(P)`"),
        (call [.mk none named],none,"eventually(P) takes one state predicate"),
        (call [.mk none extra],none,"eventually(P) takes one state predicate"),
        (call [.mk none (wrap "eventually" [.mk none eventually])],none,
          "probability reachability needs a closed predicate of one state")] do
      let .error diag := (Check.temporal bad .bool 0 false changes).run seed
        | throw <| IO.userError s!"{op} accepted an invalid probability call"
      unless diag.msg == msg do throw <| IO.userError s!"wrong {op} rejection: {diag.msg}"
    let ty := TypeExpr.mk (.path ⟨[⟨"Temporal",5280,5288⟩],5280,5288⟩ []) ⟨5280,5288⟩
    let fn : _root_.Surface.FnItem := ⟨false,.fn,⟨op,5290,5307⟩,none,[],ty,
      .mk [] goal ⟨5248,5275⟩,⟨5248,5307⟩,[]⟩
    let registered := { seed with callables := seed.callables.insert op (.formula fn false 1) }
    let .ok (.state true,post) := (Check.temporal (call []) .bool 0 false none).run registered
      | throw <| IO.userError s!"{op}() did not dispatch to its registered formula"
    unless post.cur == 0 && post.patternRoles.size == 1 &&
        post.patternRoles.get? (none,1,5266,5267) == some (.bool,.binding) do
      throw <| IO.userError s!"{op}() checked the formula in the wrong unit"
  IO.println "Checked probability argument selection and same-name imported formula dispatch"

  -- The formula is source syntax in both runs. Only lowering the fairness
  -- setting visits its closure. The selected match belongs to init in both.
  let stateAt := fun (i : Nat) =>
    TypeExpr.mk (.path ⟨[⟨"Cell",i,i+4⟩],i,i+4⟩ []) ⟨i,i+4⟩
  let bindAt := fun (x : String) (i : Nat) =>
    Pattern.mk (.path ⟨[⟨x,i,i+1⟩],i,i+1⟩) ⟨i,i+1⟩
  let rhs : SExpr := .mk (.match_ (.mk (.bool true) ⟨5340,5344⟩)
    [.mk (bindAt "b" 5347) (name "b" ⟨5352,5353⟩) ⟨5347,5353⟩]) ⟨5334,5355⟩
  let initial : _root_.Surface.FnItem := ⟨false,.action,⟨"start",5307,5312⟩,none,[],stateAt 5316,
    .mk [.let_ (bindAt "y" 5330) none rhs ⟨5326,5356⟩]
      (.mk (.struct ⟨[⟨"Cell",5357,5361⟩],5357,5361⟩ [] [] none) ⟨5357,5363⟩) ⟨5321,5364⟩,
    ⟨5300,5364⟩,[]⟩
  let step : _root_.Surface.FnItem := ⟨false,.action,⟨"step",5368,5372⟩,none,
    [.mk ⟨"s",5373,5374⟩ (stateAt 5376) ⟨5373,5380⟩],stateAt 5385,
    .mk [] (name "s" ⟨5392,5393⟩) ⟨5390,5395⟩,⟨5365,5395⟩,[]⟩
  let fairBody : SExpr := .mk (.call (name "weakly_fair" ⟨4870,4881⟩)
    [.mk none (closureOf "Cell" 4900)]) ⟨4870,4925⟩
  let justice : _root_.Surface.FnItem := ⟨false,.fn,⟨"condition",4840,4849⟩,none,[],ret,
    .mk [] fairBody ⟨4869,4926⟩,⟨4837,4926⟩,[]⟩
  for enabled in [false,true] do
    let entries : List _root_.Surface.ModelEntry :=
      [.set ⟨"init",4970,4974⟩ (name "start" ⟨4977,4982⟩) ⟨4970,4983⟩,
       .set ⟨"next",4984,4988⟩ (name "step" ⟨4991,4995⟩) ⟨4984,4996⟩] ++
      (if enabled then [.set ⟨"fairness",4999,5007⟩ ref ⟨4999,5020⟩] else [])
    let graph : Graph := ⟨"main.spock","",["M"],[("M",none)],
      [⟨"main.spock",none,⟨[.struct ⟨⟨"Cell",4805,4809⟩,[],[],[],⟨4798,4812⟩⟩,
        .fn justice,.model ⟨⟨"M",4965,4966⟩,none,entries,⟨4959,5022⟩⟩,
        .fn initial,.fn step]⟩⟩]⟩
    let st ← IO.ofExcept ((Check.checkModel graph "M" true).mapError fun d => d.msg)
    let roots ← IO.ofExcept ((BodyLimits.roots st).mapError fun d => d.detail)
    let .ok () := BodyLimits.scan st
      | throw <| IO.userError "the match-let failed the body scanner"
    let src ← IO.ofExcept ((BodyHistory.resolve graph "M").mapError fun d => d.msg)
    let .ok ([],declared) := BodyHistory.declarations.run src
      | throw <| IO.userError "match job declarations failed"
    let .ok (direct,before) := (BodyHistory.ordinary (List.range declared.units.size)).run declared
      | throw <| IO.userError "match job callable checks failed"
    let .ok ([],defined) := (BodyHistory.queue checkDepth).run before
      | throw <| IO.userError "unexpected instance in match job"
    let .ok (_,lowered) := (Check.inUnit 0 (Check.lowerModel false)).run defined
      | throw <| IO.userError "match job model lowering failed"
    let blocks := (direct.filterMap BodyHistory.blockAt).map (·.key)
    unless blocks == ["start","step"] && defined.patternRoles.get? (none,0,4916,4917) == none &&
        defined.patternRoles.get? (none,0,5347,5348) == some (.bool,.binding) &&
        lowered.patternRoles.get? (none,0,4916,4917) == st.patternRoles.get? (none,0,4916,4917) do
      throw <| IO.userError "fairness observation crossed the wrong checker interval"
    unless roots.initial.key == "start" &&
        st.patternRoles.get? (none,0,5347,5348) == some (.bool,.binding) &&
        st.patternRoles.get? (none,0,4916,4917) == (if enabled then some (roots.state,.binding) else none) do
      throw <| IO.userError "named fairness did not separate formula and selected match visits"
  IO.println "Checked selected match job and unrelated named fairness binding during lowering"

  let imported : _root_.Surface.FnItem := { justice with
    body := .mk [] (.mk (.call (name "weakly_fair" ⟨4870,4881⟩)
      [.mk none (closure 4900)]) ⟨4870,4925⟩) ⟨4869,4926⟩ }
  let lower := fun (value : SExpr) =>
    let entries : List _root_.Surface.ModelEntry :=
      [.set ⟨"init",4970,4974⟩ (name "start" ⟨4977,4982⟩) ⟨4970,4983⟩,
       .set ⟨"next",4984,4988⟩ (name "step" ⟨4991,4995⟩) ⟨4984,4996⟩,
       .set ⟨"properties",5400,5410⟩ value ⟨5400,5450⟩]
    let calls := (seed.callables.insert "start" (.action [] .bool)).insert "step" (.action [.bool] .bool)
    (Check.lowerModel false).run { seed with
      model := { seed.model with entries }
      callables := calls.insert "condition" (.formula imported true 1) }
  let prob := wrap "almost_surely" [.mk none eventually]
  let .ok (info,z) := lower (.mk (.seq [ref,prob]) ⟨5413,5449⟩)
    | throw <| IO.userError "mixed named and inline properties failed"
  unless info.properties == ["condition","property 2"] && z.cur == seed.cur &&
      z.patternRoles.get? (none,1,4916,4917) == some (.bool,.binding) &&
      z.patternRoles.get? (none,0,5266,5267) == some (.bool,.binding) do
    throw <| IO.userError "property lowering lost order, caller unit or closure writes"
  let .error bad := lower (wrap "always" [.mk none prob])
    | throw <| IO.userError "nested probability property accepted"
  unless bad.msg == "a probability assertion must be the whole property" do
    throw <| IO.userError s!"unexpected nested probability diagnostic: {bad.msg}"
  IO.println "Checked inline and imported property visits and rejection of nested probability"

  let fairAt := fun (i : Nat) => _root_.Surface.Expr.mk (.call
    (name "weakly_fair" ⟨i-13,i-2⟩) [.mk none (closure i)]) ⟨i-13,i+25⟩
  let fairness := _root_.Surface.ModelEntry.set ⟨"fairness",5520,5528⟩
    (.mk (.seq [fairAt 5550,fairAt 5600]) ⟨5535,5626⟩) ⟨5520,5627⟩
  let spec : _root_.Surface.SpecItem := ⟨⟨"Top",5470,5473⟩,
    [.set ⟨"init",5480,5484⟩ (name "start" ⟨5487,5492⟩) ⟨5480,5493⟩,
     .set ⟨"next",5495,5499⟩ (name "step" ⟨5502,5506⟩) ⟨5495,5507⟩,fairness],⟨5465,5630⟩⟩
  let r : _root_.Surface.Refinement := ⟨⟨[⟨"Top",5640,5643⟩],5640,5643⟩,
    ⟨[⟨"view",5648,5652⟩],5648,5652⟩,⟨5632,5653⟩⟩
  let calls := (seed.callables.insert "start" (.action [] .bool)).insert "step" (.action [.bool] .bool)
  let refineAt := fun item => (Check.refinement r .bool).run { seed with
    callables := calls.insert "view" (.fn [.bool] .bool)
    specs := seed.specs.insert "Top" (item,1) }
  let .ok ((props,label),high) := refineAt spec
    | throw <| IO.userError "registered specification refinement failed"
  unless props == [label ++ ": initial states",label ++ ": fairness 1",label ++ ": fairness 2"] &&
      high.cur == seed.cur && high.patternRoles.size == 2 &&
      [5566,5616].all (fun i => high.patternRoles.get? (none,1,i,i+1) == some (.bool,.binding)) do
    throw <| IO.userError "refinement lost the fairness count, declaring unit or caller"
  let .error diag := refineAt { spec with entries := spec.entries ++ [fairness] }
    | throw <| IO.userError "repeated spec fairness setting accepted"
  unless diag.msg == "fairness is set twice" do
    throw <| IO.userError s!"unexpected duplicate spec setting diagnostic: {diag.msg}"
  IO.println "Checked registered spec selection and counted fairness in the spec unit"

  let calls := (calls.insert "top::start" (.action [] .bool)).insert "top::step" (.action [.bool] .bool)
  let modelEntries : List _root_.Surface.ModelEntry :=
    [.set ⟨"init",5700,5704⟩ (name "start" ⟨5707,5712⟩) ⟨5700,5713⟩,
     .set ⟨"next",5714,5718⟩ (name "step" ⟨5721,5725⟩) ⟨5714,5726⟩,
     .set ⟨"expect",5730,5736⟩ (name "property" ⟨5739,5747⟩) ⟨5730,5748⟩]
  let runModel := fun refs record =>
    (Check.lowerModel false).run { seed with
      units := #[default,{ (default : Check.SrcUnit) with pre := "top::" }]
      model := { seed.model with entries := modelEntries ++ [.refines refs ⟨5632,5653⟩] }
      record
      callables := calls.insert "view" (.fn [.bool] .bool)
      specs := seed.specs.insert "Top" (spec,1) }
  for record in [true,false] do
    let .ok (out,post) := runModel [r] record
      | throw <| IO.userError "refinement failed before the property expectation"
    unless post.expect == "property" && out.properties == props && out.stepProperties == [label] &&
        post.cur == 0 && post.refined.size == (if record then 1 else 0) do
      throw <| IO.userError "registration changed the caller or lost the refinement properties"
    if record then
      let some saved := post.refined[0]? | throw <| IO.userError "missing refinement"
      unless saved.unit == 1 && saved.init == "top::start" && saved.next == "top::step" &&
          saved.map == "view" && saved.state == .bool &&
          [5566,5616].all (fun i => post.patternRoles.get? (none,1,i,i+1) == some (.bool,.binding)) do
        throw <| IO.userError "registered behavior, map or fairness closure checked in the wrong unit"
  let .error missing := runModel [] true
    | throw <| IO.userError "property expectation accepted without its refinement"
  unless missing.msg == "the model has no properties" do
    throw <| IO.userError s!"unexpected property expectation diagnostic: {missing.msg}"
  IO.println "Checked refinement registration across units and expectation after the model suffix"

  let fromSpec := fun extras =>
    (Check.lowerModel false).run { seed with
      units := #[default,{ (default : Check.SrcUnit) with pre := "top::" }]
      model := { seed.model with entries := .spec r.spec r.span :: extras }
      callables := calls
      specs := seed.specs.insert "Top" (spec,1) }
  let .ok (_,chosen) := fromSpec []
    | throw <| IO.userError "imported behavior did not reach its fairness clauses"
  unless chosen.cur == 0 && chosen.stateTy == some .bool &&
      chosen.resAt.get? (1,5487,5492) == some (.fn "top::start") &&
      chosen.resAt.get? (1,5502,5506) == some (.fn "top::step") &&
      [5566,5616].all (fun i => chosen.patternRoles.get? (none,1,i,i+1) == some (.bool,.binding)) do
    throw <| IO.userError "imported actions and fairness must share their declaration unit"
  let [initEntry,nextEntry,_] := modelEntries | throw <| IO.userError "missing behavior fixture"
  for (key,entry) in [("init",initEntry),("next",nextEntry),("fairness",fairness)] do
    let .error conflict := fromSpec [entry]
      | throw <| IO.userError s!"setting {key} overrode a selected spec"
    unless conflict.msg == s!"the model's spec, Top, gives its {key}" do
      throw <| IO.userError s!"unexpected spec conflict: {conflict.msg}"
  let assumptions := _root_.Surface.ModelEntry.set ⟨"assumptions",5790,5801⟩
    (name "assume" ⟨5804,5810⟩) ⟨5790,5811⟩
  let .ok (noState,out) := (Check.lowerModel false).run { seed with
      model := { seed.model with entries := [assumptions] }
      callables := seed.callables.insert "assume" (.fn [] .bool) }
    | throw <| IO.userError "assumptions-only model failed to allocate the empty state"
  unless noState.assumptions == ["assume"] && out.types.size == seed.types.size + 1 &&
      out.stateTy == some (.def_ seed.types.size) && out.patternRoles.isEmpty do
    throw <| IO.userError "stateless behavior lost its synthetic type or recorded a pattern"
  IO.println "Checked imported behavior ownership, conflicting settings and stateless allocation"

  let setting := fun (key target : String) (i : Nat) =>
    _root_.Surface.ModelEntry.set ⟨key,i,i+key.length⟩
      (name target ⟨i+20,i+20+target.length⟩) ⟨i,i+29⟩
  let checks := [initEntry,nextEntry,assumptions,
    setting "hidden" "hide" 5840,setting "inputs" "send" 5870,
    setting "environment" "hide" 5900,setting "log" "line" 5930,
    setting "invariants" "valid" 5960,setting "inductive" "valid" 5990,
    setting "constraints" "valid" 6020,setting "step_properties" "pair" 6050,
    setting "view" "valid" 6080,setting "terminal" "valid" 6110,
    _root_.Surface.ModelEntry.set ⟨"properties",6140,6150⟩ prob ⟨6140,6170⟩]
  let steps := (calls.insert "hide" (.action [.bool] .bool)).insert "send" (.action [.bool] .bool)
  let funcs := (steps.insert "line" (.action [.bool,.int] .bool)).insert "assume" (.fn [] .bool)
  let visit := fun key => (Check.lowerModel false).run { seed with
    model := { seed.model with entries := checks ++ [setting "step_constraints" key 6170] }
    stepped := seed.stepped.insert "step" ["hide","send"]
    callables := (funcs.insert "valid" (.fn [.bool] .bool)).insert "pair" (.fn [.bool,.bool] .bool)
    patternRoles := seed.patternRoles.insert (none,0,5347,5348) (.bool,.binding) }
  let .ok (result,z) := visit "pair"
    | throw <| IO.userError "model settings did not reach the inline probability property"
  unless result.invariants == ["valid"] && result.inductive_ == ["valid"] &&
      result.stepProperties == ["pair"] && result.properties == ["property 1"] &&
      z.resAt.get? (0,6190,6194) == some (.fn "pair") &&
      [5347,5266].all (fun i => z.patternRoles.get? (none,0,i,i+1) == some (.bool,.binding)) do
    throw <| IO.userError "model validation lost predicate results or a pattern observation"
  let .error wrong := visit "valid" | throw <| IO.userError "one-state step constraint accepted"
  unless wrong.msg == "valid must be fn(self, next: State) -> Bool to be one of the step_constraints" do
    throw <| IO.userError s!"unexpected step constraint diagnostic: {wrong.msg}"
  IO.println "Checked model setting visits, predicate arities and survival through property lowering"

  -- Hold every expression span fixed. Move only the pattern inside
  -- the range bound onto the selected initializer's binding.
  for collision in [false,true] do
    let i := if collision then 5347 else 6241
    let lo : SExpr := .mk (.match_ (.mk (.bool true) ⟨6234,6238⟩)
      [.mk (bindAt "x" i) (.mk (.int 0) ⟨6246,6247⟩) ⟨6241,6247⟩]) ⟨6228,6249⟩
    let bound := TypeExpr.mk (.range lo (.mk (.int 1) ⟨6252,6253⟩) true) ⟨6228,6253⟩
    let aliasItem := _root_.Surface.Item.type ⟨⟨"Limit",6220,6225⟩,[],.alias bound,⟨6215,6254⟩⟩
    let fn : _root_.Surface.FnItem := ⟨false,.fn,⟨"test",6210,6214⟩,none,
      [.mk ⟨"p",6224,6225⟩ bound ⟨6224,6253⟩],stateAt 6258,
      .mk [] (.mk (.struct ⟨[⟨"Cell",6265,6269⟩],6265,6269⟩ [] [] none) ⟨6265,6271⟩)
        ⟨6263,6273⟩,⟨6207,6273⟩,[]⟩
    for header in [aliasItem,.fn fn] do
      match BodyLimits.Occurrence.check [⟨[.fn initial,header]⟩] 0 with
      | .ok () => if collision then throw <| IO.userError "header reused the match-let binding site"
      | .error (.alias 0 (.pattern,5347,5348)) =>
        unless collision do throw <| IO.userError "disjoint header lost its pattern budget"
      | _ => throw <| IO.userError "unexpected declaration occurrence diagnostic"
  IO.println "Checked pattern disjointness across range declarations, signatures and a match-let"
  -- A constant RHS writes during setup. In the colliding variant
  -- only the binder moves. The initializer still has the same spans.
  for collision in [false,true] do
    let i := if collision then 5347 else 6317
    let val : SExpr := .mk (.match_ (.mk (.bool true) ⟨6310,6314⟩)
      [.mk (bindAt "x" i) (name "x" ⟨6322,6323⟩) ⟨6317,6323⟩]) ⟨6304,6325⟩
    let ty := TypeExpr.mk (.path ⟨[⟨"Bool",6297,6301⟩],6297,6301⟩ []) ⟨6297,6301⟩
    let entries : List _root_.Surface.ModelEntry :=
      [.set ⟨"init",4967,4971⟩ (name "start" ⟨4974,4979⟩) ⟨4967,4980⟩,
       .set ⟨"next",4984,4988⟩ (name "step" ⟨4991,4995⟩) ⟨4984,4996⟩]
    let graph : Graph := ⟨"main.spock","",["M"],[("M",none)],
      [⟨"main.spock",none,⟨[.struct ⟨⟨"Cell",4805,4809⟩,[],[],[],⟨4798,4812⟩⟩,
        .model ⟨⟨"M",4965,4966⟩,none,entries,⟨4959,5022⟩⟩,
        .const ⟨⟨"K",6294,6295⟩,ty,some val,⟨6288,6326⟩⟩,.fn initial,.fn step]⟩⟩]⟩
    let src ← IO.ofExcept ((BodyHistory.resolve graph "M").mapError fun d => d.msg)
    let .ok ([],declared) := BodyHistory.declarations.run src
      | throw <| IO.userError "constant match failed declaration setup"
    unless declared.patternRoles.get? (none,0,i,i+1) == some (.bool,.binding) &&
        (declared.patternRoles.get? (none,0,5347,5348)).isSome == collision do
      throw <| IO.userError "constant match wrote the wrong pattern slot"
    let st ← IO.ofExcept ((Check.checkModel graph "M" true).mapError fun d => d.msg)
    match BodyLimits.checkSpans st with
    | .ok () =>
      if collision then throw <| IO.userError "constant match reused a selected pattern site"
      let _ ← IO.ofExcept ((BodyLimits.roots st).mapError fun d => d.detail)
      unless st.patternRoles.get? (none,0,5347,5348) == some (.bool,.binding) do
        throw <| IO.userError "selected match did not bind after constant setup"
    | .error (.alias 0 (.pattern,5347,5348)) =>
      unless collision do throw <| IO.userError "disjoint constant blocked selection"
    | _ => throw <| IO.userError "unexpected constant occurrence diagnostic"
  IO.println "Checked declaration writes before the selected match-let and rejected a shared pattern slot"
  let rangeAt := fun (i : Nat) =>
    let lo : SExpr := .mk (.match_ (.mk (.bool true) ⟨i+6,i+10⟩)
      [.mk (bindAt "x" (i+13)) (.mk (.int 0) ⟨i+18,i+19⟩) ⟨i+13,i+19⟩]) ⟨i,i+21⟩
    TypeExpr.mk (.range lo (.mk (.int 1) ⟨i+24,i+25⟩) true) ⟨i,i+25⟩
  let typeItems : List _root_.Surface.Item := [
    .struct ⟨⟨"Box",6400,6403⟩,[],[⟨⟨"value",6404,6409⟩,rangeAt 6412,6404,6437⟩],[],6393,6439⟩,
    .type ⟨⟨"Choice",6446,6452⟩,[],.variant [
      ⟨⟨"Empty",6455,6460⟩,.none,6455,6460⟩,
      ⟨⟨"One",6463,6466⟩,.positional [rangeAt 6467],6463,6493⟩,
      ⟨⟨"Two",6496,6499⟩,.named [⟨⟨"v",6502,6503⟩,rangeAt 6505,6502,6530⟩],6496,6532⟩],
      6441,6533⟩,
    .type ⟨⟨"Limit",6540,6545⟩,[],.alias (rangeAt 6548),6535,6574⟩]
  let typesIn : Check.St :=
    { units := #[{ (default : Check.SrcUnit) with file := ⟨typeItems⟩ }]
      model := default, record := true }
  let .ok ((),reserved) := Check.declareTypes.run typesIn
    | throw <| IO.userError "type reservations failed"
  let .ok ((),defined) := Check.defineTypes.run reserved
    | throw <| IO.userError "field, payload or alias type failed"
  unless reserved.patternRoles.isEmpty && defined.patternRoles.size == 4 &&
      (defined.patternRoles.get? (none,0,5347,5348)).isNone do
    throw <| IO.userError "range patterns escaped the type-definition interval"
  for i in [6412,6467,6505,6548] do
    unless defined.patternRoles.get? (none,0,i+13,i+14) == some (.bool,.binding) do
      throw <| IO.userError s!"missing pattern in the range at {i}"
  IO.println "Checked range pattern visits in fields, payloads and aliases during type definition"
  let method : _root_.Surface.FnItem := ⟨false,.fn,⟨"pick",6590,6594⟩,none,
    [.mk ⟨"p",6595,6596⟩ (rangeAt 6600) ⟨6595,6625⟩],rangeAt 6630,
    .mk [] rhs ⟨5332,5356⟩,⟨6587,6660⟩,[]⟩
  let callIn : Check.St :=
    { units := #[{ (default : Check.SrcUnit) with file := ⟨[.fn method,.fn justice]⟩ }]
      model := default, record := true }
  let .ok ((),registered) := Check.declareCallables.run callIn
    | throw <| IO.userError "signature range checks failed"
  let some (.fn [.range ..] (.range ..)) := registered.callables.get? "pick"
    | throw <| IO.userError "range parameter or result missing from signature"
  let some (.formula _ true 0) := registered.callables.get? "condition"
    | throw <| IO.userError "fairness formula missing from registration"
  unless registered.patternRoles.size == 2 &&
      registered.patternRoles.get? (none,0,6613,6614) == some (.bool,.binding) &&
      registered.patternRoles.get? (none,0,6643,6644) == some (.bool,.binding) &&
      (registered.patternRoles.get? (none,0,5347,5348)).isNone &&
      (registered.patternRoles.get? (none,0,4916,4917)).isNone do
    throw <| IO.userError "registration confused signature and body patterns"
  IO.println "Checked callable signature range visits before body and formula bindings"

#eval show IO Unit from do
  let s : Span := ⟨2111,2115⟩
  let p := Pattern.mk (.path ⟨[⟨"None",s⟩],s⟩) s
  let q := Pattern.mk (.path ⟨[⟨"other",⟨2116,2121⟩⟩],⟨2116,2121⟩⟩) ⟨2116,2121⟩
  for mono in [false,true] do
    let start : Check.St :=
      { units := #[default], model := default, record := true, within := some "test", inMono := mono }
    for ctor in [true,false] do
      let ty := fun (isCtor : Bool) => if isCtor then Check.Ty.option .bool else .bool
      let .ok (first,mid) := (Check.patternAt 9 p (ty ctor) none).run start
        | throw <| IO.userError "initial None probe failed"
      let .ok (_,v) := (Check.exprAt 8 (.mk (.bool false) ⟨2122,2127⟩) (some .bool)).run mid
        | throw <| IO.userError "intervening Boolean failed"
      let .ok (.bind,a) := (Check.patternAt 9 q .int none).run v
        | throw <| IO.userError "other pattern failed"
      let .ok (last,z) := (Check.patternAt 9 p (ty (!ctor)) none).run a
        | throw <| IO.userError "repeated None probe failed"
      match ctor,first,last with
      | true,.ctor 0 [],.bind | false,.bind,.ctor 0 [] => pure ()
      | _,_,_ => throw <| IO.userError "probes did not exchange binding and constructor roles"
      let cx := Cx.forCall z 0 "test" "test"
      unless (BodyLimits.replayPattern cx 9 (ty ctor) p).isNone &&
          BodyLimits.replayPattern cx 9 (ty (!ctor)) p == some s do
        throw <| IO.userError "repeated probe hid the original role"
  IO.println "Checked first binding and constructor observations across intervening writes and reversed probes"

#eval show IO Unit from do
  let outer : Span := ⟨2130,2141⟩
  let path : _root_.Surface.Path := ⟨[⟨"A",⟨2130,2131⟩⟩],⟨2130,2131⟩⟩
  let x : Ident := ⟨"x",⟨2133,2134⟩⟩
  let y : Ident := ⟨"y",⟨2136,2137⟩⟩
  let q := Pattern.mk (.path ⟨[x],x.span⟩) x.span
  let r := Pattern.mk (.path ⟨[y],y.span⟩) y.span
  let t := Check.Ty.def_ 0
  for mono in [false,true] do
    let start : Check.St :=
      { units := #[default], model := default, record := true, within := some "test", inMono := mono
        types := #[⟨"Pair",.variant [⟨"A",[⟨"x",.bool⟩,⟨"y",.int⟩]⟩,⟨"B",[]⟩]⟩] }
    let collision := Pattern.mk (.positional path [q,r]) x.span
    let .ok (.ctor 0 _,aliased) := (Check.patternAt 9 collision t none).run start
      | throw <| IO.userError "payload with a shared observation span failed to check"
    let cx := Cx.forCall aliased 0 "test" "test"
    unless (BodyLimits.replayPattern cx 9 .bool q).isNone &&
        BodyLimits.replayPattern cx 9 t collision == some x.span do
      throw <| IO.userError "the parent replaced its earlier child observation"
    let dup : Ident := ⟨"y",⟨2138,2139⟩⟩
    let repeated := Pattern.mk (.named path [(y,none),(dup,some q)] true) outer
    let .error diag := (Check.patternAt 9 repeated t none).run start
      | throw <| IO.userError "duplicate named field was accepted"
    unless diag.span == dup.span && diag.msg == "field y is matched twice" do
      throw <| IO.userError "duplicate named field failed at the wrong site"
    for (p,first) in [(Pattern.mk (.positional path [q,r]) outer,x.span),
        (Pattern.mk (.named path [(y,none),(x,some q)] false) outer,y.span)] do
      let .ok (.ctor 0 _,z) := (Check.patternAt 9 p t none).run start
        | throw <| IO.userError "payload pattern failed"
      let replay := fun st => BodyLimits.replayPattern (Cx.forCall st 0 "test" "test") 9 t p
      unless (replay z).isNone do throw <| IO.userError "intact payload did not replay"
      let keyAt := fun (s : Span) => (if mono then some "test" else none,0,s.lo,s.hi)
      let neither := (z.patternRoles.erase (keyAt x.span)).erase (keyAt y.span)
      unless replay { z with patternRoles := neither } == some first do
        throw <| IO.userError "payload replay lost source order"
      for child in [x.span,y.span] do
        let missing := { z with patternRoles := z.patternRoles.erase (keyAt child) }
        unless replay missing == some child do
          throw <| IO.userError "parent role concealed missing nested observation"
  IO.println "Checked positional, explicit and shorthand children with the parent observation intact"
  IO.println "Checked first missing payload in source order and duplicate named fields"
  IO.println "Checked child-first recording when an enclosing constructor reuses its span"

#eval show IO Unit from do
  let first : Span := ⟨2241,2242⟩
  let mid : Span := ⟨2245,2246⟩
  let last : Span := ⟨2249,2250⟩
  let binder := fun (x : String) (s : Span) => Pattern.mk (.path ⟨[⟨x,s⟩],s⟩) s
  let group := fun (s : Span) => Pattern.mk (.tuple [
    binder "x" first, .mk .wild mid, binder "y" s, .mk .wild mid, binder "z" last]) ⟨2240,2251⟩
  let t := Check.Ty.tuple [.bool,.int,.int,.bool,.bool]
  for mono in [false,true] do
    let start : Check.St :=
      { units := #[default], model := default, record := true, within := some "test", inMono := mono }
    let .ok (.tuple [.bind,.wild,.bind,.wild,.bind],z) :=
        (Check.patternAt 10 (group mid) t none).run start
      | throw <| IO.userError "nested sibling checks failed"
    let replay := fun st s => BodyLimits.replayPattern (Cx.forCall st 0 "test" "test") 10 t (group s)
    unless (replay z mid).isNone do throw <| IO.userError "wildcard wrote a role"
    let key := (if mono then some "test" else none,0,mid.lo,mid.hi)
    unless replay { z with patternRoles := z.patternRoles.erase key } mid == some mid do
      throw <| IO.userError "middle binding was not replayed"
    let .ok (_,bad) := (Check.patternAt 10 (group first) t none).run start
      | throw <| IO.userError "colliding paths failed before replay"
    unless replay bad first == some first do
      throw <| IO.userError "later binder replaced an earlier sibling type"
  IO.println "Checked middle binder between sibling probes, shared wildcard spans and colliding path writes"

#eval show IO Unit from do
  let st : Check.St := { units := #[default], model := default }
  let cx := Cx.forCall st 0 "test" "test"
  let parent : _root_.Surface.Path := ⟨[⟨"A",⟨2260,2261⟩⟩],⟨2260,2261⟩⟩
  let field : Ident := ⟨"arg",⟨2262,2265⟩⟩
  let item : Check.Field := ⟨"arg",.option .bool⟩
  for key in ["local","None"] do
    let id : Ident := ⟨key,⟨2269,2274⟩⟩
    let path : _root_.Surface.Path := ⟨[id],⟨2268,2275⟩⟩
    let q := Pattern.mk (.path path) ⟨2267,2276⟩
    for p in [Pattern.mk (.positional parent [q]) ⟨2260,2277⟩,
        Pattern.mk (.named parent [(field,some q)] false) ⟨2260,2277⟩] do
      match key,cx.lookupCtor item.ty path,patBinds "A" [cx.patternField item] 1 p with
      | "local",none,some (.ok [(0,"local")]) => pure ()
      | "None",some (0,"None",[]),some (.error "translator: nested constructor pattern") => pure ()
      | _,_,_ => throw <| IO.userError "flat probe disagreed with original singleton path"
  IO.println "Checked flat binding and constructor rejection with distinct identifier, path and pattern spans"

#eval show IO Unit from do
  let st : Check.St := { units := #[default], model := default }
  let cx := Cx.forCall st 0 "test" "test"
  let fs : List Check.Field := [⟨"a",.bool⟩,⟨"b",.int⟩,⟨"c",.int⟩]
  let parent : _root_.Surface.Path := ⟨[⟨"A",⟨2280,2281⟩⟩],⟨2280,2281⟩⟩
  let span : Span := ⟨2280,2300⟩
  let x : Ident := ⟨"x",⟨2297,2298⟩⟩
  let y : Ident := ⟨"c",⟨2283,2284⟩⟩
  let bind := fun (v : Ident) => Pattern.mk (.path ⟨[v],v.span⟩) v.span
  let wild := Pattern.mk .wild ⟨2291,2292⟩
  let pick := fun k => patBinds "A" (fs.map cx.patternField) 1 (.mk k span)
  let named := fun key => pick (.named parent [(y,none),(⟨key,⟨2288,2289⟩⟩,some wild),
    (⟨"a",⟨2294,2295⟩⟩,some (bind x))] false)
  let some (.ok [(0,"c"),(2,"x")]) := pick (.positional parent [bind y,wild,bind x])
    | throw <| IO.userError "positional wildcard shifted a binding"
  let some (.ok [(2,"c"),(0,"x")]) := named "b"
    | throw <| IO.userError "named bindings were sorted by declaration index"
  let some (.error _) := named "absent"
    | throw <| IO.userError "missing wildcard field silently disappeared"
  IO.println "Checked source-ordered payload writes across wildcards, reordering and a missing named field"

#eval show IO Unit from do
  let path : _root_.Surface.Path := ⟨[⟨"B",⟨2302,2303⟩⟩],⟨2302,2303⟩⟩
  let f : Ident := ⟨"flag",⟨2305,2309⟩⟩
  let p := Pattern.mk (.named path [(f,none)] false) ⟨2302,2310⟩
  let t := Check.Ty.def_ 0
  let tags := fun ty => Check.DefKind.variant [⟨"A",[]⟩,⟨"B",[⟨"flag",ty⟩]⟩]
  let start : Check.St :=
    { units := #[default], model := default, record := true, within := some "test"
      types := #[⟨"Pair",tags .bool⟩], typeUnits := #[0] }
  let .ok (.ctor 1 [.bind],z) := (Check.patternAt 9 p t none).run start
    | throw <| IO.userError "nonzero constructor payload check failed"
  let grown := fun ty => Cx.forCall { z with
    types := #[⟨"Pair",tags ty⟩,⟨"Other",.variant [⟨"C",[]⟩]⟩], typeUnits := #[0,0]
    ctors := z.ctors.insert "C" [(1,0)] } 0 "test" "test"
  let some (1,"B",[⟨"flag",.bool⟩]) := (grown .bool).lookupCtor t path
    | throw <| IO.userError "registry growth changed the selected payload"
  unless (BodyLimits.replayPattern (grown .bool) 9 t p).isNone &&
      BodyLimits.replayPattern (grown .int) 9 t p == some f.span do
    throw <| IO.userError "replay did not distinguish a changed shorthand field type"
  IO.println "Checked retained payload rows through registry growth and rejected a changed field type"
  let child := Pattern.mk (.path ⟨[f],f.span⟩) f.span
  let full := Pattern.mk (.named path [(f,some child)] false) p.sp
  let walk := fun depth q => (BodyLimits.Occurrence.visit depth (.pat q)).run []
  let some ((),[(.pattern,2305,2309),(.pattern,2302,2310)]) := walk 1 p
    | throw <| IO.userError "shorthand lost the direct child charge at minimum depth"
  unless (walk 1 full).isNone && walk 2 full == walk 1 p && walk 2 p == walk 1 p do
    throw <| IO.userError "explicit named child did not consume exactly one extra visit"
  for depth in [4,5] do
    unless (BodyLimits.replayPattern (grown .bool) depth t p).isNone &&
        BodyLimits.replayPattern (grown .int) depth t p == some f.span do
      throw <| IO.userError "shorthand replay changed at the occurrence boundary"
  IO.println "Checked minimum-depth shorthand roles, explicit child exhaustion and replay on both depths"

#eval show IO Unit from do
  let pos : Span := ⟨2312,2324⟩
  let tag : Ident := ⟨"Quiet",⟨2318,2323⟩⟩
  let owner : Ident := ⟨"Mode",⟨2312,2316⟩⟩
  let t := Check.Ty.def_ 0
  let seed : Check.St :=
    { units := #[default], model := default, record := true, within := some "test" }
  let tags : List Check.Ctor := [⟨"Loud",[]⟩,⟨"Quiet",[]⟩]
  let start := { seed with types := #[⟨"Mode",.variant tags⟩], typeUnits := #[0]
                           names := seed.names.insert "Mode" (.def_ 0) }
  for segments in [[tag],[owner,tag]] do
    let p := Pattern.mk (.path ⟨segments,pos⟩) pos
    let .ok (.ctor 1 [],z) := (Check.patternAt 16 p t none).run start
      | throw <| IO.userError "constructor path missed the second tag"
    let scan := fun st => BodyLimits.replayPattern (Cx.forCall st 0 "test" "test") 16 t p
    unless (scan z).isNone && scan {z with types := #[⟨"Mode",.variant tags.reverse⟩]} == some pos do
      throw <| IO.userError "constructor path ignored the recorded index"
  let q := Pattern.mk (.path ⟨[⟨"local",pos⟩],pos⟩) pos
  let .ok (.bind,z) := (Check.patternAt 16 q t none).run start
    | throw <| IO.userError "short non-tag did not bind"
  unless (BodyLimits.replayPattern (Cx.forCall z 0 "test" "test") 16 t q).isNone do
    throw <| IO.userError "short binding failed replay"
  IO.println "Checked qualified and short constructor paths, a short binder and a changed declaration index"

#eval show IO Unit from do
  let t := Check.Ty.def_ 0
  let left : Ident := ⟨"A",⟨2326,2327⟩⟩
  let right : Ident := ⟨"B",⟨2336,2337⟩⟩
  let inner : Span := ⟨2340,2341⟩
  let bind := fun (sp : Span) => Pattern.mk (.path ⟨[⟨"x",sp⟩],sp⟩) sp
  let a := Pattern.mk (.positional ⟨[left],left.span⟩
    [bind ⟨2328,2329⟩,.mk .wild ⟨2330,2331⟩]) ⟨2326,2332⟩
  let b := Pattern.mk (.positional ⟨[right],right.span⟩
    [.mk .wild ⟨2338,2339⟩,bind inner]) ⟨2336,2342⟩
  let p := Pattern.mk (.or [a,.mk (.or [b]) ⟨2335,2343⟩]) ⟨2326,2343⟩
  let fields : List Check.Field := [⟨"0",.bool⟩,⟨"1",.bool⟩]
  for mono in [false,true] do
    let start : Check.St :=
      { units := #[default], model := default, record := true, within := some "test", inMono := mono
        types := #[⟨"Pair",.variant [⟨"A",fields⟩,⟨"B",fields⟩]⟩] }
    let .ok (_,z) := (Check.patternAt 10 p t none).run start
      | throw <| IO.userError "nested alternative rejected"
    let scan := fun st => BodyLimits.replayPattern (Cx.forCall st 0 "test" "test") 4 t p
    let cx := Cx.forCall z 0 "test" "test"
    let some (.ok [(1,"x")]) := patBinds "B" (fields.map cx.patternField) 3 p
      | throw <| IO.userError "later alternative did not select the second field"
    let some (.error _) := patBinds "B" (fields.map cx.patternField) 2 p
      | throw <| IO.userError "nested dispatch skipped a level"
    let key := (if mono then some "test" else none,0,inner.lo,inner.hi)
    unless (scan z).isNone && scan {z with patternRoles := z.patternRoles.erase key} == some inner do
      throw <| IO.userError "temporary scope hid the missing nested observation"
  IO.println "Checked nested alternative replay, depth and the temporary binder observation in both modes"

private def audited : List Lean.Name := [
  ``BodyLimits.scanRoom, ``dispatch, ``rootLookup, ``start, ``site, ``actionStart, ``valueStart, ``predicateArity,
  ``actionBlock, ``predicateBlock, ``InputFor.occurrence, ``InputFor.tables, ``casesOfInput,
  ``BodyHistory.Pass.modesAt, ``BodyStmt.headEffect, ``checkedModes, ``noStaticSuffix,
  ``BodyStmt.valueBindings, ``BodyStmt.actionLets, ``BodyStmt.guardCases, ``BodyStmt.remainder,
  ``BodyExpr.parsedMagnitude, ``BodyStmt.rhsNumericRead, ``BodyStmt.rhsLeafReady,
  ``BodyStmt.RhsLeaf.notSet, ``BodyStmt.markedLeaf, ``BodyStmt.StmtPath.noRecs,
  ``BodyStmt.RhsLeaf.allowed, ``BodyStmt.Want.inner, ``BodyStmt.Want.expected,
  ``BodyStmt.Want.beforeExpected, ``BodyStmt.Want.leaf, ``BodyStmt.Want.origin,
  ``BodyStmt.Want.Outside.exclude,
  ``BodyStmt.rhsEmpty,
  ``BodyStmt.tupleScan, ``BodyStmt.rhsTuple, ``BodyStmt.rhsRaw,
  ``BodyStmt.literalVisits, ``BodyStmt.listFrame, ``BodyStmt.listTerms, ``BodyStmt.rhsList,
  ``BodyStmt.StmtPath.entryFresh, ``BodyStmt.EntrySpace.extend, ``BodyStmt.rowTerms, ``BodyStmt.rhsMap,
  ``BodyStmt.rhsRange,
  ``BodyStmt.checkedRhsForm,
  ``BodyStmt.rhsNot,
  ``BodyStmt.rhsMinus,
  ``BodyStmt.operandScan, ``BodyStmt.rhsComponent,
  ``BodyStmt.rhsIndex,
  ``BodyStmt.Binary.operands, ``BodyStmt.Binary.number, ``BodyStmt.Binary.numericTerms, ``BodyStmt.Binary.rhsPair,
  ``BodyStmt.Binary.logicalChain, ``BodyStmt.Binary.arithmeticChain, ``BodyStmt.Binary.rhsChain,
  ``BodyStmt.Binary.siblings, ``BodyStmt.Binary.innerRead, ``BodyStmt.Binary.siblingTerms, ``BodyStmt.Binary.rhsEquality,
  ``BodyStmt.Binary.orderRun, ``BodyStmt.Binary.orderTerms, ``BodyStmt.Binary.rhsOrder,
  ``BodyStmt.Binary.typedResult, ``BodyStmt.Binary.typedTerms, ``BodyStmt.Binary.initialTerms, ``BodyStmt.Binary.rhsDirect,
  ``BodyStmt.Binary.Fold.spine, ``BodyStmt.Binary.Fold.nextTerm, ``BodyStmt.Binary.Fold.terms, ``BodyStmt.Binary.Fold.rhsTyped,
  ``BodyStmt.Binary.Member.bitTerm, ``BodyStmt.Binary.Member.memberLayouts, ``BodyStmt.Binary.Member.rhsMember,
  ``BodyStmt.Nested.sequence, ``BodyStmt.Nested.block, ``BodyStmt.Nested.rhsBlock,
  ``BodyStmt.Conditional.start, ``BodyStmt.Conditional.Prefix.pending, ``BodyStmt.Conditional.Prefix.past, ``BodyStmt.Conditional.fromBody,
  ``BodyStmt.Conditional.blockLayout, ``BodyStmt.Conditional.Prefix.aligned, ``BodyStmt.Conditional.Schedule.layouts,
  ``BodyStmt.Conditional.peeled, ``BodyStmt.Conditional.translateRow, ``BodyStmt.Conditional.callableArms, ``BodyStmt.Conditional.rhsIf,
  ``BodyStmt.Conditional.closeWrites, ``BodyStmt.Conditional.Retained.read,
  ``BodyExpr.fieldRun, ``BodyStmt.Fields.missingIndex, ``BodyExpr.storedLayout, ``BodyStmt.Fields.storedScan,
  ``BodyStmt.StmtReached.rhsCaches, ``BodyStmt.StmtReached.rhsTables, ``BodyStmt.Fields.retained, ``BodyStmt.Fields.storedTerm, ``BodyStmt.Fields.rhsField,
  ``BodyStmt.RhsSuffix.before, ``BodyStmt.RhsTables.body, ``BodyExpr.recordTuple, ``BodyStmt.Fields.derivedScan, ``BodyStmt.Fields.dispatch, ``BodyStmt.Fields.derivedTerm,
  ``BodyStmt.Log.declareFields, ``BodyStmt.Log.declarationLog, ``BodyStmt.Log.registeredFields, ``BodyStmt.methodKeys, ``BodyStmt.Fields.methodKey,
  ``BodyStmt.StmtReached.rhsSlots, ``BodyStmt.Fields.receiver,
  ``BodyStmt.RhsSlots.insideFirst, ``BodyStmt.RhsSlots.onlyChild,
  ``BodyStmt.Want.separated, ``BodyStmt.Want.DirectBody.interval,
  ``BodyStmt.notOperandRun,
  ``BodyStmt.Want.minusRun,
  ``BodyStmt.Want.boundary, ``BodyStmt.Want.resumeAt,
  ``BodyStmt.Want.remaining, ``BodyStmt.Want.installed, ``BodyStmt.Want.Window.binding, ``BodyStmt.Want.Window.intervals, ``BodyStmt.Want.alongPath, ``BodyStmt.Want.outside,
  ``BodyStmt.Calls.negativeGeneric, ``BodyStmt.Want.LocalRules.probe,
  ``BodyStmt.Want.LocalRules.head,
  ``BodyStmt.Want.LocalRules.calls,
  ``BodyStmt.Want.generatedInput,
  ``BodyExpr.Ordinary.intrinsic, ``BodyQuant.wantRules, ``BodyStmt.Want.localRules,
  ``BodyStmt.Want.ScopedBody.walk,
  ``BodyStmt.Want.collectionWalk, ``BodyStmt.Want.FramedBody.walk,
  ``BodyStmt.Want.OperandBody.carries,
  ``BodyStmt.Want.conditionalWalk,
  ``BodyStmt.Want.LocalRules.inner, ``BodyStmt.Want.membershipWalk,
  ``BodyStmt.Want.pairWalk, ``BodyStmt.Want.comparisonWalk,
  ``BodyStmt.Want.chainWalk,
  ``BodyStmt.Want.typedWalk,
  ``BodyStmt.Want.pairedWalk, ``BodyStmt.Want.binaryWalk,
  ``BodyStmt.Want.framed,
  ``BodyStmt.Want.below,
  ``BodyStmt.Paths.read, ``BodyStmt.Paths.scan, ``BodyStmt.Paths.generic, ``BodyStmt.Paths.plain,
  ``BodyStmt.StmtReached.rhsIndices, ``BodyStmt.MatchRhs.visits, ``BodyStmt.MatchRhs.translate, ``BodyStmt.MatchRhs.rhsMatch,
  ``BodyStmt.MatchRhs.orderedArms, ``BodyStmt.MatchRhs.dispatch,
  ``BodyStmt.MatchRhs.Probe.pattern, ``BodyStmt.MatchRhs.Probe.arm,
  ``BodyStmt.MatchRhs.flatChain,
  ``BodyStmt.MatchRhs.Probe.bound, ``BodyStmt.MatchRhs.projections,
  ``BodyStmt.StmtPath.matchFresh, ``BodyStmt.StmtReached.matchScope,
  ``BodyStmt.MatchRhs.HeadAt.source,
  ``BodyStmt.MatchRhs.orderedHeads,
  ``BodyStmt.MatchRhs.checkedRow,
  ``BodyStmt.StmtPath.matchBounds,
  ``BodyStmt.MatchRhs.FlatAt.source,
  ``BodyStmt.MatchRhs.UsesOrdered.excludesCovered,
  ``BodyStmt.MatchRhs.Leading.checked,
  ``BodyStmt.MatchRhs.Sibling.types, ``BodyStmt.MatchRhs.Sibling.agreement, ``BodyStmt.MatchRhs.Sibling.visits,
  ``BodyStmt.Guard.underPush, ``BodyStmt.MatchRhs.Sibling.installed,
  ``BodyStmt.MatchRhs.HeadAt.route, ``BodyStmt.MatchRhs.Sibling.chosen,
  ``BodyStmt.MatchRhs.Sibling.Route.checked,
  ``BodyStmt.MatchRhs.Sibling.Visits.select,
  ``BodyStmt.MatchRhs.flatHeads,
  ``BodyStmt.MatchRhs.Sibling.Route.visit, ``BodyStmt.MatchRhs.flatRoute, ``BodyStmt.MatchRhs.flatWrites,
  ``BodyStmt.Guard.ShortTables.singleton, ``BodyStmt.MatchRhs.fieldBinding,
  ``BodyStmt.MatchRhs.positionalAt,
  ``BodyStmt.MatchRhs.payloadExports, ``BodyStmt.MatchRhs.selectedFields, ``BodyStmt.MatchRhs.positionalChecked,
  ``BodyStmt.MatchRhs.fieldStep, ``BodyStmt.MatchRhs.namedWrites, ``BodyStmt.MatchRhs.namedChecked,
  ``BodyStmt.MatchRhs.Tags.direct, ``BodyStmt.MatchRhs.Tags.specialized, ``BodyStmt.MatchRhs.Tags.Builds.inDeclaration,
  ``BodyStmt.MatchRhs.Tags.Valid.names, ``BodyStmt.MatchRhs.Tags.Valid.push, ``BodyStmt.MatchRhs.Tags.install,
  ``BodyStmt.MatchRhs.Tags.defineTypes,
  ``BodyStmt.MatchRhs.Tags.instTysAt,
  ``BodyStmt.MatchRhs.Tags.Safe.resultTy,
  ``BodyStmt.MatchRhs.Tags.step, ``BodyStmt.MatchRhs.Tags.Safe.defineTypes,
  ``BodyStmt.MatchRhs.Tags.Safe.declareTypes, ``BodyStmt.MatchRhs.Tags.Safe.run, ``BodyStmt.MatchRhs.Tags.checked,
  ``BodyStmt.Braces.room, ``BodyStmt.Braces.shape, ``BodyStmt.Braces.writtenExplicit, ``BodyStmt.Braces.rhsStruct,
  ``BodyStmt.Braces.update,
  ``BodyStmt.Braces.sites, ``BodyStmt.Braces.nominalRead, ``BodyStmt.Braces.baseTerm, ``BodyStmt.Braces.rhsSpread,
  ``BodyStmt.Braces.unmarked, ``BodyStmt.Braces.overrides,
  ``BodyStmt.Braces.intrinsic, ``BodyStmt.Braces.directFields,
  ``BodyStmt.Braces.namedRead, ``BodyStmt.Braces.namedTerm,
  ``BodyStmt.Braces.rowSources,
  ``BodyStmt.Braces.Short.sources, ``BodyStmt.Braces.Short.actionLocals,
  ``BodyStmt.Braces.fieldValues,
  ``BodyStmt.Braces.fieldSlots,
  ``BodyStmt.Braces.immediateField,
  ``BodyStmt.Braces.nestedField,
  ``BodyStmt.Braces.baseAt,
  ``BodyStmt.Braces.moreList, ``BodyStmt.Braces.setList, ``BodyStmt.Braces.fieldReady,
  ``BodyStmt.RhsSuffix.body, ``BodyStmt.Braces.directBase,
  ``BodyStmt.Braces.Short.afterRow, ``BodyStmt.Braces.Short.beforeRow,
  ``BodyStmt.Braces.directReady,
  ``BodyStmt.Paths.localValue, ``BodyStmt.Braces.convertedReady,
  ``BodyStmt.listValues, ``BodyStmt.Braces.listReady, ``BodyStmt.Braces.fieldTerm,
  ``BodyStmt.Braces.fromParts,
  ``BodyStmt.EntrySpace.deeper,
  ``BodyStmt.Binary.rhsBinary,
  ``BodyStmt.Braces.nestedSlot,
  ``BodyStmt.MatchSpace.deeper, ``BodyStmt.Braces.rowIndices, ``BodyStmt.Braces.RowIndices.after,
  ``BodyStmt.Quantified.scans, ``BodyStmt.Quantified.rhsBoolean,
  ``BodyStmt.Quantified.checkedDomains,
  ``BodyStmt.StmtPath.patterns, ``BodyStmt.BeforeRhs.logMode, ``BodyStmt.Braces.Short.beforeFields, ``BodyStmt.Braces.Short.rowLog,
  ``BodyStmt.StmtPath.binderSpace, ``BodyStmt.BinderSpace.bindPat,
  ``BodyStmt.Quantified.prefixSpace, ``BodyStmt.StmtPath.tupleNamespaces,
  ``BodyStmt.Quantified.scopedBlock,
  ``BodyStmt.Quantified.beforeLeave, ``BodyStmt.Quantified.afterBinders, ``BodyStmt.Quantified.directTail,
  ``BodyStmt.Quantified.booleanValues, ``BodyStmt.Quantified.statements,
  ``BodyStmt.Quantified.domainLog, ``BodyStmt.Quantified.localDomain,
  ``BodyStmt.Quantified.singletonChildren,
  ``BodyStmt.Quantified.lastLocal, ``BodyStmt.Quantified.lastTranslated, ``BodyStmt.Quantified.projectionLookup, ``BodyStmt.Quantified.checkedLocalProjection,
  ``BodyStmt.Quantified.projectionScan, ``BodyStmt.Quantified.projectionResolution, ``BodyStmt.Quantified.projectionVisit, ``BodyStmt.Quantified.projectionTerm, ``BodyStmt.Quantified.checkedProjectionRead,
  ``BodyStmt.Quantified.projectionBinders, ``BodyStmt.Quantified.projectionWalk, ``BodyStmt.Quantified.projectionInterior,
  ``BodyStmt.Quantified.projectionRoot, ``BodyStmt.Quantified.projectionAtPrefix, ``BodyStmt.Quantified.localProjectionReady, ``BodyStmt.Quantified.checkedProjectionUnion,
  ``BodyStmt.Quantified.namedLocal, ``BodyStmt.Quantified.namedTranslated, ``BodyStmt.Quantified.projectionLayout,
  ``BodyStmt.Quantified.LiteralBinders.inputs, ``BodyStmt.Quantified.projectionPlain,
  ``BodyStmt.Quantified.readyNameSuffix, ``BodyStmt.Quantified.checkedProjectionSuffix,
  ``BodyStmt.MatchRhs.replayClear, ``BodyStmt.MatchRhs.replayMember,
  ``BodyStmt.Quantified.checkedProjectionBlock, ``BodyStmt.Quantified.checkedProjectionReturn,
  ``BodyStmt.Guard.Observed.Safe.write, ``BodyStmt.Guard.Observed.preserves, ``BodyStmt.Guard.Observed.survives,
  ``BodyStmt.Guard.Observed.Safe.apart, ``BodyStmt.Guard.Observed.Safe.specialized, ``BodyStmt.Guard.Observed.unchanged,
  ``BodyStmt.Guard.Observed.shortInterval, ``BodyStmt.Guard.Observed.vacant, ``BodyStmt.Guard.Observed.bindingOfIntervals,
  ``BodyStmt.Guard.Observed.valueInterval, ``BodyStmt.Guard.Observed.boolInterval,
  ``BodyStmt.Guard.Observed.specificSurvives, ``BodyStmt.Guard.Observed.repeatedShort,
  ``BodyStmt.MatchRhs.replayBinding,
  ``BodyStmt.Guard.Observed.positional, ``BodyStmt.Guard.Observed.named, ``BodyStmt.Guard.Observed.structureFields, ``BodyStmt.Guard.Observed.tuple, ``BodyStmt.Guard.Observed.alternative,
  ``BodyStmt.Guard.Observed.writtenRole,
  ``BodyStmt.Guard.Observed.resolvedScope,
  ``BodyStmt.Guard.Observed.positionalVisit,
  ``BodyStmt.Guard.Observed.Children.lookups,
  ``BodyStmt.Guard.Observed.positionalOfIntervals,
  ``BodyStmt.Guard.Observed.tupleLookups,
  ``BodyStmt.Guard.Observed.namedChecks,
  ``BodyStmt.Guard.Observed.namedVisit,
  ``BodyStmt.Guard.Observed.namedOfIntervals,
  ``BodyStmt.Guard.Observed.throughParent,
  ``BodyStmt.Guard.Observed.payloadBinding,
  ``BodyStmt.Guard.Observed.siblings, ``BodyStmt.Guard.Observed.siblingWindows, ``BodyStmt.Guard.Observed.Window.binding, ``BodyStmt.Guard.Observed.bindingChildren,
  ``BodyStmt.Guard.Observed.tupleBindings,
  ``BodyStmt.Guard.Observed.payloadChildren,
  ``BodyStmt.Guard.Observed.positionalBindings,
  ``BodyStmt.Guard.Observed.namedBindings,
  ``BodyStmt.MatchRhs.asPositional, ``BodyStmt.Guard.Observed.singletonMiss, ``BodyStmt.Guard.Observed.probeChild, ``BodyStmt.Guard.Observed.positionalProbes, ``BodyStmt.Guard.Observed.namedProbes, ``BodyStmt.Guard.Observed.positionalPick, ``BodyStmt.Guard.Observed.namedPick,
  ``BodyStmt.Guard.Observed.patternCost, ``BodyStmt.Guard.Observed.parentDistinct, ``BodyStmt.Guard.Observed.positionalDistinct, ``BodyStmt.Guard.Observed.tupleDistinct, ``BodyStmt.Guard.Observed.namedDistinct, ``BodyStmt.Guard.Observed.armRoom, ``BodyStmt.Guard.Observed.selectedArmRoom,
  ``BodyStmt.MatchRhs.replayPositional, ``BodyStmt.MatchRhs.replayNamed, ``BodyStmt.MatchRhs.replayTuple,
  ``BodyStmt.Guard.Observed.Window.push,
  ``BodyStmt.Guard.Observed.Window.fieldStep,
  ``BodyStmt.Guard.Observed.Window.positionalWrites, ``BodyStmt.Guard.Observed.Window.namedWrites,
  ``BodyStmt.Guard.Observed.payloadWindows,
  ``BodyStmt.Guard.Observed.observedExports,
  ``BodyStmt.Guard.resolvedFields, ``BodyStmt.Guard.namedMisses, ``BodyStmt.MatchRhs.ArmIndices.scrutinee,
  ``BodyStmt.Guard.Observed.positionalShape,
  ``BodyStmt.Guard.Observed.namedShape,
  ``BodyStmt.Guard.Observed.parentRead,
  ``BodyStmt.Guard.Observed.pickedFields,
  ``BodyStmt.Guard.Observed.pathOfIntervals, ``BodyStmt.MatchRhs.replayPath,
  ``BodyStmt.MatchRhs.leafWrites, ``BodyStmt.MatchRhs.noBinding,
  ``BodyStmt.MatchRhs.FlatAt.member, ``BodyStmt.MatchRhs.FlatChildren.install, ``BodyStmt.MatchRhs.leafBody,
  ``BodyStmt.Guard.Observed.rolePassive,
  ``BodyStmt.Guard.Observed.apartWrite,
  ``BodyStmt.Guard.Observed.apartPattern,
  ``BodyStmt.Guard.Observed.apartVisits,
  ``BodyStmt.MatchRhs.ReplayAt.alternative, ``BodyStmt.MatchRhs.Sibling.Route.replayed,
  ``BodyStmt.MatchRhs.Sibling.Route.visitAt,
  ``BodyStmt.MatchRhs.routeWrites,
  ``BodyStmt.Guard.Observed.separate,
  ``BodyStmt.Guard.Observed.branchIntervals,
  ``BodyStmt.Guard.Observed.descentCharge,
  ``BodyStmt.Guard.Observed.descentIntervals,
  ``BodyStmt.Guard.Observed.positionalCharge,
  ``BodyStmt.Guard.Observed.namedCharge,
  ``BodyStmt.Guard.Observed.bareInterval,
  ``BodyStmt.MatchRhs.ArmIntervals.route,
  ``BodyStmt.Guard.Observed.armSeparation,
  ``BodyStmt.Guard.Observed.ArmCalls.sibling,
  ``BodyStmt.Guard.Observed.ArmCalls.earlier,
  ``BodyStmt.Guard.Observed.ArmCalls.later,
  ``BodyStmt.Guard.Observed.selectedSlotRoom, ``BodyStmt.Guard.Observed.ArmCalls.around,
  ``BodyStmt.MatchRhs.ArmIntervals.ofSchedule,
  ``BodyStmt.MatchRhs.replayFlatHeads,
  ``BodyStmt.MatchRhs.Inputs.replay,
  ``BodyStmt.MatchRhs.scheduleSize,
  ``BodyStmt.MatchRhs.Inputs.replayLet,
  ``BodyStmt.MatchRhs.ArmIntervals.descend,
  ``BodyStmt.MatchRhs.ArmIntervals.path,
  ``BodyStmt.MatchRhs.orderedRoute,
  ``BodyStmt.MatchRhs.childIntervals,
  ``BodyStmt.MatchRhs.ArmIntervals.tupleChildren,
  ``BodyStmt.MatchRhs.childCases,
  ``BodyStmt.MatchRhs.ArmIntervals.tupleLookups,
  ``BodyStmt.MatchRhs.ArmIntervals.payloadCases,
  ``BodyStmt.MatchRhs.ArmIntervals.positionalLookups,
  ``BodyStmt.Guard.Observed.namedChildCharge,
  ``BodyStmt.Guard.Observed.namedChildRoom,
  ``BodyStmt.Guard.Observed.namedZero,
  ``BodyStmt.Guard.Observed.raiseNamedRoom,
  ``BodyStmt.MatchRhs.ReplayAt.namedDepth,
  ``BodyStmt.MatchRhs.ArmIntervals.namedLookups,
  ``BodyStmt.MatchRhs.TypeRows.before,
  ``BodyStmt.MatchRhs.scannedChildren,
  ``BodyStmt.MatchRhs.scannedTuple,
  ``BodyStmt.MatchRhs.scannedPositional,
  ``BodyStmt.MatchRhs.scannedNamed,
  ``BodyStmt.MatchRhs.scannedLookup,
  ``BodyStmt.MatchRhs.orderedHeadsWith,
  ``BodyStmt.MatchRhs.MatchIntervals.row,
  ``BodyStmt.MatchRhs.replayOrderedHeads,
  ``BodyStmt.MatchRhs.Inputs.translateLet,
  ``BodyStmt.Want.letWindow, ``BodyStmt.Want.activeAt,
  ``BodyStmt.Guard.Observed.pathRoles,
  ``BodyStmt.Guard.Observed.tupleRoles,
  ``BodyStmt.Guard.Observed.positionalRoles,
  ``BodyStmt.Guard.Observed.alternativeRoles,
  ``BodyStmt.Guard.Observed.structSources,
  ``BodyStmt.Guard.Observed.namedRoles,
  ``BodyStmt.Guard.Observed.patternRoles,
  ``BodyStmt.Annotation.namedRoleMiss, ``BodyStmt.Guard.Observed.AliasIntervals.resolve,
  ``BodyStmt.StmtPath.checkerDepth,
  ``BodyStmt.Guard.Observed.project,
  ``BodyStmt.Guard.Observed.atSite,
  ``BodyStmt.Guard.Observed.roleWrite,
  ``BodyStmt.Guard.Observed.Backed.named,
  ``excludesAliasCollision,
  ``BodyStmt.Guard.Observed.Alias.declared,
  ``BodyStmt.Guard.Observed.Alias.probe,
  ``BodyStmt.Guard.Observed.Alias.Targets.visit,
  ``BodyStmt.Guard.Observed.Alias.Targets.chain,
  ``BodyStmt.Guard.Observed.Alias.Targets.intervals,
  ``BodyStmt.Guard.Observed.Alias.Bounds.endpoint,
  ``BodyStmt.Guard.Observed.Alias.Bounds.range,
  ``BodyStmt.Guard.Observed.Alias.Bounds.type,
  ``BodyStmt.Guard.Observed.Alias.Bounds.targets,
  ``BodyStmt.Guard.Observed.Alias.byName,
  ``BodyStmt.Guard.Observed.Alias.result,
  ``BodyStmt.Guard.Observed.Alias.trait,
  ``BodyStmt.Guard.Observed.Alias.path,
  ``BodyStmt.Guard.Observed.SiteWalk.bind,
  ``BodyStmt.Guard.Observed.SiteWalk.read,
  ``BodyStmt.Guard.Observed.SiteWalk.ret,
  ``BodyStmt.Guard.Observed.SiteWalk.loop,
  ``BodyStmt.Guard.Observed.SiteWalk.list,
  ``BodyStmt.Guard.Observed.SiteWalk.declaration,
  ``BodyStmt.Guard.Observed.Alias.instanceAt,
  ``BodyStmt.Guard.Observed.Alias.genericAt,
  ``BodyStmt.Guard.Observed.Ready.stamp,
  ``BodyStmt.Guard.Observed.Ready.expected,
  ``BodyStmt.Guard.Observed.baseBody,
  ``BodyStmt.Guard.Observed.Intrinsic.walk,
  ``sameSpanRoles, ``nestedBranchRoles,
  ``BodyStmt.Guard.Observed.unitPattern,
  ``BodyStmt.Guard.Observed.ArmCalls.whole,
  ``BodyStmt.Guard.Observed.Alias.supportedIntrinsic,
  ``BodyStmt.Guard.Observed.Alias.supportedBounds,
  ``BodyStmt.Guard.Observed.Alias.Branches.intrinsic,
  ``BodyStmt.Guard.Observed.Alias.supportedBranches,
  ``BodyStmt.Guard.Observed.Alias.supportedCalls,
  ``indexedBranchRoles,
  ``BodyStmt.Guard.Observed.SiteWalk.note, ``BodyStmt.Guard.Observed.SiteWalk.unary,
  ``unaryFieldRoles,
  ``BodyStmt.Want.mapSteps, ``BodyStmt.Want.siblingSteps, ``collectionBranchRoles,
  ``BodyStmt.Want.membershipSteps,
  ``BodyStmt.Want.pairSteps,
  ``BodyStmt.Guard.Observed.stampInterval,
  ``BodyStmt.Guard.Observed.Intrinsic.body,
  ``BodyStmt.Guard.Observed.Intrinsic.inner,
  ``BodyStmt.Guard.Observed.Alias.membership,
  ``BodyStmt.Guard.Observed.Alias.comparison,
  ``probeBranchRoles,
  ``BodyStmt.Want.ChainLeaf.good,
  ``BodyStmt.Want.chainSteps,
  ``BodyStmt.Want.pairedRun,
  ``chainBranchRoles,
  ``BodyStmt.Want.TypedLeaf.good,
  ``BodyStmt.Want.typedSteps,
  ``typedBranchRoles,
  ``BodyStmt.Guard.Observed.Alias.letNames,
  ``BodyStmt.Guard.Observed.Alias.scope,
  ``BodyStmt.Guard.Observed.Alias.valueBlock,
  ``blockBranchRoles,
  ``BodyStmt.Guard.Observed.Alias.conditionalSteps,
  ``BodyStmt.Guard.Observed.Alias.closeIf,
  ``ifBranchRoles,
  ``callBranchRoles, ``nonValueRoles,
  ``BodyStmt.Guard.Observed.Alias.binderNote,
  ``BodyStmt.Guard.Observed.Alias.binderSteps,
  ``BodyStmt.Guard.Observed.Alias.typedDomain,
  ``BodyStmt.Guard.Observed.Alias.valueDomain,
  ``BodyStmt.Guard.Observed.Alias.quantSteps, ``quantBranchRoles,
  ``BodyStmt.Guard.Observed.Alias.comprehensionSteps, ``comprehensionRoles,
  ``BodyStmt.Guard.Observed.Alias.mapSteps, ``mapBranchRoles, ``tupleMapBranchRoles,
  ``BodyStmt.Guard.Observed.Alias.guardedSteps, ``guardedBranchRoles,
  ``BodyStmt.Guard.Observed.Alias.genericMember,
  ``BodyStmt.Guard.Observed.Alias.constantType, ``BodyStmt.Guard.Observed.Alias.reference,
  ``BodyStmt.Guard.Observed.Alias.structSteps, ``structBranchRoles,
  ``BodyStmt.Guard.Observed.Alias.Bounds.readPath, ``BodyStmt.Guard.Observed.Alias.Bounds.instantiate,
  ``BodyStmt.Guard.Observed.Alias.Bounds.matchHead,
  ``BodyStmt.Guard.Observed.Alias.Bounds.header,
  ``BodyStmt.Guard.Observed.Alias.Bounds.stamp,
  ``BodyStmt.Guard.Observed.Alias.Bounds.ensure,
  ``BodyStmt.Guard.Observed.Alias.Bounds.pureMethod,
  ``BodyStmt.Guard.Observed.Alias.arguments, ``BodyStmt.Guard.Observed.Alias.selfCall,
  ``BodyStmt.Guard.Observed.Alias.methodSteps, ``methodBranchRoles,
  ``BodyStmt.Guard.Observed.Alias.callSteps,
  ``BodyStmt.Guard.Observed.Alias.probeSteps,
  ``BodyStmt.Guard.Observed.matchCharge,
  ``BodyStmt.Guard.Observed.suffixCharge,
  ``BodyStmt.Guard.Observed.selectedCharge,
  ``BodyStmt.Guard.Observed.BodyCharge.other,
  ``BodyStmt.Guard.Observed.BodyCharge.assignment,
  ``matchAssignmentApart,
  ``BodyStmt.Guard.Observed.transfer,
  ``BodyStmt.Guard.Observed.backedOfReady,
  ``BodyStmt.Guard.Observed.finalTables,
  ``BodyStmt.Log.Safe.declareSpecs,
  ``BodyStmt.Sites.Ready.final,
  ``BodyStmt.Guard.Observed.pathLocated,
  ``BodyStmt.Guard.Observed.backedAtRhs,
  ``BodyStmt.Sites.distinctCharge,
  ``BodyStmt.Guard.Observed.neighbors,
  ``BodyStmt.Guard.Observed.aroundJobs,
  ``BodyStmt.Log.visitLog,
  ``BodyStmt.Guard.Observed.OwnerSteps.owner,
  ``BodyStmt.Guard.Observed.visitSides,
  ``BodyStmt.Guard.Observed.wholeVisit,
  ``BodyStmt.Guard.Observed.aroundBlock,
  ``BodyStmt.Guard.Observed.ownerAtVisit,
  ``BodyStmt.Guard.Observed.expressionOff,
  ``BodyStmt.Guard.Observed.expressionActive,
  ``BodyStmt.Guard.Observed.typeInterval,
  ``BodyStmt.Guard.Observed.annotationInterval,
  ``BodyStmt.Guard.Observed.expressionInterval,
  ``BodyStmt.Guard.Observed.LocalChecks.resultLine,
  ``BodyStmt.Guard.Observed.LocalChecks.function,
  ``BodyStmt.Guard.Observed.Neighbor.support,
  ``BodyStmt.Guard.Observed.neighborFunction,
  ``BodyStmt.Guard.Observed.LocalChecks.pattern,
  ``BodyStmt.Guard.Observed.LocalChecks.probe,
  ``BodyStmt.Guard.Observed.LocalChecks.actionLine,
  ``BodyStmt.Guard.Observed.LocalChecks.actionBlock,
  ``BodyStmt.Guard.Observed.LocalChecks.stepMatch,
  ``BodyStmt.Guard.Observed.LocalChecks.actionTail,
  ``BodyStmt.Guard.Observed.LocalChecks.action,
  ``BodyStmt.Guard.Observed.neighborBlock,
  ``BodyStmt.Guard.Observed.aroundNeighbors,
  ``BodyStmt.Guard.Observed.localLive,
  ``BodyStmt.Guard.Observed.Safe.byMode,
  ``BodyStmt.Guard.Observed.markedOwner,
  ``BodyStmt.Guard.Observed.LocalChecks.line,
  ``BodyStmt.Guard.Observed.LocalChecks.remaining,
  ``BodyStmt.Guard.Observed.LocalChecks.installed,
  ``BodyStmt.Guard.Observed.LocalChecks.beforeMatch,
  ``BodyStmt.Guard.Observed.matchLetRoom,
  ``BodyStmt.Guard.Observed.MatchCut.binding,
  ``BodyStmt.Guard.Observed.MatchCut.before,
  ``BodyStmt.Guard.Observed.MatchCut.intervals,
  ``BodyStmt.Guard.Observed.MatchCut.along,
  ``BodyStmt.Guard.Observed.backedAfterRhs,
  ``BodyStmt.Guard.Observed.matchIntervals,
  ``matchLetReads,
  ``BodyStmt.Guard.Observed.LocalChecks.callable,
  ``BodyStmt.Guard.Observed.LocalChecks.behavior,
  ``BodyStmt.Guard.Observed.SiteWalk.actionsOf,
  ``BodyStmt.Guard.Observed.LocalChecks.actionBranch,
  ``BodyStmt.Guard.Observed.SiteWalk.withBody,
  ``BodyStmt.Guard.Observed.LocalChecks.liftFn,
  ``BodyStmt.Guard.Observed.LocalChecks.liftAction,
  ``BodyStmt.Guard.Observed.modelChecks,
  ``BodyStmt.Guard.Observed.SiteWalk.inUnit,
  ``BodyStmt.Guard.Observed.LocalChecks.names,
  ``BodyStmt.Guard.Observed.Model.Registry.advance,
  ``BodyStmt.Guard.Observed.Model.Walk.bind,
  ``BodyStmt.Guard.Observed.Model.Walk.inUnit,
  ``BodyStmt.Guard.Observed.Model.fairness,
  ``BodyStmt.Guard.Observed.Model.fair,
  ``BodyStmt.Guard.Observed.Model.registryAtModel,
  ``BodyStmt.Guard.Observed.Model.readyAtModel,
  ``BodyStmt.Guard.Observed.Model.modelInterval,
  ``BodyStmt.Guard.Observed.Model.Walk.scope,
  ``BodyStmt.Guard.Observed.Model.temporal,
  ``BodyStmt.Guard.Observed.Model.temporalCall,
  ``BodyStmt.Guard.Observed.Model.temporalAt,
  ``BodyStmt.Guard.Observed.MatchJob.cost,
  ``BodyStmt.Guard.Observed.MatchJob.charge,
  ``BodyStmt.Guard.Observed.Model.phaseInputs,
  ``BodyStmt.Guard.Observed.Model.Walk.withBody,
  ``BodyStmt.Guard.Observed.Model.propertyAt,
  ``BodyStmt.Guard.Observed.Model.properties,
  ``BodyStmt.Guard.Observed.Model.fairnessItems,
  ``BodyStmt.Guard.Observed.Model.fairnessList,
  ``BodyStmt.Guard.Observed.Model.findSpec,
  ``BodyStmt.Guard.Observed.Model.collectResult,
  ``BodyStmt.Guard.Observed.Model.specSettings,
  ``BodyStmt.Guard.Observed.Model.countedFairness,
  ``BodyStmt.Guard.Observed.Model.fairnessLoop,
  ``BodyStmt.Guard.Observed.Model.behavior,
  ``BodyStmt.Guard.Observed.Model.refinement,
  ``BodyStmt.Guard.Observed.Model.refinements,
  ``BodyStmt.Guard.Observed.Model.finish,
  ``BodyStmt.Guard.Observed.Model.suffix,
  ``BodyStmt.Guard.Observed.Model.entries,
  ``BodyStmt.Guard.Observed.Model.selectSpec,
  ``BodyStmt.Guard.Observed.Model.Walk.state,
  ``BodyStmt.Guard.Observed.Model.allocate,
  ``BodyStmt.Guard.Observed.Model.stateless,
  ``BodyStmt.Guard.Observed.Model.behaviorChoice,
  ``BodyStmt.Guard.Observed.Model.stateType,
  ``BodyStmt.Guard.Observed.Model.predicates,
  ``BodyStmt.Guard.Observed.Model.lowering,
  ``BodyStmt.Guard.Observed.Model.phaseInputsOfSetup,
  ``BodyStmt.Guard.Observed.BodyCharge.file,
  ``BodyStmt.Guard.Observed.BodyCharge.initial,
  ``BodyStmt.Guard.Observed.Registration.reserved,
  ``BodyStmt.Guard.Observed.Registration.installed,
  ``BodyStmt.Guard.Observed.Registration.schedule,
  ``BodyStmt.Guard.Observed.Registration.sourceState,
  ``BodyStmt.Guard.Observed.Registration.Runs.tables,
  ``BodyStmt.Guard.Observed.Registration.setup,
  ``BodyStmt.Guard.Observed.Registration.Runs.ready,
  ``BodyStmt.Guard.Observed.Registration.typeLoop,
  ``BodyStmt.Guard.Observed.Registration.valueLoop,
  ``BodyStmt.Guard.Observed.Registration.Runs.constantInterval,
  ``BodyStmt.Guard.Observed.Registration.phases,
  ``BodyStmt.Guard.Observed.Registration.Runs.beforeTypes,
  ``BodyStmt.Guard.Observed.Registration.definitions,
  ``BodyStmt.Guard.Observed.Registration.callables,
  ``BodyStmt.StmtReached.rhsAddress,
  ``BodyStmt.RhsLeaf.visited,
  ``BodyStmt.RhsLeaf.visitedTerm,
  ``BodyStmt.MatchRhs.subjectTerm,
  ``BodyStmt.visitedValue,
  ``BodyStmt.Paths.visited,
  ``BodyStmt.Paths.localTerm,
  ``BodyStmt.MatchRhs.subjectSuffix,
  ``BodyStmt.MatchRhs.subjectLocal,
  ``BodyStmt.Paths.plainTerm,
  ``BodyStmt.Paths.genericTerm,
  ``BodyStmt.MatchRhs.subjectPath,
  ``BodyStmt.Paths.destinationMore,
  ``BodyStmt.Paths.constantVisit,
  ``BodyStmt.StmtPath.definitionCaller,
  ``BodyStmt.Paths.definitionDest,
  ``BodyStmt.Paths.DirectDefinition.term,
  ``BodyStmt.Paths.definitionChild,
  ``BodyStmt.Paths.ImmediateDefinition.term,
  ``BodyStmt.Paths.pathScan,
  ``BodyStmt.Paths.ConstantLink.term,
  ``BodyStmt.Paths.definitionSites,
  ``BodyStmt.Paths.DirectDefinition.source,
  ``BodyStmt.Paths.definitionGlobals,
  ``BodyStmt.Paths.definitionTerminal,
  ``BodyStmt.Paths.definitionMember,
  ``BodyStmt.Paths.MemberDefinition.term,
  ``BodyStmt.Paths.constructorTerm,
  ``BodyStmt.Paths.definitionAtom,
  ``BodyStmt.minusSuffixTerm,
  ``BodyStmt.Paths.resultLayout,
  ``BodyStmt.Paths.assignmentRead,
  ``BodyStmt.Paths.noTerminalPath,
  ``BodyStmt.visitedEmpty,
  ``BodyStmt.Paths.emptyReady,
  ``BodyStmt.Paths.constTypeResult,
  ``BodyStmt.Paths.assignmentCache,
  ``BodyStmt.Log.Progress.insertConst,
  ``BodyStmt.Paths.scheduledType,
  ``BodyStmt.Paths.linkedType,
  ``BodyStmt.Paths.assignmentLayout,
  ``BodyStmt.AtomRows.registered,
  ``BodyStmt.AtomRows.defined,
  ``BodyStmt.AtomRows.headers,
  ``BodyStmt.AtomRows.layout,
  ``BodyStmt.Paths.DefinitionSites.single,
  ``BodyStmt.Paths.ScalarDefinition.term,
  ``BodyStmt.minusOperandRun,
  ``BodyStmt.computedMinus,
  ``BodyStmt.minusScan,
  ``BodyStmt.Paths.DefinitionSites.root,
  ``BodyStmt.Paths.DefinitionSites.pair,
  ``BodyStmt.Paths.intervalValue,
  ``BodyStmt.Paths.DefinitionSites.tuple,
  ``BodyStmt.tupleVisit,
  ``BodyStmt.tupleValue,
  ``BodyStmt.Paths.ScalarDefinition.value,
  ``BodyStmt.Paths.ProductDefinition.term,
  ``BodyStmt.Paths.ProductDefinition.ready,
  ``BodyStmt.Paths.DefinitionSites.collection,
  ``BodyStmt.Paths.collectionReady,
  ``BodyStmt.Paths.DefinitionSites.mapEntry,
  ``BodyStmt.assembleRows,
  ``BodyStmt.Paths.mapReady,
  ``BodyStmt.checkedComponent,
  ``BodyStmt.Paths.DefinitionSites.reversed,
  ``BodyStmt.firstOperand,
  ``BodyStmt.checkedIndex,
  ``BodyStmt.Paths.DefinitionSites.paired,
  ``BodyStmt.Paths.NumericOperand.term,
  ``BodyStmt.Paths.DefinitionSites.logical,
  ``BodyStmt.Paths.DefinitionSites.chain,
  ``BodyStmt.Paths.DefinitionSites.checked,
  ``BodyStmt.Paths.DefinitionSites.flat,
  ``BodyStmt.Paths.OperandSites.term,
  ``BodyStmt.Paths.ChainSites.term,
  ``BodyStmt.Paths.DefinitionSites.siblings,
  ``BodyStmt.Paths.SiblingSite.read,
  ``BodyStmt.Paths.DefinitionSites.completeSibling,
  ``BodyStmt.Paths.SiblingSite.asFull,
  ``BodyStmt.Paths.SiblingSite.term,
  ``BodyStmt.Paths.SiblingSite.equality,
  ``BodyStmt.Paths.SiblingSite.order,
  ``BodyStmt.Paths.comparisonValue,
  ``BodyStmt.Paths.DefinitionSites.initial,
  ``BodyStmt.Paths.SiblingSite.inferred,
  ``BodyStmt.Paths.typedValue,
  ``BodyStmt.Paths.typedInterval,
  ``BodyStmt.Paths.DefinitionSites.typedStep,
  ``BodyStmt.Paths.typedSpine,
  ``BodyStmt.Paths.LeafReady.term,
  ``BodyStmt.Paths.rangeTerms,
  ``BodyStmt.Paths.membershipValue,
  ``BodyStmt.Paths.DefinitionSites.member,
  ``BodyStmt.Binary.Member.assemble,
  ``BodyStmt.Binary.Member.bitLiteral,
  ``BodyStmt.Paths.ProductDefinition.fullProbe,
  ``BodyStmt.Paths.ProbeSite.term,
  ``BodyStmt.Paths.bitDomain,
  ``BodyStmt.Paths.setTerms,
  ``BodyStmt.Paths.ProductDefinition.memberSet,
  ``BodyStmt.Paths.ProductDefinition.binary,
  ``BodyStmt.Paths.endpointTerms,
  ``BodyStmt.Paths.invertValue,
  ``BodyStmt.Paths.computedValue,
  ``BodyStmt.Paths.ProductDefinition.minus,
  ``BodyStmt.Paths.valuesBlockRun,
  ``BodyStmt.Paths.DefinitionSites.blockInput,
  ``BodyStmt.Paths.inferredBlockValue,
  ``BodyStmt.Paths.DefinitionSites.scopedInput,
  ``BodyStmt.Paths.DefinitionSites.branch,
  ``BodyStmt.Conditional.Recording.prefixVisits,
  ``BodyStmt.Conditional.Recording.scheduled,
  ``BodyStmt.Conditional.Recording.children,
  ``BodyStmt.Conditional.Recording.hintedLayout,
  ``BodyStmt.Conditional.Recording.joined,
  ``BodyStmt.Paths.conditionalValue,
  ``BodyStmt.Conditional.Recording.Peeled.cost,
  ``BodyStmt.Conditional.Recording.peeledAbsent,
  ``BodyStmt.Paths.lastAlternative,
  ``BodyStmt.Conditional.Recording.stamped,
  ``BodyStmt.Conditional.Recording.stampRead,
  ``BodyStmt.Paths.ProductDefinition.branch,
  ``BodyStmt.Paths.assignmentArms,
  ``BodyStmt.Paths.DefinitionSites.namedInput,
  ``BodyStmt.Paths.inferredScan,
  ``BodyStmt.Paths.inferredTerm,
  ``BodyStmt.Paths.inferredSequence,
  ``BodyStmt.Paths.namePosition,
  ``BodyStmt.Paths.ProductDefinition.branchNames,
  ``BodyStmt.Paths.checkedNames,
  ``BodyStmt.Paths.AssignmentWrite.inside,
  ``BodyStmt.Paths.ConstantExit.assignment,
  ``BodyStmt.Paths.ConstantExit.before,
  ``BodyStmt.Paths.ConstantExit.block,
  ``BodyStmt.Paths.inferredLocalRead,
  ``BodyStmt.Paths.LocalBindings.extend,
  ``BodyStmt.Paths.inferredLocalTerm,
  ``BodyStmt.Paths.checkedLoop,
  ``BodyStmt.Paths.closedNames,
  ``BodyStmt.Paths.scopedNames,
  ``BodyExpr.IfRows.assemble,
  ``BodyExpr.IfRows.translate,
  ``BodyStmt.Paths.ScopedDefinition.term,
  ``BodyStmt.Paths.scopedArm,
  ``BodyStmt.Paths.ScopedDefinition.ready,
  ``BodyStmt.Paths.projectReady,
  ``BodyStmt.Paths.tupleReady,
  ``BodyStmt.Paths.LeafReady.rowTerms,
  ``BodyStmt.Paths.ScopedDefinition.rowTerms,
  ``BodyStmt.Paths.LocalUse.value,
  ``BodyStmt.rhsMeet, ``BodyStmt.rhsValue,
  ``BodyStmt.firstLetPath, ``BodyStmt.rhsChildren, ``BodyStmt.statementCases,
  ``withFamilyLayouts, ``initial, ``next, ``test, ``checkedSoundOf, ``translationOrProblem, ``withLayouts, ``rejectMovedTest, ``rejectMissingTest]

#eval show Lean.CoreM Unit from do
  for name in audited do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
  IO.println s!"Verified {audited.length} checked body soundness axiom reports"

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodySound
