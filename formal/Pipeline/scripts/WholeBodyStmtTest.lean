import Lean.CoreM
import Lean.Util.CollectAxioms
import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoots

/-! Check the statement induction and its regressions on the built module. -/
open Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open Pipeline.Surface.Tr.Fragment.Whole.Records.BodyEntry

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA
open _root_.Surface.Check (St)

/- The checker records internal tuple and action slots in addition to
   the two component names. Exercise the same plan on both paths. -/
private def emptyΓ : TyEnv := fun _ => none
private def noFns : FnTyEnv := fun _ => none
private def start : St :=
  { units := #[default], model := default, record := true, within := some "test" }
private def pair : Check.Ty := .tuple [.bool,.bool]
private def pairTy := Front.tupTy [.bool,.bool]
private def pairPat : Pattern := .mk (.tuple [
  .mk (.path ⟨[⟨"a",⟨5,6⟩⟩],⟨5,6⟩⟩) ⟨5,6⟩,
  .mk (.path ⟨[⟨"b",⟨8,9⟩⟩],⟨8,9⟩⟩) ⟨8,9⟩]) ⟨4,10⟩
private def literal : SExpr := .mk (.bool true) ⟨14,18⟩
private def pairExpr : SExpr := .mk (.tuple [literal,.mk (.bool false) ⟨20,25⟩]) ⟨13,26⟩
private def callExpr : SExpr :=
  .mk (.call (.mk (.path ⟨[⟨"take",⟨13,17⟩⟩],⟨13,17⟩⟩) ⟨13,17⟩) []) ⟨13,19⟩
private def takeFn : FnItem :=
  { (default : FnItem) with kind := .action, name := ⟨"take",default⟩ }
private def actionStart : St :=
  { start with body := { ctx := .action }
               fnDefs := start.fnDefs.insert "take" (takeFn,0)
               callables := start.callables.insert "take" (.action [] pair) }
private def pairStmt (step : Bool) : SStmt :=
  .let_ pairPat none (if step then callExpr else pairExpr) ⟨0,27⟩
private def checkPair (step : Bool) :=
  if step then (Check.stepStmtAt 8 (pairStmt true)).run actionStart
  else (binding 8 (pairStmt false)).run start

private def ctx (st : St) := Cx.forCall st 0 "test" "test"
/-- A receiver is part of the layout check even when there are no
explicit arguments. Keep the result type fixed in both runs. -/
private def scanReceiver (t : Check.Ty) :=
  let f := { takeFn with selfParam := some ⟨.move,default⟩, body := .mk [] literal default }
  let st := { actionStart with
    fnDefs := start.fnDefs.insert "take" (f,0)
    callables := start.callables.insert "take" (.action [t] .bool) }
  let a : BodyLimits.ScanCx := { ctx st with source := Thunk.mk fun _ => none }
  BodyLimits.Failure.inlineCall 999 a 20 ⟨13,17⟩ "take" (some literal) []

#eval show IO Unit from do
  let .ok () := scanReceiver .bool
    | throw <| IO.userError "bound receiver with a layout rejected"
  let .error ⟨.limit .staticScalar,0,"test",⟨13,17⟩,_⟩ := scanReceiver .str
    | throw <| IO.userError "missing bound receiver layout went unnoticed"

/- Both method paths bind exactly one explicit parameter. Read back
the receiver so a missing or unnecessary temporary is observable. -/
#eval show IO Unit from do
  let read : SExpr := .mk .selfValue ⟨20,24⟩
  let f := { takeFn with
    selfParam := some ⟨.move,default⟩
    params := [.mk ⟨"p",default⟩ takeFn.ret default]
    body := .mk [] read default }
  let st := { actionStart with
    fnDefs := start.fnDefs.insert "take" (f,0)
    callables := start.callables.insert "take" (.action [.bool,.bool] .bool) }
  let run := fun x args => inlineA 12 noFns (emptyΓ.extend "caller" .bool)
    { ctx st with self := some "caller" } _ (Alg.act noFns .bool) "take" (some x) args (.top .bool)
  let args : List Arg := [.mk none (.mk (.bool false) ⟨30,35⟩)]
  let .ok ⟨.letAct _ (.boolLit false) (.ret (.var "caller")),_⟩ := run read args
    | throw <| IO.userError "variable receiver was rebound or lost"
  let .ok ⟨.letAct v (.boolLit true) (.letAct p (.boolLit false) (.ret (.var r))),_⟩ :=
      run literal args
    | throw <| IO.userError "computed receiver must be bound before the explicit argument"
  unless v == r && v != p do throw <| IO.userError "parameter captured the receiver"
  let .error "translator: wrong number of arguments" := run literal []
    | throw <| IO.userError "method receiver counted as an explicit argument"

/- The first parameter would capture the caller's self before the
second argument was translated if inlining reused the raw call key. -/
#eval show IO Unit from do
  let f := { takeFn with
    params := [.mk ⟨"p",default⟩ takeFn.ret default, .mk ⟨"q",default⟩ takeFn.ret default]
    body := .mk [] literal default }
  let st := { actionStart with
    body := { ctx := .action, hasSelf := true, selfTy := .bool }
    fnDefs := start.fnDefs.insert "take" (f,0)
    callables := start.callables.insert "take" (.action [.int,.bool] .bool) }
  let args : List Arg := [.mk none (.mk (.int 7) ⟨31,32⟩),.mk none (.mk .selfValue ⟨33,37⟩)]
  let call : SExpr := .mk (.call (.mk (.path ⟨[⟨"take",⟨22,26⟩⟩],⟨22,26⟩⟩) ⟨22,26⟩) args) ⟨22,38⟩
  let .ok (some _,after) := (Check.actionCallAt 16 call).run st
    | throw <| IO.userError "ordered action probe failed"
  unless after.tyAt.get? (0,31,32) == some .int && after.tyAt.get? (0,33,37) == some .bool do
    throw <| IO.userError "argument types were recorded out of order"
  let c := { ctx after with self := some "take.p" }
  let .ok ⟨.letAct x (.intLit 7) (.letAct y (.var "take.p") (.ret (.boolLit true))),_⟩ :=
      inlineA 16 noFns (emptyΓ.extend "take.p" .bool) c _ (Alg.act noFns .bool)
        "take" none args (.top .bool)
    | throw <| IO.userError "second argument lost the suspended receiver"
  unless x != "take.p" && x != y do throw <| IO.userError "parameter target collision"
  IO.println "Checked ordered action arguments across a caller name collision"

/- The final action returns a range to an Int caller. Two conditional
steps consume part of the scan before the argument is bound. -/
#eval show IO Unit from do
  let range : Check.Ty := .range "0" "9"
  let p : SExpr := .mk (.path ⟨[⟨"p",⟨80,81⟩⟩],⟨80,81⟩⟩) ⟨80,81⟩
  let f := { takeFn with params := [.mk ⟨"p",⟨68,69⟩⟩ takeFn.ret ⟨68,74⟩]
                         body := .mk [] p ⟨78,83⟩ }
  let setup := { actionStart with
    within := some "take"
    body := { ctx := .action, scopes := [[("p",.int,.none)]] }
    fnDefs := start.fnDefs.insert "take" (f,0)
    callables := start.callables.insert "take" (.action [.int] range) }
  let .ok ((),callee) := (Check.stepBlockAt 24 f.body range).run setup
    | throw <| IO.userError "range result rejected in the callee"
  let caller := { callee with within := some "test", body := { ctx := .action } }
  let path : SExpr := .mk (.path ⟨[⟨"take",⟨42,46⟩⟩],⟨42,46⟩⟩) ⟨42,46⟩
  let call : SExpr := .mk (.call path [.mk none (.mk (.int 7) ⟨47,48⟩)]) ⟨42,49⟩
  let arm (i : Nat) (tail : SExpr) : SExpr := .mk (.if_ (.mk (.bool false) ⟨i,i+5⟩)
    (.mk [] (.mk (.int 0) ⟨i+7,i+8⟩) ⟨i+6,i+9⟩) (some tail)) ⟨i-3,49⟩
  let chain := arm 3 (arm 22 call)
  let .ok ((),after) := (Check.stepAt 24 chain .int).run caller
    | throw <| IO.userError "range action was rejected in an Int tail"
  let .error _ := (Check.stepAt 24 call .bool).run caller
    | throw <| IO.userError "range action accepted in a Bool tail"
  let a : BodyLimits.ScanCx := { ctx after with source := Thunk.mk fun _ => none }
  let .ok () := BodyLimits.Failure.visit 12 a 16 (.action chain)
    | throw <| IO.userError "final action lost its remaining scan"
  let .error { kind := .limit .bodyFuel, .. } := BodyLimits.Failure.visit 4 a 16 (.action chain)
    | throw <| IO.userError "the final call reused the initial scan depth"
  let .ok ⟨.letAct x (.intLit 7) (.ret (.var y)),_⟩ :=
      trA 14 noFns emptyΓ (ctx after) _ (Alg.act noFns .int) (.top .int) call
    | throw <| IO.userError "final action lost its parameter or Int continuation"
  unless x == y do throw <| IO.userError "returned a different parameter"
  let .ok _ := trA 16 noFns emptyΓ (ctx after) _ (Alg.act noFns .int) (.top .int) chain
    | throw <| IO.userError "the final action failed inside the chain"
  IO.println "Checked range action inlining into an Int tail after two guards"

/- The then block shadows x with an Int. The following guard and
final else must read the outer Bool, with all three writes retained. -/
#eval show IO Unit from do
  let name (i : Nat) : _root_.Surface.Path := ⟨[⟨"x",⟨i,i+1⟩⟩],⟨i,i+1⟩⟩
  let read (i : Nat) : SExpr := .mk (.path (name i)) ⟨i,i+1⟩
  let localX := Stmt.let_ (.mk (.path (name 11)) ⟨11,12⟩) none
    (.mk (.int 3) ⟨15,16⟩) ⟨7,17⟩
  let yes : Block := .mk [localX] (.mk (.bool false) ⟨18,23⟩) ⟨6,24⟩
  let second := _root_.Surface.Expr.mk (.if_ (read 31) (.mk [] (.mk (.bool true) ⟨34,38⟩) ⟨33,39⟩)
    (some (read 45))) ⟨28,46⟩
  let e := _root_.Surface.Expr.mk (.if_ (read 3) yes (some second)) ⟨0,46⟩
  let st := { actionStart with body := { ctx := .action, scopes := [[("x",.bool,.none)]] } }
  let .ok ((),after) := (Check.stepAt 20 e .bool).run st
    | throw <| IO.userError "a sibling inherited the shadowing Int"
  unless after.tyAt.get? (0,15,16) == some .int &&
      [3,31,45].all (fun i => after.tyAt.get? (0,i,i+1) == some .bool) do
    throw <| IO.userError "lost condition, shadow or final else recording"
  let missing : SExpr := .mk (.if_ (.mk (.bool true) ⟨1,5⟩) yes (some second)) ⟨0,46⟩
  let .error diag := (Check.stepAt 20 missing .bool).run actionStart
    | throw <| IO.userError "a then-local supplied a missing outer binding"
  unless diag.span.lo == 31 do throw <| IO.userError diag.msg
  let .ok _ := trA 16 noFns (emptyΓ.extend "caller.x" .bool)
      ((ctx after).bindVar "x" "caller.x") _ (Alg.act noFns .bool) (.top .bool) e
    | throw <| IO.userError "caller binding lost translating the final else"
  IO.println "Checked sibling scopes and recordings across an else-if chain"

/- The map result narrows at the annotation. Neither operand gets
that expectation and the value operand still records Set<Int>. -/
#eval show IO Unit from do
  let keys : SExpr := .mk (.set [literal]) ⟨13,19⟩
  let vals : SExpr := .mk (.set [.mk (.int 1) ⟨22,23⟩]) ⟨21,24⟩
  let fn : SExpr := .mk (.path ⟨[⟨"maps",⟨8,12⟩⟩],⟨8,12⟩⟩) ⟨8,12⟩
  let want := Check.Ty.set (.map .bool .nat)
  let run := fun name => (Check.exprAt 20
    (.mk (.call fn [.mk none keys,.mk name vals]) ⟨8,25⟩) (some want)).run start
  let .ok (v,u) := run none | throw <| IO.userError "annotated maps rejected"
  unless v.ty == want && u.tyAt.get? (0,13,19) == some (.set .bool) &&
      u.tyAt.get? (0,21,24) == some (.set .int) &&
      u.tyAt.get? (0,8,25) == some (.set (.map .bool .int)) do
    throw <| IO.userError "maps lost an operand recording or applied the expectation too early"
  let .error _ := run (some ⟨"values",default⟩)
    | throw <| IO.userError "maps accepted a named operand"
  IO.println "Checked annotated maps operands and rejected a named argument"

/- A scalar Nat consumes trDest and trAt before the ordinary visit.
A set of Nats also needs the recorded source layout for natMeet. -/
#eval show IO Unit from do
  let x : SExpr := .mk (.int 7) ⟨15,16⟩
  let xs : SExpr := .mk (.set [x]) ⟨14,17⟩
  let .ok (_,scalar) := (Check.exprAt 16 x (some .nat)).run start
    | throw <| IO.userError "scalar Nat check failed"
  let .error "translator: out of fuel" := trDest 2 noFns emptyΓ (ctx scalar) .nat .int x
    | throw <| IO.userError "scalar destination skipped its value visit"
  let .ok _ := trDest 3 noFns emptyΓ (ctx scalar) .nat .int x
    | throw <| IO.userError "scalar Nat destination refused a literal"
  let .ok (_,nested) := (Check.exprAt 16 xs (some (.set .nat))).run start
    | throw <| IO.userError "nested Nat check failed"
  let .ok _ := trDest 16 noFns emptyΓ (ctx nested) (.set .nat) (.set .int) xs
    | throw <| IO.userError "nested Nat destination failed"
  let .error _ := trDest 16 noFns emptyΓ (ctx start) (.set .nat) (.set .int) xs
    | throw <| IO.userError "nested Nat destination lost its recorded source"
  let tuple : SExpr := .mk (.tuple [xs]) ⟨13,18⟩
  let dest := Check.Ty.tuple [.set .nat]
  let .ok (_,one) := (Check.exprAt 20 tuple (some dest)).run start
    | throw <| IO.userError "singleton tuple destination failed to check"
  let .ok _ := trDest 20 noFns emptyΓ (ctx one) dest (.set .int) tuple
    | throw <| IO.userError "singleton tuple lost the inner Nat set layout"
  IO.println "Checked scalar and nested Nat destinations"

/- Scalar projections agree at the public boundary even when the two
endpoints produce different counts as children of the same range. -/
private def keyEndpoint (i : Int) : SExpr := .mk (.int i) ⟨65,66⟩
private def keyRange (i : Int) : SExpr :=
  .mk (.range (.mk (.int 0) ⟨61,62⟩) (keyEndpoint i) true) ⟨61,66⟩

#eval show IO Unit from do
  let read := BodyLimits.enumeration (scanCx (ctx start))
  let .error left := read (keyEndpoint 0)
    | throw <| IO.userError "expected a scalar endpoint"
  let .error right := read (keyEndpoint 9)
    | throw <| IO.userError "expected a second scalar"
  unless left == right do throw <| IO.userError "scalar enumeration distinguished the endpoints"
  for (hi,n) in [(0,1),(9,10)] do
    let .ok (.closed count) := read (keyRange hi)
      | throw <| IO.userError "literal range count missing"
    let .ok ⟨.set .int,t⟩ := tr 12 noFns emptyΓ (ctx start) (keyRange hi)
      | throw <| IO.userError "literal range translation failed"
    let .ok ks := closedElems (Φ := noFns) (Γ := emptyΓ) "maps" .int t.e
      | throw <| IO.userError "literal range did not close"
    unless count == n && ks.length == n do throw <| IO.userError "range count mismatch"
  IO.println "Checked scalar projections and one-key and ten-key ranges"

private def limitCx := ctx { start with
  tyAt := (start.tyAt.insert (0,61,62) .int).insert (0,65,66) .int }

example : Picks.Endpoint limitCx (keyEndpoint 9223372036854775808)
    (Tm.intLit (Φ := noFns) (Γ := emptyΓ) 9223372036854775808) := by
  let s : Span := ⟨65,66⟩
  have raw : limitCx.wantAtRec limitCx.unit s = none := by
    simp [Cx.wantAtRec,limitCx,ctx,Cx.forCall,start,s]
  have ty : limitCx.tyAtRec limitCx.unit s = some .int := by
    simp [Cx.tyAtRec,limitCx,ctx,Cx.forCall,start,s]
  have bv : bvAt limitCx s = none := by unfold bvAt; rw [ty]; rfl
  apply Picks.literalEnd (n := 4) (.direct 9223372036854775808) raw ty
  simp only [trAt]
  rw [tr,raw,bv]
  rfl

#eval show IO Unit from do
  let lo : SExpr := .mk (.int 9223372036854775807) ⟨61,62⟩
  let hi := keyEndpoint 9223372036854775808
  for incl in [false,true] do
    let keys : SExpr := .mk (.range lo hi incl) ⟨61,66⟩
    let .ok ⟨.set .int,dom⟩ := tr 12 noFns emptyΓ limitCx keys
      | throw <| IO.userError "endpoint translation failed"
    let source := BodyLimits.enumeration (scanCx limitCx) keys
    let target := closedElems (Φ := noFns) (Γ := emptyΓ) "maps" .int dom.e
    let .ok (.fallback _) := source | throw <| IO.userError "upper overflow escaped observation"
    let .error _ := target | throw <| IO.userError "upper overflow disappeared during folding"
  let negative := fun (i : Int) (s : Span) =>
    (Expr.mk (.unary .neg (.mk (.int i) default)) s)
  for (i,valid) in [((9223372036854775808 : Int),false),(9223372036854775807,true)] do
    let keys : SExpr := .mk (.range (negative i ⟨61,62⟩)
      (negative (i-1) ⟨65,66⟩) false) ⟨61,66⟩
    let .ok ⟨.set .int,dom⟩ := tr 12 noFns emptyΓ limitCx keys
      | throw <| IO.userError "negated endpoint translation failed"
    let source := BodyLimits.enumeration (scanCx limitCx) keys
    let target := closedElems (Φ := noFns) (Γ := emptyΓ) "maps" .int dom.e
    match valid, source, target with
    | true, .ok (.closed 1), .ok [key] =>
      unless key.e == .intLit (-i) do throw <| IO.userError "wrong key for checked negation"
    | false, .ok (.fallback _), .error _ => pure ()
    | _, _, _ => throw <| IO.userError "negated endpoint overflow disagreed"
  IO.println "Checked exclusive and inclusive endpoints at 2^63 and a negated lower limit"

/- The resolution belongs to the path inside the expression. Test
ordinary and instance recordings with a nonzero atom base. -/
#eval show IO Unit from do
  let named := fun (name : String) (atPos : Nat) =>
    let sp : Span := ⟨atPos,atPos+1⟩
    Expr.mk (.path ⟨[⟨name,sp⟩],sp⟩) ⟨atPos-1,atPos+2⟩
  let green := named "G" 11
  let keys : SExpr := .mk (.set [green,named "R" 15,named "G" 19]) ⟨9,22⟩
  for mono in [false,true] do
    let st := { start with
      body := { ctx := .const true }, inMono := mono
      types := #[⟨"Other",.atoms ["X"]⟩,⟨"Color",.atoms ["R","G"]⟩]
      typeUnits := #[0,0]
      atoms := (start.atoms.insert "G" [(1,1)]).insert "R" [(1,0)] }
    let .ok (_,recorded) := (Check.exprAt 12 keys none).run st
      | throw <| IO.userError "checker rejected the model-constant atom set"
    let some (.atom 1 1) := if mono then recorded.monoRes.get? ("test",0,11,12)
                            else recorded.resAt.get? (0,11,12)
      | throw <| IO.userError "checker did not record G at the path span"
    let c := ctx { recorded with atomBases := [(["R","G"],7)] }
    let .ok (.atom 1 1) := BodyLimits.observe 999 (scanCx c) [] none green
      | throw <| IO.userError "atom observation lost its owner or index"
    let missing := named "G" 31
    let .error .unknown := BodyLimits.observe 999 (scanCx c) [] none missing
      | throw <| IO.userError "scanner reused an atom resolution at an unrecorded path"
    let .error _ := trAt 12 noFns emptyΓ c .atom missing
      | throw <| IO.userError "translator accepted an atom without a path resolution"
    let .ok (.closed 2) := BodyLimits.enumeration (scanCx c) keys
      | throw <| IO.userError "scanner did not count the two distinct atoms"
    let .ok ⟨.set .atom,dom⟩ := tr 12 noFns emptyΓ c keys
      | throw <| IO.userError "checked atom set failed to translate"
    let .ok [a,b] := closedElems (Φ := noFns) (Γ := emptyΓ) "maps" .atom dom.e
      | throw <| IO.userError "translated atom keys did not close with two members"
    unless a.e == .atomLit 7 && b.e == .atomLit 8 do
      throw <| IO.userError "atom keys used the wrong base or index"
  IO.println "Checked ordinary and instance atom keys with a nonzero base"

private def scalarCx := Picks.constantCx (ctx { start with
    units := #[default,default]
    tyAt := (start.tyAt.insert (1,14,18) .bool).insert (1,13,19) (.set .bool) }) "leaf::K" 1

example : Picks.ScalarInitializer scalarCx (.set .bool) .bool
    (.mk (.set [literal]) ⟨13,19⟩) := by
  have read : scalarCx.tyAtRec 1 ⟨13,19⟩ = some (.set .bool) := by
    simp [scalarCx,Picks.constantCx,Cx.tyAtRec,ctx,Cx.forCall,start]
  refine ⟨rfl,rfl,.inr (.inl rfl),[literal],⟨13,19⟩,rfl,?_,?_,?_,?_⟩
  · simp [scalarCx,Picks.constantCx,Cx.wantAtRec,ctx,Cx.forCall,start]
  · have eq : scalarCx.tyAtRec scalarCx.unit ⟨13,19⟩ = some (.set .bool) := read
    simp only [Cx.tyAt,Cx.checkTy,eq]
    rfl
  · change (scalarCx.tyAtRec 1 ⟨13,19⟩).any Check.isBv = false
    rw [read]
    rfl
  · intro e mem
    obtain rfl := List.mem_singleton.mp mem
    refine .literal (.bool ?_ ?_)
    · simp [scalarCx,Picks.constantCx,Cx.wantAtRec,ctx,Cx.forCall,start]
    · change (scalarCx.tyAtRec 1 ⟨14,18⟩).any Check.isBv = false
      simp [scalarCx,Picks.constantCx,Cx.tyAtRec,ctx,Cx.forCall,start,Std.HashMap.getElem_insert,Check.isBv]

example (c : Cx) (e : SExpr) : ¬ Picks.ScalarInitializer c (.set .nat) .int e :=
  fun h => Bool.noConfusion h.1

/- The reader and initializer have separate recording units.
Only the initializer's unit resolves the repeated B → C chain. -/
#eval show IO Unit from do
  let home := { (default : Check.SrcUnit) with pre := "leaf::" }
  let root := { (default : Check.SrcUnit) with uses := [("lib",1)] }
  let ty := fun (x : String) (args : List TypeExpr) =>
    TypeExpr.mk (.path ⟨[⟨x,default⟩],default⟩ args) default
  let bool := ty "Bool" []
  let atC : SExpr := .mk (.path ⟨[⟨"C",⟨50,51⟩⟩],⟨50,51⟩⟩) ⟨49,52⟩
  let leaf : ConstItem := ⟨⟨"C",default⟩,bool,some literal,default⟩
  let flag : ConstItem := ⟨⟨"B",default⟩,bool,some atC,default⟩
  let atB := fun (pos : Nat) => Expr.mk (.path ⟨[⟨"B",⟨pos,pos+1⟩⟩],⟨pos,pos+1⟩⟩) ⟨pos,pos+1⟩
  let value : SExpr := .mk (.set [atB 40,atB 43]) ⟨39,45⟩
  let item : ConstItem := ⟨⟨"K",default⟩,ty "Set" [bool],some value,default⟩
  let defs := ((start.consts.insert "leaf::C" ⟨leaf,1,some literal,1,false⟩).insert
    "leaf::B" ⟨flag,1,some atC,1,false⟩).insert
    "leaf::K" ⟨item,1,some value,1,false⟩
  let base := { start with units := #[root,home], cur := 1, consts := defs }
  let .ok (_,first) := (Check.exprAt 16 literal (some .bool)).run base
    | throw <| IO.userError "Bool initializer failed"
  let .ok (_,middle) := (Check.exprAt 16 atC (some .bool)).run first
    | throw <| IO.userError "nested initializer failed"
  let .ok (_,second) := (Check.exprAt 24 value (some (.set .bool))).run middle
    | throw <| IO.userError "set initializer failed"
  let keys : SExpr := .mk (.path ⟨[⟨"lib",⟨10,13⟩⟩,⟨"K",⟨15,16⟩⟩],⟨10,16⟩⟩) ⟨9,17⟩
  let .ok (_,recorded) := (Check.exprAt 24 keys none).run { second with cur := 0 }
    | throw <| IO.userError "imported constant failed"
  let c := ctx recorded
  let .error .unknown := BodyLimits.observe 999 (scanCx c) [] none value
    | throw <| IO.userError "caller unexpectedly resolved the initializer's names"
  let localCx := scanCx { c with unit := 1 }
  let .error .unknown := BodyLimits.observe 2 localCx [] none (atB 40)
    | throw <| IO.userError "nested read skipped a scanner step"
  let .ok (.bool true) := BodyLimits.observe 3 localCx [] none (atB 40)
    | throw <| IO.userError "nested read lost the leaf value"
  let .ok (.closed 1) := BodyLimits.enumeration (scanCx c) keys
    | throw <| IO.userError "imported constant did not count one distinct key"
  let .ok ⟨.set .bool,dom⟩ := tr 24 noFns emptyΓ c keys
    | throw <| IO.userError "imported set failed to translate"
  let .ok [a] := closedElems (Φ := noFns) (Γ := emptyΓ) "maps" .bool dom.e
    | throw <| IO.userError "imported keys did not close to a singleton"
  unless a.e == .boolLit true do throw <| IO.userError "imported key lost its value"
  let .error _ := tr 24 noFns emptyΓ { c with consts := ["leaf::K"] } keys
    | throw <| IO.userError "recursive set lookup was accepted"
  let .error _ := tr 24 noFns emptyΓ { c with consts := ["leaf::C"] } keys
    | throw <| IO.userError "nested lookup lost the caller's constant stack"
  IO.println "Checked imported map keys and constant stack exclusion"

/- Closed maps allocate one pick per key. A symbolic domain uses a
single map-valued choice. All four continuations read the bound map. -/
#eval show IO Unit from do
  let st := { start with tyAt :=
    (start.tyAt.insert (0,10,26) (.set .bool)).insert (0,30,38) (.set .bool) }
  let c := { ctx st with self := some "domain" }
  let m := Ty.map .bool .bool
  let run := fun keys => trOneOfMaps 24 noFns (emptyΓ.extend "domain" (.set .bool))
    c _ (Alg.act noFns m) "m" keys (.mk (.set [literal]) ⟨30,38⟩) fun Δ _ => do
      return Ta.ret (← varAt (Γ := Δ) (c.name "m") m)
  let .ok ⟨.oneOf a _ (.oneOf b _ (.letAct x _ (.ret (.var y)))),_⟩ :=
      run (.mk (.set [literal,.mk (.bool false) ⟨20,25⟩]) ⟨10,26⟩)
    | throw <| IO.userError "two map keys did not produce two picks"
  unless a != b && x == y && x == c.name "m" do
    throw <| IO.userError "map choice lost a pick or the result binder"
  let repeated : SExpr := .mk (.set [literal,.mk (.bool true) ⟨20,25⟩]) ⟨10,26⟩
  let .ok (.closed 1) := BodyLimits.enumeration (scanCx c) repeated
    | throw <| IO.userError "repeated true keys were charged twice"
  let .ok ⟨.oneOf _ _ (.letAct k _ (.ret (.var result))),_⟩ := run repeated
    | throw <| IO.userError "repeated keys did not produce exactly one pick"
  unless k == result && k == c.name "m" do
    throw <| IO.userError "repeated keys lost the result binder"
  let .ok ⟨.letAct _ _ (.ret _),_⟩ := run (.mk (.set []) ⟨10,26⟩)
    | throw <| IO.userError "empty map domain introduced a pick"
  let .ok ⟨.oneOf x _ (.ret (.var y)),_⟩ := run (.mk .selfValue ⟨10,26⟩)
    | throw <| IO.userError "symbolic domain did not choose a map"
  unless x == y do throw <| IO.userError "symbolic map binder was lost"
  IO.println "Checked empty, repeated, distinct and symbolic map choices"

private def plan (c : Cx) (step : Bool) : PRes noFns :=
  let v : Open noFns pairTy := fun _ => do
    (← varAt (c.temp "l") pairTy).at? pairTy "a tuple"
  let slots := { c.deeper with
    locals := if step then ("(step)", c.temp "l") :: c.locals else c.locals }
  ⟨trueO,true,[
    ⟨c.name "a",.bool,fieldO [.bool,.bool] 0 v .bool⟩,
    ⟨c.name "b",.bool,fieldO [.bool,.bool] 1 v .bool⟩],
    ((slots.bindVar "(tuple)" (c.temp "l")).bind "a").bind "b"⟩
private def env (c : Cx) := letEnv (plan c false).lets (emptyΓ.extend (c.temp "l") pairTy)
private def afterPair (step : Bool) : St :=
  { start with body := { ctx := if step then .action else .fn
                         scopes := [[("b",.bool,.none),("a",.bool,.none),("(tuple)",pair,.none)] ++
                           (if step then [("(step)",pair,.none)] else [])] } }

theorem tuplePlan (st : St) (step : Bool) :
    PatternChild noFns (ctx st) 8 pairPat pair pairTy (plan (ctx st) step) step ∧
    Ready (plan (ctx st) step).lets (emptyΓ.extend ((ctx st).temp "l") pairTy) ∧
    Post st (afterPair step) (env (ctx st)) (plan (ctx st) step).cx := by
  refine ⟨⟨?_,rfl⟩,?_,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · cases step <;> simp [pairPat,matchBinding,bindingWrites,pair,pairTy,
      Bind.bind,Except.bind,pure,Except.pure,Cx.lay,Front.lay,Front.layDepth] <;> rfl
  · have get (Δ : TyEnv) (hit : Δ ((ctx st).temp "l") = some pairTy) :
        ∃ t : Tm noFns Δ pairTy, varAt ((ctx st).temp "l") pairTy = .ok t := by
      unfold varAt Tm.var
      split <;> rename_i h <;> rw [hit] at h <;> cases h
      simp [Bind.bind,Except.bind,STm.at,Tm.at?,Tm.cast,pure,Except.pure]
    obtain ⟨u,left⟩ := get (emptyΓ.extend ((ctx st).temp "l") pairTy) (by simp [TyEnv.extend])
    obtain ⟨v,right⟩ := get ((emptyΓ.extend ((ctx st).temp "l") pairTy).extend
      ((ctx st).name "a") .bool) (by simp [TyEnv.extend,Cx.temp_ne_name])
    simp [Ready,plan,fieldO,Tm.field,left,right,Tm.at?,STm.at,Tm.cast,
      Bind.bind,Except.bind,pure,Except.pure]
  · intro h; contradiction
  · have slot : env (ctx st) ((ctx st).temp "l") = some pairTy := by
      simp [env,plan,letEnv,TyEnv.extend,Cx.temp_ne_name]
    intro name t info hit
    by_cases a : name = "a"
    · subst name
      change some (Check.Ty.bool,Check.Opaque.none) = some (t,info) at hit
      cases hit
      exact ⟨(ctx st).name "a",.bool,.inl rfl,rfl,rfl⟩
    by_cases b : name = "b"
    · subst name
      change some (Check.Ty.bool,Check.Opaque.none) = some (t,info) at hit
      cases hit
      exact ⟨(ctx st).name "b",.bool,.inl rfl,rfl,rfl⟩
    by_cases tuple : name = "(tuple)"
    · subst name
      change some (pair,Check.Opaque.none) = some (t,info) at hit
      cases hit
      exact ⟨(ctx st).temp "l",pairTy,.inl rfl,rfl,slot⟩
    cases step
    · simp [afterPair,List.lookup,beq_eq_false_iff_ne.mpr a,
        beq_eq_false_iff_ne.mpr b,beq_eq_false_iff_ne.mpr tuple] at hit
    · by_cases action : name = "(step)"
      · subst name
        change some (pair,Check.Opaque.none) = some (t,info) at hit
        cases hit
        exact ⟨(ctx st).temp "l",pairTy,.inl rfl,rfl,slot⟩
      simp [afterPair,List.lookup,beq_eq_false_iff_ne.mpr a,beq_eq_false_iff_ne.mpr b,
        beq_eq_false_iff_ne.mpr tuple,beq_eq_false_iff_ne.mpr action] at hit

theorem tupleMissing (step : Bool) (st : St) :
    ¬ Post st (afterPair step) emptyΓ (plan (ctx st) step).cx := by
  intro post
  obtain ⟨x,τ,_,_,bad⟩ := post.frame.scope.visible "a" .bool .none
    (by cases step <;> rfl)
  contradiction

theorem tupleCheck (step : Bool) :
    (do
      if step then Check.bind "(step)" pair
      Check.letPatternAt 7 pairPat pair .none).run
      { start with body := { ctx := if step then .action else .fn } } = .ok ((),afterPair step) := by
  cases step <;> simp [Check.letPatternAt,pairPat] <;> rfl

/-- Different checker and translator budgets. In particular this also
covers reading the synthetic slot and names outside the pattern. -/
theorem pairReads (st : St) (name : String) :
    BodyBindings.SameRead start (afterPair false) (ctx st).deeper (plan (ctx st) false).cx
      (BodyBindings.origins pairPat) name := by
  have pat : (Check.letPatternAt 7 pairPat pair .none).run start = .ok ((),afterPair false) :=
    tupleCheck false
  exact BodyBindings.valueReads (s := start) rfl pat (tuplePlan st false).1.matched name

private def pairRecord (step : Bool) : St :=
  if step then { actionStart with resAt := start.resAt.insert (0,13,17) (.fn "take") }
  else { start with tyAt := start.tyAt.insert (0,13,26) pair }

theorem tupleMove (step : Bool) :
    Move emptyΓ (ctx (pairRecord step)) (if step then 7 else 6) (afterPair step) step (pairStmt step) 2
      (env (ctx (pairRecord step))) (plan (ctx (pairRecord step)) step).cx := by
  have pat := (tuplePlan (pairRecord step) step).1
  cases step
  · refine .pattern (t := pair) (σ := pairTy) (r := plan (ctx (pairRecord false)) false)
      (by simp [pairPat,Simple]) (by intro h; contradiction) ?_ ?_ pat.matched pat.total
    · simp [Cx.checkTy,Cx.tyAtRec,ctx,Cx.forCall,pairRecord,start,pairExpr,
        Expr.sp,pure,Except.pure]
    · simp [pair,pairTy,Front.lay,Front.layAll,Front.layDepth]
  · refine .bound (key := "take") (recv := none) (args := []) (f := takeFn)
      (home := 0) (params := []) (t := pair) (σ := pairTy) (Δ := emptyΓ)
      (r := plan (ctx (pairRecord true)) true) (by simp [Draw,Simple,pairPat]) ?_ ?_ ?_
      pat.matched pat.total (fun _ _ => rfl)
    · simp [calledAction,callExpr,Cx.resAtRec,ctx,Cx.forCall,pairRecord,actionStart,start,takeFn]
      rfl
    · simp [actionOf,ctx,Cx.forCall,pairRecord,actionStart,start,pure,Except.pure]
    · simp [Cx.lay,pair,pairTy,Front.lay,Front.layAll,Front.layDepth,pure,Except.pure]


/- A let wildcard binds "_". A require-let wildcard leaves locals alone. -/
private def wild : Pattern := .mk .wild ⟨4,5⟩
private def wildStmt : SStmt := .let_ wild none literal ⟨0,19⟩
private def afterWild : St :=
  { start with body := { ctx := .fn, scopes := [[("_",.bool,.none)]] } }
private def wildPlan (c : Cx) : PRes noFns :=
  ⟨trueO,true,[⟨c.name "_",.bool,fun _ => varAt (c.temp "l") .bool⟩], c.deeper.bind "_"⟩
private def wildEnv (c : Cx) := letEnv (wildPlan c).lets (emptyΓ.extend (c.temp "l") .bool)
private def recorded : St :=
  { start with
    tyAt := ((start.tyAt.insert (0,30,34) .bool).insert (0,20,21) .bool).insert (0,14,18) .bool
    resAt := start.resAt.insert (0,20,21) (.const "K")
    consts := start.consts.insert "K" ⟨default,0,some (.mk (.bool true) ⟨30,34⟩),0,false⟩ }

theorem wildPost (st : St) (read : (ctx st).checkTy literal.sp = .ok .bool) :
    Move emptyΓ (ctx st) 6 afterWild false wildStmt 2 (wildEnv (ctx st)) ((ctx st).deeper.bind "_") ∧
    Post st afterWild (wildEnv (ctx st)) ((ctx st).deeper.bind "_") := by
  constructor
  · refine .pattern (r := wildPlan (ctx st)) (σ := .bool) (by simp [Simple,wild])
      (by intro bad; contradiction) read ?_ ?_ rfl
    · simp [Front.lay,Front.layDepth]
    · simp [wild,matchBinding,bindingWrites,Bind.bind,Except.bind,pure,Except.pure]
      rfl
  · refine ⟨rfl,rfl,rfl,rfl,rfl,fun h => by contradiction,?_⟩
    intro name t info hit
    by_cases h : name = "_"
    · subst name
      change some (Check.Ty.bool,Check.Opaque.none) = some (t,info) at hit
      cases hit
      exact ⟨(ctx st).name "_",.bool,.inl rfl,rfl,rfl⟩
    simp [afterWild,List.lookup,beq_eq_false_iff_ne.mpr h] at hit

theorem noCycle (st m : St) (j : Nat) (step : Bool) (stmt : SStmt) (cost : Nat) (Δ : TyEnv)
    (next : Cx) :
    ¬ Move emptyΓ (ctx st) j m step stmt cost Δ {next with consts := ["K"]} := by
  intro move
  have bad := congrArg Cx.consts (moveCaller move)
  change ["K"] = [] at bad
  contradiction

theorem wildRead : (ctx recorded).checkTy literal.sp = .ok .bool := by
  simp [Cx.checkTy,Cx.tyAtRec,ctx,Cx.forCall,recorded,start,literal,Expr.sp,pure,Except.pure]

theorem matchMove :
    Move emptyΓ (ctx recorded) 7 start true (.requireLet wild literal default) 1
      (emptyΓ.extend ((ctx recorded).temp "l") .bool) (ctx recorded).deeper := by
  refine .matching (r := (⟨trueO,true,[],(ctx recorded).deeper⟩ : PRes noFns))
    (σ := .bool) wildRead ?_ ?_
  · simp [Front.lay,Front.layDepth]
  · simp [wild,matchPat,pure,Except.pure]

private def useName (name : String) (sp : Span) : SExpr :=
  .mk (.path ⟨[⟨name,sp⟩],sp⟩) sp

private def userPat (name : String) : Pattern :=
  .mk (.path ⟨[⟨name,⟨4,11⟩⟩],⟨4,11⟩⟩) ⟨4,11⟩
private def userStmt (name : String) : SStmt :=
  .let_ (userPat name) (some (.mk (.path ⟨[⟨"Bool",⟨12,16⟩⟩],⟨12,16⟩⟩ []) ⟨12,16⟩))
    (.mk (.bool true) ⟨19,23⟩) ⟨0,24⟩
private def project (name : String) : SExpr :=
  .mk (.component (useName name ⟨28,35⟩) 0 ⟨36,37⟩) ⟨28,37⟩

private def checkTail (heads : List SStmt) (tail : SExpr) : IO Unit := do
  let .ok (_,st) := (values 16 (some .bool) heads tail).run start
    | throw (IO.userError "value block rejected by checker")
  match trBlock 16 noFns emptyΓ (ctx st) heads tail with
  | .ok ⟨.bool,_⟩ => pure ()
  | .error msg => throw (IO.userError msg)
  | _ => throw (IO.userError "expected a Boolean block")

private def checkBound (tail : SExpr) : IO Unit := do
  let rhs : SExpr := .mk (.tuple [.mk (.bool true) ⟨41,45⟩,.mk (.bool false) ⟨47,52⟩]) ⟨40,53⟩
  let f := { takeFn with body := .mk [] rhs ⟨39,54⟩ }
  let .ok (_,callee) := (Check.exprAt 16 rhs (some pair)).run
      { actionStart with within := some "take", fnDefs := start.fnDefs.insert "take" (f,0) }
    | throw (IO.userError "tuple result rejected by checker")
  let .ok (_,st) := (steps 16 .bool [pairStmt true] tail).run
      { callee with within := some "test" }
    | throw (IO.userError "action block rejected by checker")
  let .error msg := trBlockA 24 noFns emptyΓ (ctx st) _ (Alg.act noFns .bool) (.top .bool)
      [pairStmt true] tail | pure ()
  throw (IO.userError msg)

private def checkShadowing : IO Unit := do
  -- A component can shadow the checker's preceding slot.
  let shadow : Pattern := .mk (.tuple [userPat "(tuple)",.mk .wild ⟨12,13⟩]) ⟨3,14⟩
  checkTail [.let_ shadow none pairExpr ⟨0,27⟩] (useName "(tuple)" ⟨28,35⟩)
  -- The latest subtuple is (Bool, Bool). Its parent has a tuple in position zero.
  let nested : Pattern := .mk (.tuple [pairPat,.mk .wild ⟨11,12⟩]) ⟨3,13⟩
  let rhs : SExpr := .mk (.tuple [pairExpr,.mk (.bool false) ⟨40,45⟩]) ⟨12,46⟩
  checkTail [.let_ nested none rhs ⟨0,47⟩] (project "(tuple)")

private def checkSlotOverSource : IO Unit := do
  -- Projecting requires the new tuple slot. The earlier source local is a Bool.
  let sp : Span := ⟨0,1⟩
  let source : Pattern := .mk (.path ⟨[⟨"(tuple)",sp⟩],sp⟩) sp
  checkTail [.let_ source none (.mk (.bool false) ⟨2,3⟩) ⟨0,3⟩,
             .let_ pairPat none pairExpr ⟨3,27⟩] (project "(tuple)")

/-- A tuple let shadows an older local even when the new name is a
constructor. The identical path in a guard must test the tag instead. -/
private def checkConstructorShadow : IO Unit := do
  let st : St := { start with
    types := #[⟨"V",.variant [⟨"Wrap",[]⟩,⟨"Other",[]⟩]⟩]
    ctors := start.ctors.insert "Wrap" [(0,0)]
    body := { ctx := .fn, scopes := [[("Wrap",.bool,.none)]] } }
  let c := (ctx st).bindVar "Wrap" "old"
  let name := userPat "Wrap"
  let pat : Pattern := .mk (.tuple [.mk (.tuple [name,wild]) default,wild]) default
  let ty : Check.Ty := .tuple [.tuple [.def_ 0,.bool],.bool]
  let .ok layout := c.lay ty | throw (IO.userError "missing nested tuple layout")
  let .ok tag := c.lay (.def_ 0) | throw (IO.userError "missing variant layout")
  let .ok (_,post) := (Check.letPatternAt 8 pat ty .none).run st
    | throw (IO.userError "checker rejected the nested Wrap binding")
  let .ok (some (.def_ 0,_),_) := (Check.lookup "Wrap").run post
    | throw (IO.userError "the suffix still reads the old Bool")
  let .ok (.ctor 0 [],_) := (Check.patternAt 8 name (.def_ 0) none).run post
    | throw (IO.userError "checker rebound Wrap in a guard")
  let root := c.temp "l"
  let env := (emptyΓ.extend "old" .bool).extend root layout
  for bound in [false,true] do
    let .ok r := matchBinding (Φ := noFns) 8 c.deeper bound root pat ty layout
      | throw (IO.userError "translator rejected the nested Wrap binding")
    let some x := r.cx.locals.lookup "Wrap" | throw (IO.userError "lost Wrap")
    let .ok _ := wrapLets r.lets env (fun _ => varAt x tag)
      | throw (IO.userError "suffix cannot read the new Wrap at the variant type")
    let .ok guard := matchPat (Φ := noFns) .testing 8 r.cx name (.def_ 0) tag (fun _ => varAt x tag)
      | throw (IO.userError "guard failed to recognize Wrap")
    let .ok _ := wrapLets r.lets env guard.cond
      | throw (IO.userError "the guard cannot read the newly bound variant")
    unless !guard.isTrue && guard.lets.isEmpty && guard.cx.locals == r.cx.locals do
      throw (IO.userError "guard rebound Wrap instead of testing its tag")

private def checkEmptyTuple : IO Unit := do
  let p : Pattern := .mk (.tuple []) default
  let .ok (_,post) := (Check.letPatternAt 4 p (.tuple []) .none).run start
    | throw (IO.userError "checker rejected the empty tuple binding")
  let .ok (some (.tuple [],_),_) := (Check.lookup "(tuple)").run post
    | throw (IO.userError "empty tuple lost its checker slot")
  let c := ctx post
  let root := c.temp "l"
  for bound in [false,true] do
    let .ok r := matchBinding (Φ := noFns) 4 c.deeper bound root p (.tuple []) (Front.tupTy [])
      | throw (IO.userError "translator rejected the empty tuple binding")
    unless r.lets.isEmpty && r.cx.locals.lookup "(tuple)" == some root &&
        r.cx.locals.lookup "(step)" == (if bound then some root else none) do
      throw (IO.userError "wrong suffix aliases for the empty tuple")

/-- Check source writes in order and the target locals and lets that survive
into the continuation. An existing Wrap must lose to the nested tuple write. -/
private def checkBindingModes : IO Unit := do
  checkTail [wildStmt] (useName "_" ⟨28,29⟩)
  checkBound (useName "a" ⟨28,29⟩)
  let st := { start with
    types := #[⟨"V",.variant [⟨"Wrap",[]⟩,⟨"Empty",[]⟩]⟩,⟨"Box",.struct [⟨"pair",pair⟩]⟩]
    typeUnits := #[0,0]
    names := start.names.insert "Box" (.def_ 1)
    ctors := start.ctors.insert "Wrap" [(0,0)] }
  let c := (ctx st).bindVar "Wrap" "previous"
  let root := c.temp "l"
  let check (s : St) (p : Pattern) (t : Check.Ty) (locals : List String)
      (lets : List Var) : IO (PRes noFns) := do
    let .ok (_,after) := (Check.letPatternAt 12 p t .none).run s
      | throw (IO.userError "checker rejected the binding")
    let .ok ty := c.lay t | throw (IO.userError "binding has no layout")
    let .ok r := matchBinding (Φ := noFns) 12 c false root p t ty
      | throw (IO.userError "translator rejected the binding")
    unless after.body.scopes.map (·.map Prod.fst) == [locals] &&
        r.cx.locals.map Prod.fst == locals ++ ["Wrap"] && r.lets.map (·.x) == lets do
      throw (IO.userError s!"wrong binding order for {locals}")
    return r
  let empty ← check st (.mk (.tuple []) default) (.tuple []) ["(tuple)"] []
  unless empty.cx.locals.lookup "(tuple)" == some root do
    throw (IO.userError "empty tuple lost the root slot")
  let nested : Pattern := .mk (.tuple [.mk (.tuple [userPat "Wrap",wild]) default,wild]) default
  let t : Check.Ty := .tuple [.tuple [.def_ 0,.bool],.bool]
  let r ← check st nested t ["_","_","Wrap","(tuple)","(tuple)"]
    [c.temp "tuple",c.name "Wrap",c.name "_",c.name "_"]
  unless r.cx.locals.lookup "Wrap" == some (c.name "Wrap") do
    throw (IO.userError "old Wrap survived the nested binding")
  let .ok ty := c.lay (.def_ 0) | throw (IO.userError "missing variant layout")
  let .ok test := matchPat (Φ := noFns) .testing 12 r.cx (userPat "Wrap") (.def_ 0) ty
      (fun _ => varAt (c.name "Wrap") ty) | throw (IO.userError "Wrap guard rejected")
  unless !test.isTrue && test.lets.isEmpty && test.cx.locals == r.cx.locals do
    throw (IO.userError "guard rebound Wrap instead of testing the constructor")
  let box : Pattern := .mk (.named ⟨[⟨"Box",default⟩],default⟩
    [(⟨"pair",default⟩,some pairPat)] false) default
  let .error _ := (Check.letPatternAt 12 box (.def_ 1) .none).run st
    | throw (IO.userError "ordinary recording enabled struct lets")
  let _ ← check { st with structLets := true } box (.def_ 1) ["b","a","(tuple)"]
    [c.temp "tuple",c.name "a",c.name "b"]
  IO.println "Checked wildcard, empty tuple, Wrap shadowing and nested struct bindings"

private def checkMapKey : IO Unit := do
  let binder (x : String) (i : Nat) : Binder :=
    let sp : Span := ⟨i,i+1⟩
    .mk (.mk (.path ⟨[⟨x,sp⟩],sp⟩) sp)
      (.in_ (.mk (.set [.mk (.bool true) ⟨i+3,i+7⟩]) ⟨i+2,i+8⟩)) ⟨i,i+8⟩
  let key : SExpr := .mk (.tuple [useName "a" ⟨2,3⟩,useName "b" ⟨4,5⟩]) ⟨1,6⟩
  let e : SExpr := .mk (.mapOf key (project "(key)") [binder "a" 40,binder "b" 50]) ⟨0,60⟩
  let .ok (_,st) := (Check.exprAt 32 e none).run start
    | throw (IO.userError "tuple map key rejected by checker")
  match tr 32 noFns emptyΓ (ctx st) e with
  | .ok ⟨.map _ .bool,_⟩ => pure ()
  | .error msg => throw (IO.userError msg)
  | _ => throw (IO.userError "expected a Boolean map value")

private def sourceMid (x : String) : St :=
  { start with body := { ctx := .fn, scopes := [[(x,.bool,.none)]] } }

/-- The same obligations hold for every graph identifier, including
a source name that shadows a slot. -/
theorem sourceBool (x : String) :
    Frame (sourceMid x) (emptyΓ.extend ((ctx start).name x) .bool) ((ctx start).bind x) ∧
    ¬ Frame (sourceMid x) (emptyΓ.extend ((ctx start).name x) .int) ((ctx start).bind x) := by
  constructor
  · refine ⟨rfl,rfl,rfl,rfl,fun h => by contradiction,?_⟩
    intro name t info hit
    by_cases same : name = x
    · subst name
      simp [sourceMid,List.lookup] at hit
      obtain ⟨rfl,rfl⟩ := hit
      exact ⟨(ctx start).name x,.bool,.inl (by simp [Cx.bind,Cx.bindVar]),
        rfl,by simp [TyEnv.extend]⟩
    simp [sourceMid,List.lookup,beq_eq_false_iff_ne.mpr same] at hit
  · intro frame
    obtain ⟨v,τ,localName,lay,lookup⟩ := frame.scope.visible x .bool .none
      (by simp [sourceMid,List.lookup])
    simp [Cx.bind,Cx.bindVar] at localName
    change some Ty.bool = some τ at lay
    cases lay
    simp [TyEnv.extend,← localName] at lookup

theorem namedSlotMove :
    Move emptyΓ (ctx start) 6 (sourceMid "(tuple)") false (userStmt "(tuple)") 1
      (emptyΓ.extend ((ctx start).name "(tuple)") .bool) ((ctx start).bind "(tuple)") :=
  .name (by intro bad; contradiction) (by intro bad; contradiction) (sourceBool "(tuple)").1.scope

/-- No ordinary annotated edge can silently choose an integer for this
Boolean, even when the caller supplies a different target environment. -/
theorem namedSlotLayout {Δ c}
    (move : Move emptyΓ (ctx start) 6 (sourceMid "(tuple)") false (userStmt "(tuple)") 1 Δ c) :
    Δ ((ctx start).name "(tuple)") = some .bool := by
  cases move with
  | name _ _ scope =>
    obtain ⟨v,τ,localName,lay,lookup⟩ := scope.visible "(tuple)" .bool .none rfl
    simp [Cx.bind,Cx.bindVar] at localName
    change some Ty.bool = some τ at lay
    cases lay
    rw [← localName] at lookup
    exact lookup

/-- Keeping the components alone loses a checker-visible tuple read. -/
theorem missingSlot (st : St) (step : Bool) :
    ¬ Scope (afterPair step) (env (ctx st)) (((ctx st).deeper.bind "a").bind "b") := by
  intro scope
  obtain ⟨v,τ,bound,_⟩ := scope.visible "(tuple)" pair .none rfl
  have miss : (((ctx st).deeper.bind "a").bind "b").locals.lookup "(tuple)" = none := rfl
  simp [miss] at bound

/-- Two requested predicates can have different path spans and a single
dispatch. Graph replay at one and state replay at the other must enter
the same scope, without a lookup or replay premise from the caller. -/
theorem repeatedEntry {g m} {st : St} {rs : BodyLimits.RequestRoots st} {r r' c c'}
    (hc : Check.checkModel g m true = .ok st) (selected : BodyLimits.roots st = .ok rs)
    (left : Requested rs false r c) (right : Requested rs false r' c')
    (same : r.key = r'.key) :
    ∃ b, Entry rs false r b c (.graph g m) ∧ Entry rs false r' b c' := by
  obtain ⟨x,graph,replay,_⟩ := selectedEntries hc selected left
  obtain ⟨y,_,other,_⟩ := selectedEntries hc selected right
  obtain ⟨s,_,a,_,_,_,_,first,_⟩ := replay.block
  obtain ⟨t,_,b,_,_,_,_,second,_⟩ := other.block
  rw [same] at a
  rw [entryUnique a b] at first
  have eq := (Prod.mk.inj (Except.ok.inj (first.symm.trans second))).2
  exact ⟨x,graph,eq.symm ▸ other⟩

/- Exercise actual recorded checks as well as the local proof fixtures. -/
#eval show IO Unit from do
  for x in ["(tuple)","(step)","(key)"] do
    checkTail [userStmt x] (useName x ⟨28,35⟩)
  checkTail [pairStmt false] (project "(tuple)")
  checkBound (project "(tuple)")
  checkBound (project "(step)")
  checkShadowing
  checkBindingModes
  checkSlotOverSource
  checkConstructorShadow
  checkEmptyTuple
  checkMapKey
  for step in [false,true] do
    let .ok (_,m) := checkPair step | throw (IO.userError "tuple head rejected")
    let names := m.body.scopes.map (·.map Prod.fst)
    unless names == (afterPair step).body.scopes.map (·.map Prod.fst) do
      throw (IO.userError s!"unexpected tuple locals {names}")
    if step then
      let some ("take",none,[]) := calledAction (ctx m) callExpr
        | throw (IO.userError "bound tuple action was not recorded")
      let .ok (_,_,[],.tuple [.bool,.bool]) := actionOf (ctx m) "take"
        | throw (IO.userError "bound tuple action has the wrong signature")
    else
      let tail := useName "a" ⟨28,29⟩
      let .ok (_,st) := (Check.exprAt 8 tail (some .bool)).run m
        | throw (IO.userError "checker lost tuple component a")
      let .ok ⟨.bool,_⟩ := trBlock 9 noFns emptyΓ (ctx st) [pairStmt false] tail
        | throw (IO.userError "tuple binding did not translate through a")
  let tail := useName "K" ⟨20,21⟩
  let before := { start with
    consts := recorded.consts, constTys := start.constTys.insert "K" .bool
    tyAt := start.tyAt.insert (0,30,34) .bool }
  let .ok (_,st) := (values 8 (some .bool) [wildStmt] tail).run before
    | throw (IO.userError "checker rejected the wildcard and constant")
  let c := ctx st
  let .ok ⟨.bool,_⟩ := trBlock 9 noFns emptyΓ c [wildStmt] tail
    | throw (IO.userError "wildcard and constant did not translate")
  let bad := { c.deeper.bind "_" with consts := ["K"] }
  let .error "translator: the constant K needs itself" := tr 6 noFns (wildEnv c) bad tail
    | throw (IO.userError "fabricated constant stack failed to reproduce the cycle")
  IO.println "Verified tuple, bound action and constant suffix controls"


/-- The unweighted count allows one ordinary action let with two units.
Its continuation still needs to translate the empty suffix. -/
theorem tightLet {st : St} {rs : BodyLimits.RequestRoots st} {d b p ann sp tail Γ c}
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs true d b [.let_ p ann literal sp] tail 2 Γ c) : False := by
  have ordinary : ¬ Draw p literal := by
    rintro ⟨_,_,_,_,_,_,_,bad,_⟩
    cases bad
  obtain ⟨j,h,room⟩ := here.letRoom selected ordinary
  omega

/-- The scan may fall through on a missing else. No checked loop
can enter this case, independent of its translation budget. -/
theorem missingElse {d b z test yes sp state}
    (run : (Check.stepAt (d+1) (.mk (.if_ test yes none) sp) state).run b = .ok ((),z)) :
    False := by
  refine stepIfInduction (P := fun _ e => e ≠ .mk (.if_ test yes none) sp) run ?_ ?_ rfl
  · intro _ _ leaf _ eq
    subst_vars
    exact leaf
  · intros
    intro eq
    cases eq

/-- The no arm has its own fuel check even at the last else. -/
theorem tightElse {l c test yes no sp}
    (h : BodyLimits.Scanned l c 1 (.action (.mk (.if_ test yes (some no)) sp))) :
    False := by
  obtain ⟨_,_,_,_,other⟩ := h.branches
  exact Nat.lt_irrefl 0 other.actionRoom

/-- A tuple literal takes the ordinary let path, even in a unit
where a named action returns that same pair. -/
theorem pairNoAction :
    BodyLimits.ActionKeyAt (scanCx (ctx actionStart)) pairExpr none ∧
    calledAction (ctx actionStart) pairExpr = none := by
  have shape : NonCall pairExpr := by trivial
  exact ⟨shape.noKey _,shape.negative _⟩

/-- A path cannot reach a suffix with recording switched off, even
without a layout or a supplied frame for its final state. -/
theorem noLostRecording {g m st} {rs : BodyLimits.RequestRoots st} {e step d b xs n Γ c}
    (ok : Check.checkModel g m true = .ok st)
    (here : StmtPath rs e step d b xs n Γ c) (off : b.record = false) : False := by
  rw [here.recording ok] at off
  contradiction

/-- A call expression at the end of an action may return an ordinary
value. The negative lookup takes that branch even at the top handler. -/
theorem tailValueCall {n Φ Γ c τ fn args sp} {t : Tm Φ Γ τ}
    (ordinary : calledAction c (.mk (.call fn args) sp) = none)
    (term : tr n Φ Γ c (.mk (.call fn args) sp) = .ok ⟨τ,t⟩) :
    ∃ a, trA (n+1) Φ Γ c _ (Alg.act Φ τ) (Out.top τ) (.mk (.call fn args) sp) = .ok a := by
  apply stepReturn (τ := τ) .top
  simp only [StepTerms,CallTerms,ordinary]
  exact ⟨t,term⟩

/-- Boolean quantifiers are rejected as steps, even though they
would reach the translator's ordinary return branch. -/
theorem noQuantifiedGuardStep {d b z bs body sp state q}
    (kind : q = Quant.all ∨ q = Quant.exists_)
    (run : (Check.stepAt (d+1) (.mk (.quant q bs body) sp) state).run b = .ok ((),z)) :
    False := by
  rcases kind with rfl | rfl <;> rw [Check.stepAt.eq_def] at run <;> contradiction

-- Close every lookup on the two reviewed guard patterns before applying
-- the induction. The empty path must leave a source binding named "".
private def someGuard (child : _root_.Surface.Path) : Pattern :=
  .mk (.positional ⟨[⟨"Some",⟨0,4⟩⟩],⟨0,4⟩⟩ [.mk (.path child) child.span]) ⟨0,10⟩

private def emptyPath : _root_.Surface.Path := ⟨[],⟨5,6⟩⟩
private def nonePath : _root_.Surface.Path := ⟨[⟨"None",⟨5,9⟩⟩],⟨5,9⟩⟩

private theorem singleGuardPath (x : Ident) (s : Span) :
    Check.scopedPath ⟨[x],s⟩ = (do return ((← get).cur,[x])) := by
  unfold Check.scopedPath
  congr 1
  funext st
  rw [Check.scopedPath.go.eq_def]

-- The global key fits in one identifier or in two scoped segments.
-- Exercise the Table equation and the induction on each spelling.
private def leafState : St :=
  { start with
    units := #[⟨default,"","",none,[("leaf",1)]⟩,⟨default,"leaf.spock","leaf::",none,[]⟩]
    types := #[default,⟨"leaf::V",.variant [⟨"A",[]⟩,⟨"B",[]⟩]⟩]
    ctors := start.ctors.insert "leaf::A" [(1,0)] }

private def joinedA : _root_.Surface.Path := ⟨[⟨"leaf::A",⟨518,525⟩⟩],⟨518,525⟩⟩
private def scopedA : _root_.Surface.Path :=
  ⟨[⟨"leaf",⟨518,522⟩⟩,⟨"A",⟨524,525⟩⟩],⟨518,525⟩⟩

private theorem leafKey :
    leafState.ctors.get? "leaf::A" = some [(1,0)] := by
  simp [leafState,Std.HashMap.get?_eq_getElem?]

private theorem leafResolution (d : Nat) (p : _root_.Surface.Path) (shape : p = joinedA ∨ p = scopedA) :
    (Check.resolveCtorAt (d+1) p (some (.def_ 1))).run leafState =
      .ok (some (.def_ 1,0),leafState) := by
  have scope : (Check.scopedPath p).run leafState =
      .ok ((if p.segments.length == 1 then (0,joinedA.segments) else (1,scopedA.segments.tail)),leafState) := by
    rcases shape with rfl | rfl
    · unfold joinedA
      rw [singleGuardPath]
      rfl
    · unfold Check.scopedPath scopedA
      simp only [StateT.run_bind,StateT.run_get,pure_bind]
      rw [Check.scopedPath.go.eq_def]
      change (pure (Check.scopedPath.go leafState 1 [⟨"A",⟨524,525⟩⟩]) : Check.M _).run leafState = _
      rw [Check.scopedPath.go.eq_def]
      rfl
  rw [Check.resolveCtorAt.eq_def]
  rw [StateT.run_bind,scope]
  rcases shape with rfl | rfl
  case inr => rfl
  let finish : Check.M (Option (Check.Ty × Nat)) :=
    match leafState.ctors.get? "leaf::A" with
    | some [(id,i)] => pure (some (.def_ id,i))
    | some (_ :: _ :: _) => Check.err joinedA.span "leaf::A is a constructor of several types"
    | _ => pure none
  change finish.run leafState = _
  unfold finish
  rw [leafKey]
  rfl

theorem leafTable (p : _root_.Surface.Path) (shape : p = joinedA ∨ p = scopedA) :
    Guard.Table (ctx leafState) (.def_ 1) p 0 [] := by
  exact Guard.tableOfResolution (a := ctx leafState) (k := ⟨"A",[]⟩)
    (cs := [⟨"A",[]⟩,⟨"B",[]⟩]) (u := leafState) rfl (by decide) rfl
    (leafResolution (checkDepth-1) p shape) rfl

private def observed (st : St) (sp : Span) (t : Check.Ty) (r : Check.PatternRole) : St :=
  { st with patternRoles := st.observePattern sp t r }

private def observedSome (t : Check.Ty) (st : St) : St :=
  observed st ⟨0,10⟩ (.option t) (.ctor (.option t) 1)

private def emptyBound :=
  BodyBindings.push (observed start emptyPath.span .bool .binding) ⟨.source "",.bool,.none⟩

theorem leafGuard (p : _root_.Surface.Path) (shape : p = joinedA ∨ p = scopedA) :
    Guard.Translates (ctx leafState) leafState (.mk (.positional p []) ⟨518,527⟩)
      (.def_ 1) (observed leafState ⟨518,527⟩ (.def_ 1) (.ctor (.def_ 1) 0)) := by
  have resolve := leafResolution 8 p shape
  have sites : Guard.Lookups (ctx leafState) 10 leafState
      (.mk (.positional p []) ⟨518,527⟩) (.def_ 1) := by
    rw [Guard.Lookups.eq_def]
    intro i m cs u hit ctors
    rw [resolve] at hit
    cases hit
    cases ctors
    exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,leafTable p shape,True.intro⟩
  intro Φ c x ξ τ v n same unit layout safe read scan
  refine Guard.checked (ctx leafState) 10 (pat := .ctor 0 []) ?_ @sites same unit layout safe read scan
  rw [Check.patternAt.eq_def,StateT.run_bind,resolve]
  rfl

private theorem someLookups {p : _root_.Surface.Path} {t : Check.Ty}
    (sub : Guard.Lookups (ctx start) 9 start (.mk (.path p) p.span) t) :
    Guard.Lookups (ctx start) 10 start (someGuard p) (.option t) := by
  rw [Guard.Lookups.eq_def]
  intro i m cs u resolve ctors
  rw [Check.resolveCtorAt.eq_def] at resolve
  simp only [singleGuardPath] at resolve
  cases resolve
  cases ctors
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,sub,fun _ _ _ => trivial⟩
  exact Guard.preferredTable (a := ctx start) (t := .option t) (k := ⟨"Some",[⟨"0",t⟩]⟩)
    (cs := [⟨"None",[]⟩,⟨"Some",[⟨"0",t⟩]⟩]) (i := 1) rfl (by decide) rfl rfl rfl

private theorem emptyLookups :
    Guard.Lookups (ctx start) 10 start (someGuard emptyPath) (.option .bool) := by
  apply someLookups
  refine Guard.ShortTables.lookups (d := 7) (pat := .bind)
    (z := emptyBound)
    ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl (by decide) ?_
  rw [Check.patternAt.eq_def]
  rfl

-- The final state may allocate unrelated types after the actual prefix.
private def laterState : St :=
  { leafState with types := leafState.types.push ⟨"later",.struct []⟩ }

theorem laterAllocation :
    Guard.Lookups (ctx laterState) 10 leafState (.mk (.path joinedA) joinedA.span) (.def_ 1) := by
  refine Guard.ShortTables.lookups (d := 8) (pat := .ctor 0 [])
    (z := observed leafState joinedA.span (.def_ 1) (.ctor (.def_ 1) 0))
    ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl (by decide) ?_
  rw [Check.patternAt.eq_def,StateT.run_bind,Guard.variantRun,BodyHistory.okBind]
  dsimp only
  rw [Guard.probeThen, StateT.run_bind]
  change (tryCatch ((Check.resolveCtorAt 9 joinedA (some (.def_ 1))).run leafState)
    (fun _ => Except.ok (none,leafState)) >>= _) = _
  rw [leafResolution 8 joinedA (.inl rfl)]
  rfl

theorem importedPrefix {d p} : Guard.Prefix (ctx laterState) d leafState p (.def_ 1) := by
  refine ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,fun _ _ => rfl,?_,?_⟩
  · intro key id i owner lookup
    simp [leafState,start,Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insert] at lookup
    obtain ⟨_,_,rfl⟩ := lookup
    exact ⟨_,⟨"A",[]⟩,rfl,rfl⟩
  · intro j y x key target home i m _ _ _ old
    simp [leafState,start,Std.HashMap.get?_eq_getElem?] at old

theorem importedLookups (p : _root_.Surface.Path) (shape : p = joinedA ∨ p = scopedA) :
    Guard.Lookups (ctx laterState) 10 leafState (.mk (.positional p []) ⟨518,527⟩) (.def_ 1) := by
  have hit := leafResolution 8 p shape
  have table := importedPrefix.table (by decide) rfl (u := leafState)
    (opt := some [⟨"A",[]⟩,⟨"B",[]⟩]) hit rfl
  apply Guard.Prefixes.lookups (n := 4) (by decide) rfl (by decide)
  · rw [BodyLimits.pattern.eq_def]
    simp only [table.2.1]
    rfl
  · rw [Guard.Prefixes.eq_def]
    refine ⟨importedPrefix,?_⟩
    intro i m cs u resolve ctors
    rw [hit] at resolve
    cases resolve
    cases ctors
    trivial

private theorem startPrefix {d p} (t : Check.Ty) : Guard.Prefix (ctx start) d start p t := by
  refine ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,fun _ _ => rfl,?_,?_⟩
  · intro key id i owner lookup
    simp [start,Std.HashMap.get?_eq_getElem?] at lookup
  · intro j y x key target home i m _ _ _ old
    simp [start,Std.HashMap.get?_eq_getElem?] at old

theorem nestedLookups :
    Guard.Lookups (ctx start) 10 start (someGuard nonePath) (.option (.option .bool)) := by
  apply Guard.Prefixes.lookups (n := 6) (by decide) rfl (by decide)
  · unfold someGuard
    rw [BodyLimits.pattern.eq_def]
    change Guard.checkFields (ctx start) ⟨0,10⟩ 5 2 [(.mk (.path nonePath) nonePath.span,.option .bool)] = _
    rw [Guard.checkFields,List.zipIdx_cons,List.forIn_cons]
    dsimp only
    rw [BodyLimits.pattern.eq_def]
    rfl
  · rw [Guard.Prefixes.eq_def]
    refine ⟨startPrefix _,?_⟩
    intro i m cs u resolve ctors
    rw [Check.resolveCtorAt.eq_def] at resolve
    simp only [singleGuardPath] at resolve
    cases resolve
    cases ctors
    exact ⟨startPrefix _,fun _ _ _ => trivial⟩

-- An effect projection is weaker than the full checker history. Change
-- just the constructor registry and keep the types and units identical.
private def noGlobal : St := { leafState with ctors := {} }

private theorem noGlobalProbe :
    (Check.resolveCtorAt 8 joinedA (some (.def_ 1))).run noGlobal = .ok (none,noGlobal) := by
  rw [Check.resolveCtorAt.eq_def]
  unfold joinedA
  simp only [singleGuardPath,StateT.run_bind,StateT.run_get,pure_bind,Guard.variantRun,
    StateT.run_pure,BodyHistory.okBind]
  let finish : Check.M (Option (Check.Ty × Nat)) :=
    match noGlobal.ctors.get? "leaf::A" with
    | some [(id,i)] => pure (some (.def_ id,i))
    | some (_ :: _ :: _) => Check.err joinedA.span "leaf::A is a constructor of several types"
    | _ => pure none
  change finish.run noGlobal = _
  unfold finish
  simp only [noGlobal,Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_empty]
  rfl

theorem changedGlobal : ¬ BodyHistory.Pass.Tables noGlobal leafState := by
  intro same
  have h := leafKey
  rw [same.globals] at h
  simp [noGlobal,Std.HashMap.get?_eq_getElem?] at h

#eval show IO Unit from do
  let ty := Check.Ty.def_ 1
  let p := Pattern.mk (.path joinedA) joinedA.span
  let replay := fun st => BodyLimits.replayPattern (ctx st) 9 ty p
  for mono in [false,true] do
    let .ok (.bind,bound) := (Check.patternAt 9 p ty none).run { noGlobal with inMono := mono }
      | throw <| IO.userError "missing global did not bind the source path"
    let .ok (.ctor 0 [],found) := (Check.patternAt 9 p ty none).run { leafState with inMono := mono }
      | throw <| IO.userError "declared global did not select the first constructor"
    unless (replay bound).isNone && (replay found).isNone do
      throw <| IO.userError "unchanged path role failed replay"
    unless replay { bound with ctors := leafState.ctors } == some joinedA.span &&
        replay { found with ctors := noGlobal.ctors } == some joinedA.span do
      throw <| IO.userError "binding and constructor traded roles without a replay failure"
    let moved := { found with ctors := found.ctors.insert "leaf::A" [(1,1)] }
    unless replay moved == some joinedA.span do
      throw <| IO.userError "replay missed a changed constructor index"
    let swapped := { bound with ctors := leafState.ctors }
    let .ok (.ctor 0 [],again) := (Check.patternAt 9 p ty none).run swapped
      | throw <| IO.userError "repeated pattern did not resolve the new constructor"
    unless replay again == some joinedA.span do
      throw <| IO.userError "repeated pattern replaced the first recording"
    let .ok (.ctor 0 [],opposite) :=
        (Check.patternAt 9 p ty none).run { swapped with inMono := !mono }
      | throw <| IO.userError "cross-mode pattern check failed"
    unless replay opposite == (if mono then some joinedA.span else none) do
      throw <| IO.userError "pattern replay lost specialized precedence"
    let early := { noGlobal with inMono := mono, types := #[default,⟨"leaf::V",.variant []⟩] }
    for (x,changes) in [("local",false),("A",true)] do
      let q := Pattern.mk (.path ⟨[⟨x,joinedA.span⟩],joinedA.span⟩) joinedA.span
      let .ok (.bind,out) := (Check.patternAt 9 q ty none).run early
        | throw <| IO.userError "empty variant did not admit a local"
      let later := { out with types := leafState.types, ctors := leafState.ctors }
      let expected := if changes then some joinedA.span else none
      unless BodyLimits.replayPattern (ctx later) 9 ty q == expected do
        throw <| IO.userError s!"wrong replay for {x} after completing the variant"
  IO.println "Checked binding replay before and after filling an empty variant"
  IO.println "Checked first pattern writes and specialized shadowing of ordinary roles"
  IO.println "Checked recorded path roles under changed global constructors in both recording modes"

theorem effectAlone :
    BodyHistory.Pass.Effect true noGlobal leafState ∧
    (Check.patternAt 10 (someGuard joinedA) (.option (.def_ 1)) none).run noGlobal =
      .ok (.ctor 1 [.bind],observedSome (.def_ 1) (BodyBindings.push
        (observed noGlobal joinedA.span (.def_ 1) .binding) ⟨.source "leaf::A",.def_ 1,.none⟩)) ∧
    ¬ Guard.Lookups (ctx leafState) 10 noGlobal (someGuard joinedA) (.option (.def_ 1)) := by
  have someHit : (Check.resolveCtorAt 9 ⟨[⟨"Some",⟨0,4⟩⟩],⟨0,4⟩⟩
      (some (.option (.def_ 1)))).run noGlobal = .ok (some (.option (.def_ 1),1),noGlobal) :=
    Guard.preferred (cs := [⟨"None",[]⟩,⟨"Some",[⟨"0",.def_ 1⟩]⟩]) rfl rfl 8
  have query : (Guard.bare 8 joinedA (.def_ 1)).run noGlobal = .ok (none,noGlobal) := by
    rw [Guard.bare,StateT.run_bind,Guard.variantRun,BodyHistory.okBind]
    change tryCatch ((Check.resolveCtorAt 8 joinedA (some (.def_ 1))).run noGlobal)
      (fun _ => Except.ok (none,noGlobal)) = _
    rw [noGlobalProbe]; rfl
  refine ⟨BodyHistory.Pass.Effect.same rfl rfl rfl (fun _ => ⟨rfl,rfl⟩) rfl rfl rfl rfl,?_,?_⟩
  · unfold someGuard
    rw [Check.patternAt.eq_def,StateT.run_bind,someHit]
    change (do
      let children ← [()].mapM fun _ =>
        Check.patternAt 9 (.mk (.path joinedA) joinedA.span) (.def_ 1) none
      modify (observedSome (.def_ 1))
      return Check.IPat.ctor 1 children).run noGlobal = _
    simp only [List.mapM_cons,StateT.run_bind]
    rw [Check.patternAt.eq_def,StateT.run_bind,Guard.variantRun,BodyHistory.okBind]
    dsimp only
    rw [Guard.probeThen,StateT.run_bind]
    rw [Guard.bare,StateT.run_bind,Guard.variantRun,BodyHistory.okBind] at query
    rw [query]
    rfl
  · intro sites
    rw [Guard.Lookups.eq_def] at sites
    have child : Guard.Lookups (ctx leafState) 9 noGlobal (.mk (.path joinedA) joinedA.span) (.def_ 1) :=
      (sites (cs := some [⟨"None",[]⟩,⟨"Some",[⟨"0",.def_ 1⟩]⟩]) (u := noGlobal) someHit rfl).2.2.1
    rw [Guard.Lookups.eq_def] at child
    have miss := (child.1 (by decide) query).2
    have table := leafTable joinedA (.inl rfl)
    rw [ctorOf] at miss
    have global := table.1
    unfold BodyLimits.constructorFields at global
    obtain ⟨⟨i,name,fs⟩,hit,_⟩ := Option.map_eq_some_iff.mp global
    rw [hit] at miss
    cases h : (ctx leafState).payloadTys (.def_ 1) <;> simp [h,Bind.bind,Except.bind,pure,Except.pure] at miss

theorem someEmptyBinding :
    Guard.Translates (ctx start) start (someGuard emptyPath) (.option .bool)
      (observedSome .bool emptyBound) := by
  refine Guard.checked (ctx start) 10 (pat := .ctor 1 [.bind]) ?_ @emptyLookups
  unfold someGuard
  rw [Check.patternAt.eq_def]
  simp only [Check.resolveCtorAt.eq_def (depth := 9), singleGuardPath]
  rfl

theorem someBareConstructor :
    Guard.Translates (ctx start) start (someGuard nonePath) (.option (.option .bool))
      (observedSome (.option .bool)
        (observed start nonePath.span (.option .bool) (.ctor (.option .bool) 0))) := by
  refine Guard.checked (ctx start) 10 (pat := .ctor 1 [.ctor 0 []]) ?_ @nestedLookups
  have sub : Check.patternAt 9 (.mk (.path nonePath) nonePath.span) (.option .bool) none =
      (do
        modify fun st => observed st nonePath.span (.option .bool) (.ctor (.option .bool) 0)
        return .ctor 0 []) := by
    unfold nonePath
    rw [Check.patternAt.eq_def]
    simp only [Check.resolveCtorAt.eq_def (depth := 8), singleGuardPath]
    rfl
  unfold someGuard
  rw [Check.patternAt.eq_def]
  simp only [Check.resolveCtorAt.eq_def (depth := 9), singleGuardPath]
  change (do
    let children ← [()].mapM fun _ =>
      Check.patternAt 9 (.mk (.path nonePath) nonePath.span) (.option .bool) none
    modify (observedSome (.option .bool))
    return Check.IPat.ctor 1 children).run start = _
  rw [sub]
  rfl

-- The last child of Some(None) gets two units at five, three at six.
-- Check the refutable guard and execute its condition in the real let environment.
#eval show IO Unit from do
  let p := someGuard nonePath
  let ty := Check.Ty.option (.option .bool)
  let .ok (pat,a) := (Check.patternAt 10 p ty none).run start
    | throw (IO.userError "checker rejected Some(None)")
  let .ok (some _,m) := (Check.missing ty [pat]).run a
    | throw (IO.userError "Some(None) must be refutable")
  let c := ctx m
  let some σ := Front.lay m Front.layDepth ty | throw (IO.userError "no nested option layout")
  let v : Open noFns σ := fun _ => varAt (c.temp "l") σ
  let .error msg := matchPat .testing 5 c.deeper p ty σ v
    | throw (IO.userError "Some(None) unexpectedly translated at five")
  unless msg == exhausted do throw (IO.userError s!"unexpected pattern rejection {msg}")
  let .error { kind := .limit .bodyFuel, .. } := BodyLimits.pattern (scanCx c) false 5 ty p
    | throw (IO.userError "expected a bodyFuel limit for Some(None) at five")
  let .ok () := BodyLimits.pattern (scanCx c) false 6 ty p
    | throw (IO.userError "scanner rejected Some(None) at six")
  let r ← IO.ofExcept (matchPat .testing 6 c.deeper p ty σ v)
  unless r.lets.isEmpty && !r.isTrue do throw (IO.userError "expected a test without bindings")
  let _ ← IO.ofExcept (r.cond (emptyΓ.extend (c.temp "l") σ))
  IO.println "Checked Some(None) translation at five and six fuel"

/-- A recorded Int projection can feed a checked Nat binding. Apply
the same proof with and without an earlier step slot. -/
theorem coercedPair (step : Bool) :
    let c := ctx start
    let τ := Front.tupTy [.int,.bool]
    let t := Check.Ty.tuple [.nat,.bool]
    let b := TupleLet.start step start t
    let z := BodyBindings.push (BodyBindings.push (BodyBindings.push b ⟨.tuple,t,.none⟩)
      ⟨.source "a",.nat,.none⟩) ⟨.source "b",.bool,.none⟩
    ∃ r, PatternChild noFns c 8 pairPat (.tuple [.int,.bool]) τ r step ∧
      ∀ Δ, Preserves c emptyΓ Δ → Ready r.lets (Δ.extend (c.temp "l") τ) ∧
        Frame z (letEnv r.lets (Δ.extend (c.temp "l") τ)) r.cx := by
  dsimp only
  apply TupleLet.binding (d := 7) (o := .none) (a := ctx start)
    (b := start) (t := .tuple [.nat,.bool])
  · exact ⟨rfl,rfl,rfl,rfl,fun h => by contradiction,fun _ _ _ h => by contradiction⟩
  · exact ⟨fun _ h => by contradiction,fun _ _ h => by contradiction⟩
  · exact fun _ _ _ _ => ⟨fun h => by contradiction,fun _ h => by contradiction⟩
  · exact fun _ => ⟨fun h => by contradiction,fun _ h => by contradiction⟩
  · simp [Check.letPatternAt]; rfl
  · rfl
  · rfl
  · simp only [BodyLimits.pattern,List.zip_cons_cons,List.zip_nil_left,
      List.zipIdx_cons,List.zipIdx_nil,List.forIn_cons]
    rfl

private def memberSite : SExpr :=
  .mk (.method literal ⟨"take",⟨13,17⟩⟩ []) ⟨5,20⟩
private def genericSite : SExpr :=
  .mk (.call (.mk (.genericPath ⟨[⟨"G",⟨13,17⟩⟩],⟨13,17⟩⟩ []
    (some ⟨"take",⟨26,30⟩⟩)) ⟨13,30⟩) []) ⟨13,32⟩

/-- Keep the member receiver and the generic owner span. A direct call
falls back to the ordinary table when only a different instance wrote. -/
theorem dispatchSites :
    let c := ctx { (pairRecord true) with
      monoRes := start.monoRes.insert ("other",0,13,17) (.fn "ordinary") }
    Calls.classify c.st (c.resAtRec c.unit ⟨13,17⟩) = some "take" ∧
    calledAction c callExpr = some ("take",none,[]) ∧
    calledAction c memberSite = some ("take",some literal,[]) ∧
    calledAction c genericSite = some ("take",none,[]) := by
  dsimp only
  simp [Calls.classify,calledAction,callExpr,memberSite,genericSite,ctx,Cx.forCall,
    Cx.resAtRec,pairRecord,start,actionStart,takeFn]
  rfl

private def instanceWrite : St :=
  { (pairRecord true) with
    inMono := true
    monoRes := start.monoRes.insert ("test",0,13,17) (.fn "ordinary")
    callables := actionStart.callables.insert "ordinary" (.fn [] pair)
    fnDefs := actionStart.fnDefs.insert "ordinary" ({ takeFn with kind := .fn },0) }

/-- The instance wins over the ordinary action. A subsequent write
of that action at the same instance slot is a conflict, even though
the read still returns the old pure function. -/
theorem dispatchConflict :
    let c := ctx instanceWrite
    Calls.classify c.st (c.resAtRec c.unit ⟨13,17⟩) = none ∧ calledAction c callExpr = none ∧
    ∃ z, (Check.noteRes ⟨13,17⟩ (.fn "take")).run instanceWrite = .ok ((),z) ∧
      Calls.Written z "test" 0 ⟨13,17⟩ (.fn "take") ∧
      (ctx z).resAtRec 0 ⟨13,17⟩ = some (.fn "ordinary") ∧
      ∀ k, ¬ BodyLimits.ActionKeyAt (ctx z) callExpr k := by
  dsimp only
  refine ⟨?_,?_,_,rfl,?_,?_,?_⟩
  · simp [Calls.classify,ctx,Cx.forCall,Cx.resAtRec,instanceWrite,start]
  · simp [calledAction,callExpr,ctx,Cx.forCall,Cx.resAtRec,instanceWrite,start]
    rfl
  · exact Calls.written (m := instanceWrite) rfl rfl rfl (fun _ => rfl)
  · simp [ctx,Cx.forCall,Cx.resAtRec,instanceWrite,pairRecord,actionStart,start,
      Std.HashMap.getElem_insertIfNew]
  · intro k h
    have clear := (Calls.keyRead .direct h).2
    have neq : (Check.Res.fn "ordinary" != .fn "take") = true := rfl
    simp [Calls.Clear,ctx,Cx.forCall,instanceWrite,pairRecord,actionStart,start,
      St.afterRes,neq] at clear

/- Ordinary writes replace the entry. Restoring the target cannot
erase an intervening disagreement. Repeating a clean write is safe. -/
#eval show IO Unit from do
  let sp : Span := ⟨13,17⟩
  let .ok (_,same) := (Check.noteRes sp (.fn "take")).run (pairRecord true)
    | throw (IO.userError "repeat dispatch failed")
  let false := same.resClash.contains (none,0,13,17)
    | throw (IO.userError "identical dispatch was rejected")
  let .ok (_,conflict) := (Check.noteRes sp (.fn "other")).run same
    | throw (IO.userError "conflict dispatch failed")
  let .ok (_,back) := (Check.noteRes sp (.fn "take")).run conflict
    | throw (IO.userError "restore dispatch failed")
  let some (.fn "take") := (ctx back).resAtRec 0 sp
    | throw (IO.userError "ordinary dispatch did not restore the target")
  unless (ctx back).st.resClash.contains (none,0,13,17) do
    throw (IO.userError "restored target hid a dispatch conflict")

/-- A clash in the instance table invalidates transport even if the
ordinary table would supply exactly the type wanted by a reader. -/
theorem clashBlocksRead {z : St} {c : Cx} {sp : Span}
    (mono : z.inMono = true)
    (hit : z.monoClash.contains (c.key,z.cur,sp.lo,sp.hi) = true) :
    ¬ TypeWrite.Survives c z sp := by
  intro keep
  have ok := (keep.1 (by simp [mono])).2
  rw [hit] at ok
  contradiction

#eval show IO Unit from do
  let sp : Span := ⟨70,71⟩
  let source := Check.Ty.tuple [.int,.bool]
  let target := Check.Ty.tuple [.nat,.bool]
  for mono in [false,true] do
    let b := { start with inMono := mono, body := { ctx := .fn, scopes := [[("p",source,.none)]] } }
    let .ok (v,z) := (Check.exprAt 10 (useName "p" sp) (some target)).run b
      | throw (IO.userError "tuple coercion rejected")
    unless v.ty == target && TypeWrite.slot z "test" sp == some source &&
        (ctx z).tyAtRec 0 sp == some source && (ctx z).wantAtRec 0 sp == some target do
      throw (IO.userError "tuple coercion lost the original projection types")
    let .ok (n,a) := (Check.exprAt 10 (.mk (.int 7) sp) (some .nat)).run b
      | throw (IO.userError "nonnegative literal rejected")
    unless n.ty == .nat && TypeWrite.slot a "test" sp == some .nat &&
        (ctx a).tyAtRec 0 sp == some .nat && (ctx a).wantAtRec 0 sp == none do
      throw (IO.userError "literal did not narrow in place")
  let bad := { start with inMono := true, monoTy := start.monoTy.insert ("test",0,70,71) .bool }
  let .ok (_,a) := (Check.exprAt 10 (.mk (.int 7) sp) none).run bad
    | throw (IO.userError "expected the instance checker to flag a conflict")
  unless a.monoClash.contains ("test",0,70,71) do
    throw (IO.userError "conflicting instance type was not marked")
  let .error _ := BodyLimits.site (ctx a) sp
    | throw (IO.userError "accepted conflicting instance type")
  IO.println "Checked tuple coercions, literal narrowing and instance type conflicts"

private def rangeAnn (incl : Bool) : TypeExpr :=
  .mk (.range (.mk (.int 0) ⟨80,81⟩) (.mk (.int 3) ⟨84,85⟩) incl) ⟨80,85⟩

#eval show IO Unit from do
  let key : Span := ⟨10,14⟩
  let stmt (child : Span) (name : String) :=
    let inner : SExpr := .mk (.call (.mk (.path ⟨[⟨name,child⟩],child⟩) key) []) ⟨15,21⟩
    let outer : SExpr := .mk (.path ⟨[⟨"Some",key⟩],key⟩) ⟨9,15⟩
    _root_.Surface.Stmt.let_ (.mk (.path ⟨[⟨"x",⟨4,5⟩⟩],⟨4,5⟩⟩) ⟨4,5⟩) none
      (.mk (.call outer [.mk none inner]) ⟨9,22⟩) ⟨0,23⟩
  let file (child : Span) : File :=
    ⟨[.fn { (default : FnItem) with
      kind := .action
      body := .mk [stmt child "read"] (.mk (.bool true) ⟨24,28⟩) ⟨0,28⟩ }]⟩
  let base := { start with
    body := { ctx := .action }
    callables := start.callables.insert "read" (.fn [] .bool) }
  let separate : Span := ⟨15,19⟩
  let .ok ((),good) := (Check.stepStmtAt 18 (stmt separate "read")).run base
    | throw (IO.userError "nested call with distinct resolution spans failed")
  let .ok () := BodyLimits.Occurrence.check [file separate] 0
    | throw (IO.userError "expression span displaced a distinct resolution role")
  let some (.fn "read") := good.resAt.get? (0,separate.lo,separate.hi)
    | throw (IO.userError "the argument lost its resolution")
  unless (good.resAt.get? (0,key.lo,key.hi)).isNone do
    throw (IO.userError "the argument supplied the outer resolution")
  let other := { base with inMono := true, within := some "other"
                           callables := base.callables.insert "otherRead" (.fn [] .bool) }
  let .ok ((),prior) := (Check.stepStmtAt 18 (stmt separate "otherRead")).run other
    | throw (IO.userError "first specialized call failed")
  let slot := (0,separate.lo,separate.hi)
  unless (prior.monoRes.get? ("test",slot)).isNone do
    throw (IO.userError "first owner populated a different instance")
  let current := { base with inMono := true, monoRes := prior.monoRes }
  let .ok ((),post) := (Check.stepStmtAt 18 (stmt separate "read")).run current
    | throw (IO.userError "second specialized call failed")
  let some (.fn "read") := post.monoRes.get? ("test",slot)
    | throw (IO.userError "second owner lost its dispatch write")
  let some (.fn "otherRead") := post.monoRes.get? ("other",slot)
    | throw (IO.userError "second owner displaced the earlier target")
  let probe (name : String) (i : Nat) (args : List Arg) : SExpr :=
    let p : Span := ⟨i,i+4⟩
    .mk (.call (.mk (.path ⟨[⟨name,p⟩],p⟩) p) args) ⟨i,i+6⟩
  let binder (name : String) (p : Span) : Pattern :=
    .mk (.path ⟨[⟨name,p⟩],p⟩) p
  let act := { current with callables :=
    (current.callables.insert "pool" (.fn [] (.set .bool))).insert "tick" (.action [.bool] .bool) }
  let .ok ((),guarded) := (Check.stepStmtAt 18 (.requireLet (.mk (.bool true) key)
    (probe "read" 31 []) default)).run act
    | throw (IO.userError "specialized guard failed")
  let .ok ((),draw) := (Check.stepStmtAt 18 (.let_ (binder "x" ⟨39,40⟩) none
    (probe "one_of" 41 [.mk none (probe "pool" 51 [])]) default)).run guarded
    | throw (IO.userError "specialized draw failed")
  let .ok ((),bound) := (Check.stepStmtAt 18 (.let_ (binder "y" ⟨59,60⟩) none
    (probe "tick" 61 [.mk none (probe "read" 71 [])]) default)).run draw
    | throw (IO.userError "specialized action binding failed")
  let atPath := fun i => bound.monoRes.get? ("test",0,i,i+4)
  let (some (.fn "read"),some (.fn "pool"),some (.fn "tick"),some (.fn "read")) :=
      (atPath 31,atPath 51,atPath 61,atPath 71)
    | throw (IO.userError "guard, draw argument or bound action lost a specialized write")
  unless (atPath key.lo).isNone && (atPath 41).isNone do
    throw (IO.userError "pattern or one_of fabricated a dispatch target")
  let branch (i : Nat) := probe "read" i []
  let yes : Block := .mk [] (branch 101) ⟨100,108⟩
  let choose : SExpr := .mk (.any [.mk (binder "b" ⟨121,122⟩) (.in_ (probe "pool" 124 []))
    ⟨121,130⟩] (.arms [branch 132,branch 140])) ⟨119,147⟩
  let nested : SExpr := .mk (.if_ (branch 111) (.mk [] (branch 151) ⟨150,158⟩)
    (some choose)) ⟨109,159⟩
  let tail : SExpr := .mk (.if_ (branch 91) yes (some nested)) ⟨90,160⟩
  let .ok ((),finish) := (Check.stepAt 28 tail .bool).run bound
    | throw (IO.userError "specialized else-if with an any tail failed")
  for i in [91,101,111,132,140,151] do
    let some (.fn "read") := finish.monoRes.get? ("test",0,i,i+4)
      | throw (IO.userError s!"missing branch resolution at {i}")
  let some (.fn "pool") := finish.monoRes.get? ("test",0,124,128)
    | throw (IO.userError "the binder domain lost its specialized call")
  unless (finish.monoRes.get? ("test",0,key.lo,key.hi)).isNone do
    throw (IO.userError "a tail branch wrote to an absent path")
  let receiver := probe "pool" 161 []
  let intrinsic : SExpr := .mk (.method receiver ⟨"is_empty",⟨168,176⟩⟩ []) ⟨161,178⟩
  let finalElse (call : SExpr) : SExpr := .mk (.if_ (branch 91) yes
    (some (.mk (.if_ (branch 111) (.mk [] (branch 151) ⟨150,158⟩)
      (some call)) ⟨109,180⟩))) ⟨90,181⟩
  for (call,expected) in [(branch 161,"read"),(intrinsic,"pool")] do
    let .ok ((),done) := (Check.stepAt 28 (finalElse call) .bool).run bound
      | throw (IO.userError "a value call in the final else was rejected")
    let c := ctx done
    unless (BodyLimits.Failure.boundKey (scanCx c) call).isNone && (calledAction c call).isNone do
      throw (IO.userError "a negative final probe was dispatched as an action")
    let some (.fn target) := done.monoRes.get? ("test",0,161,165)
      | throw (IO.userError "the final value or its receiver lost its dispatch")
    unless target == expected &&
        (done.monoRes.get? ("test",0,168,176)).isNone && (done.resAt.get? (0,168,176)).isNone do
      throw (IO.userError "a sibling or receiver supplied the intrinsic's dispatch")
  IO.println "Checked negative final dispatch for a function and an intrinsic method"
  let action := probe "take" 161 []
  let withAction := { bound with fnDefs := bound.fnDefs.insert "take" (takeFn,0)
                                 callables := bound.callables.insert "take" (.action [] .bool) }
  let .ok ((),called) := (Check.stepAt 28 (finalElse action) .bool).run withAction
    | throw (IO.userError "the final action probe was rejected")
  let some "take" := BodyLimits.Failure.boundKey (scanCx (ctx called)) action
    | throw (IO.userError "the scanner lost the final action key")
  let some ("take",none,[]) := calledAction (ctx called) action
    | throw (IO.userError "the translator lost the final action key")
  IO.println "Checked positive final dispatch at the same call span"
  let nonePath : SExpr := .mk (.path ⟨[⟨"None",⟨203,207⟩⟩],⟨203,207⟩⟩) ⟨203,207⟩
  let collection : SExpr := .mk (.seq [nonePath,probe "pick" 211 []]) ⟨202,218⟩
  let later := { act with callables := act.callables.insert "pick" (.fn [] (.option .bool)) }
  let .ok (inferred,observed) := (Check.exprAt 28 collection none).run later
    | throw (IO.userError "sequence type inference from the later call failed")
  let some (.fn "pick") := observed.monoRes.get? ("test",0,211,215)
    | throw (IO.userError "the first context-free element lost its function target")
  let some (.ctor (.option .bool) 0) := observed.monoRes.get? ("test",0,203,207)
    | throw (IO.userError "an earlier None did not use the inferred Option constructor")
  unless inferred.ty == .seq (.option .bool) && (observed.monoRes.get? ("test",0,202,218)).isNone do
    throw (IO.userError "sequence inference changed the result type or wrote at the parent")
  let nestedAction := probe "enabled" 231 [.mk none (probe "tick" 241 [.mk none (probe "read" 251 [])])]
  let .ok (result,nestedCalls) := (Check.exprAt 28 nestedAction none).run act
    | throw (IO.userError "enabled with a nested action argument failed")
  let some (.fn "tick") := nestedCalls.monoRes.get? ("test",0,241,245)
    | throw (IO.userError "enabled lost the action target")
  let some (.fn "read") := nestedCalls.monoRes.get? ("test",0,251,255)
    | throw (IO.userError "enabled lost the nested argument target")
  unless result.ty == .bool && (nestedCalls.monoRes.get? ("test",0,231,235)).isNone do
    throw (IO.userError "enabled changed the result type or recorded a function for itself")
  let keyName : Path := ⟨[⟨"k",⟨261,262⟩⟩],⟨261,262⟩⟩
  let table : SExpr := .mk (.mapOf (.mk (.path keyName) keyName.span) (branch 271)
    [.mk (binder "k" ⟨281,282⟩) (.in_ (probe "pool" 291 [])) ⟨281,297⟩]) ⟨260,298⟩
  let .ok (mapping,mapped) := (Check.exprAt 28 table none).run act
    | throw (IO.userError "single-binder map lost its domain or value")
  let some (.fn "pool") := mapped.monoRes.get? ("test",0,291,295)
    | throw (IO.userError "map domain lost its specialized function")
  let some (.fn "read") := mapped.monoRes.get? ("test",0,271,275)
    | throw (IO.userError "map value lost its specialized function")
  unless mapping.ty == .map .bool .bool && (mapped.monoRes.get? ("test",0,261,262)).isNone do
    throw (IO.userError "map inferred the wrong type or recorded a function at the key")
  let arm (i : Nat) : Arm := .mk (.mk .wild ⟨i,i+1⟩) (branch (i+2)) ⟨i,i+8⟩
  let choice : SExpr := .mk (.guardedMatch (branch 321)
    [(arm 340,some (branch 331)),(arm 350,none)]) ⟨320,359⟩
  let box : Path := ⟨[⟨"Box",⟨301,304⟩⟩],⟨301,304⟩⟩
  let update : SExpr := .mk (.struct box [] [(⟨"flag",⟨311,315⟩⟩,some choice)]
    (some (probe "old" 361 []))) ⟨301,368⟩
  let fn := { act with
    body := { ctx := .fn }
    types := #[⟨"Box",.struct [⟨"flag",.bool⟩]⟩]
    names := act.names.insert "Box" (.def_ 0)
    callables := act.callables.insert "old" (.fn [] (.def_ 0)) }
  let .ok (_,updated) := (Check.exprAt 32 update none).run fn
    | throw (IO.userError "update with guarded field failed")
  for i in [321,331,342,352] do
    let some (.fn "read") := updated.monoRes.get? ("test",0,i,i+4)
      | throw (IO.userError s!"guarded field lost the call at {i}")
  let some (.fn "old") := updated.monoRes.get? ("test",0,361,365)
    | throw (IO.userError "update lost its base resolution")
  unless (updated.monoRes.get? ("test",0,301,304)).isNone do
    throw (IO.userError "a child wrote at the struct name")
  let join (x y : SExpr) (lo hi : Nat) : SExpr := .mk (.binary .union x y) ⟨lo,hi⟩
  let chain := join (join (probe "pool" 441 []) (probe "pool" 451 []) 441 457)
    (probe "pool" 461 []) 441 467
  let empty : Block := .mk [] (.mk (.set []) ⟨411,413⟩) ⟨410,414⟩
  let last : SExpr := .mk (.block (.mk [] (probe "pool" 471 []) ⟨470,478⟩)) ⟨470,478⟩
  let inner : SExpr := .mk (.if_ (branch 421) (.mk [] chain ⟨440,468⟩) (some last)) ⟨420,479⟩
  let conditional : SExpr := .mk (.if_ (branch 401) empty (some inner)) ⟨400,480⟩
  let .ok (val,recorded) := (Check.exprAt 36 conditional none).run fn
    | throw (IO.userError "a later typed chain did not supply the conditional type")
  for i in [401,421] do
    let some (.fn "read") := recorded.monoRes.get? ("test",0,i,i+4)
      | throw (IO.userError s!"missing condition at {i}")
  for i in [441,451,461,471] do
    let some (.fn "pool") := recorded.monoRes.get? ("test",0,i,i+4)
      | throw (IO.userError s!"missing binary or final else operand at {i}")
  let some (.set .bool) := recorded.monoTy.get? ("test",0,420,479)
    | throw (IO.userError "nested conditional lost its specialized type")
  unless val.ty == .set .bool && (recorded.monoRes.get? ("test",0,420,479)).isNone do
    throw (IO.userError "conditional changed type or wrote at the nested if span")
  let bound (p : Span) : TypeExpr :=
    let limit : SExpr := .mk (.call (.mk (.path ⟨[⟨"size",p⟩],p⟩) ⟨501,505⟩) []) ⟨501,507⟩
    .mk (.range (.mk (.int 0) ⟨498,499⟩) limit true) ⟨498,507⟩
  let unused (p : Span) : FnItem := { (default : FnItem) with
    ret := bound p
    body := .mk [] (.mk (.int 0) ⟨510,511⟩) ⟨509,512⟩ }
  let siblings (p : Span) : File := ⟨(file separate).items ++ [.fn (unused p)]⟩
  let .ok () := BodyLimits.Occurrence.check [siblings ⟨501,505⟩] 0
    | throw (IO.userError "disjoint resolution in a sibling signature was rejected")
  let .ok (_,fromSig) := (Check.tyAt 28 (bound key)).run
      { base with callables := base.callables.insert "size" (.fn [] .int) }
    | throw (IO.userError "sibling range endpoint failed")
  let some (.fn "size") := fromSig.resAt.get? (0,key.lo,key.hi)
    | throw (IO.userError "aliased signature did not write an ordinary function")
  let .error (.alias 0 (.resolution,10,14)) := BodyLimits.Occurrence.check [siblings key] 0
    | throw (IO.userError "sibling signature supplied a resolution for inferred Some")
  let neighbor (i : Nat) (path : Span) : Item :=
    let callee : SExpr := .mk (.path ⟨[⟨"read",path⟩],path⟩) ⟨i,i+4⟩
    .fn { (default : FnItem) with
      name := ⟨s!"neighbor{i}",⟨i-10,i-1⟩⟩
      body := .mk [] (.mk (.call callee []) ⟨i,i+6⟩) ⟨i-1,i+7⟩ }
  let neighbors (before after : Span) : File :=
    ⟨[neighbor 540 before] ++ (file separate).items ++ [neighbor 570 after]⟩
  let .ok () := BodyLimits.Occurrence.check [neighbors ⟨540,544⟩ ⟨570,574⟩] 0
    | throw (IO.userError "distinct calls before and after the action were rejected")
  for adjacent in [neighbors key ⟨570,574⟩, neighbors ⟨540,544⟩ key] do
    let .error (.alias 0 (.resolution,10,14)) := BodyLimits.Occurrence.check [adjacent] 0
      | throw (IO.userError "ordinary neighbor reused the action-let resolution")
  let [.fn method] := (file separate).items
    | throw (IO.userError "missing action for impl classification")
  -- Registration guards the only formula-body exception to the
  -- signature-only treatment of selected actions.
  let formula (kind : FnKind) : FnItem := { method with
    kind, name := ⟨"watch",key⟩, ret := .mk (.path ⟨[⟨"Temporal",key⟩],key⟩ []) key }
  let source (kind : FnKind) : St := { base with
    units := #[{ (default : Check.SrcUnit) with file := ⟨[.fn (formula kind)]⟩ }] }
  let .ok ((),registered) := Check.declareCallables.run (source .fn)
    | throw (IO.userError "parameterless formula function failed registration")
  let some (.formula _ false 0) := registered.callables.get? "watch"
    | throw (IO.userError "Temporal function lost its body or declaration unit")
  let .error _ := Check.declareCallables.run (source .action)
    | throw (IO.userError "registered a selected action as a formula")
  let owner (name : String) (params : List Ident) : ImplItem :=
    { typeParams := params, traitPath := none, traitArgs := []
      ty := ⟨name,default⟩, tyArgs := [], items := [method], span := default }
  let concrete := owner "Concrete" []
  let generic := owner "Box" [⟨"T",default⟩]
  let builtin := owner "Int" []
  let withImpl (i : ImplItem) : St :=
    { base with units := #[{ (default : Check.SrcUnit) with file := ⟨[.impl i]⟩ }] }
  let .ok ([(some receiver,none,_)],_) := Check.fnItems.run (withImpl concrete)
    | throw (IO.userError "concrete impl lost its ordinary header")
  unless receiver.text == "Concrete" do
    throw (IO.userError "ordinary header lost its concrete receiver")
  for (imp,expected) in [(generic,(0,1)),(builtin,(1,0))] do
    let .ok ([],_) := Check.fnItems.run (withImpl imp)
      | throw (IO.userError "instance method was also scheduled directly")
    let .ok ((),registered) := Check.declareCallables.run (withImpl imp)
      | throw (IO.userError "instance registration failed")
    let counts := (registered.builtinImpls.length,(registered.genericImpls.getD "Box" []).length)
    unless counts == expected do
      throw (IO.userError "impl was registered in the wrong table")
    let .ok () := BodyLimits.Occurrence.check [⟨[.impl imp]⟩] 0
      | throw (IO.userError "single instance method failed occurrence selection")
    let .error (.alias ..) := BodyLimits.Occurrence.check [⟨[.impl imp,.impl concrete]⟩] 0
      | throw (IO.userError "same action body selected under instance and direct owners")
  let ret : TypeExpr := .mk (.path ⟨[⟨"Bool",⟨585,589⟩⟩],⟨585,589⟩⟩ []) ⟨585,589⟩
  let inst := { builtin with items := [{ method with name := ⟨"bind",⟨580,584⟩⟩, ret }] }
  let .ok ((),registered) := Check.declareCallables.run (withImpl inst)
    | throw (IO.userError "failed to register the queued action")
  let .ok (some owner,queued) := (Check.pureMethodAt 30 .int "bind").run registered
    | throw (IO.userError "builtin lookup did not stamp the registered action")
  let .error _ := (BodyHistory.queue 1).run queued
    | throw (IO.userError "a nonempty queue finished with only the final pop budget")
  let .ok ([visit],drained) := (BodyHistory.queue 2).run queued
    | throw (IO.userError "queued action did not produce a single visit")
  let .instanceOf pending := visit.job
    | throw (IO.userError "queued method was checked as a direct header")
  unless pending.unit == 0 && pending.key == owner && pending.item.name.text == "bind" &&
      drained.pending.isEmpty && (drained.resAt.get? slot).isNone do
    throw (IO.userError "drain lost the registered owner or polluted the ordinary table")
  let some (.fn "read") := drained.monoRes.get? (owner,slot)
    | throw (IO.userError "queued action lost its nested argument resolution")
  let sibling : FnItem := { (default : FnItem) with
    name := ⟨"again",⟨598,603⟩⟩, ret
    body := .mk [] (.mk (.bool true) ⟨605,609⟩) ⟨604,610⟩ }
  let pair := {inst with items := inst.items ++ [sibling]}
  let .ok ((),two) := Check.declareCallables.run (withImpl pair)
    | throw (IO.userError "failed to register the two-method impl")
  let .ok (some second,both) := (Check.pureMethodAt 30 .int "again").run two
    | throw (IO.userError "lookup failed to stamp the second method")
  let .ok (some first,reused) := (Check.pureMethodAt 30 .int "bind").run both
    | throw (IO.userError "stamping skipped the first method")
  let .ok ([one,two],finished) := (BodyHistory.queue 3).run reused
    | throw (IO.userError "expected exactly two queued visits after repeated lookup")
  let .instanceOf a := one.job | throw (IO.userError "first visit lost its instance")
  let .instanceOf b := two.job | throw (IO.userError "second visit lost its instance")
  unless a.unit == 0 && b.unit == 0 && first != second && a.key == first && b.key == second &&
      a.item.name.text == "bind" && b.item.name.text == "again" && finished.pending.isEmpty do
    throw (IO.userError "stamping changed the order or origin of queued methods")
  let aliasImpl := {inst with ty := ⟨"Flag",⟨615,619⟩⟩}
  let aliasFile : File := ⟨[.type ⟨aliasImpl.ty,[],.alias ret,⟨610,626⟩⟩,.impl aliasImpl]⟩
  let start := {base with units := #[{ (default : Check.SrcUnit) with file := aliasFile }]}
  let .ok ((),typed) := Check.declareTypes.run start
    | throw (IO.userError "alias setup did not populate the name table")
  let .ok ((),constants) := (Check.declareConsts false).run typed
    | throw (IO.userError "constant setup failed for the alias impl")
  let .ok ([],_) := Check.fnItems.run constants
    | throw (IO.userError "alias method was scheduled as a concrete header")
  let .ok ((),aliases) := Check.declareCallables.run constants
    | throw (IO.userError "alias registration failed")
  let [(0,registeredAlias)] := aliases.builtinImpls
    | throw (IO.userError "alias registration lost its source unit")
  unless registeredAlias.ty.text == "Flag" && aliases.genericImpls.isEmpty && aliases.pending.isEmpty do
    throw (IO.userError "registration stamped an alias too early or used the wrong table")
  let reference (span : Span) : SExpr :=
    .mk (.path ⟨[⟨"next",span⟩],span⟩) ⟨640,648⟩
  let setting (span : Span) : Item :=
    .model ⟨⟨"M",default⟩,none,[.set ⟨"next",default⟩ (reference span) default],default⟩
  let modelFile (span : Span) : File := ⟨(file separate).items ++ [setting span]⟩
  let ready := { good with callables := good.callables.insert "next" (.action [.bool] .bool) }
  let .ok (("next",.action ..),fromModel) := (Check.callable (reference key) "next").run ready
    | throw (IO.userError "model setting did not resolve its next action")
  let some (.fn "next") := fromModel.resAt.get? (0,key.lo,key.hi)
    | throw (IO.userError "model lookup did not populate the empty ordinary dispatch slot")
  let .error (.alias 0 (.resolution,10,14)) := BodyLimits.Occurrence.check [modelFile key] 0
    | throw (IO.userError "a model setting supplied a target to an inferred Some")
  let .ok () := BodyLimits.Occurrence.check [modelFile ⟨643,647⟩] 0
    | throw (IO.userError "a distinct model setting collided with the action")
  let .ok () := BodyLimits.Occurrence.check [file separate,⟨[setting key]⟩] 0
    | throw (IO.userError "the same resolution span in a different unit was rejected")
  let boundOwner : Ident := ⟨"Bound",⟨660,665⟩⟩
  let job := BodyHistory.Job.ordinary 0 (some boundOwner,none,method)
  let receiverState := { base with
    names := base.names.insert boundOwner.text (.alias (bound key) 0)
    callables := base.callables.insert "size" (.fn [] .int) }
  let .ok (some _,entered) := job.owner.run (job.localState receiverState)
    | throw (IO.userError "an alias owner did not check its range bound")
  let some (.fn "size") := entered.resAt.get? (0,key.lo,key.hi)
    | throw (IO.userError "ordinary owner lookup failed to record its endpoint")
  let aliasSource (pos : Span) : File :=
    ⟨[.type ⟨boundOwner,[],.alias (bound pos),default⟩] ++ (file separate).items⟩
  let .error (.alias 0 (.resolution,10,14)) := BodyLimits.Occurrence.check [aliasSource key] 0
    | throw (IO.userError "an owner alias could supply the inferred Some target")
  let .ok () := BodyLimits.Occurrence.check [aliasSource ⟨501,505⟩] 0
    | throw (IO.userError "a disjoint owner alias was rejected")
  let around : Block := .mk
    [.require (branch 681) ⟨680,688⟩,stmt separate "read",.require (branch 691) ⟨690,698⟩]
    (branch 701) ⟨0,708⟩
  let .ok ((),afterBlock) := (Check.stepBlockAt 30 around .bool).run base
    | throw (IO.userError "an ordinary skipped dispatch between guards failed")
  for i in [681,separate.lo,691,701] do
    let some (.fn "read") := afterBlock.resAt.get? (0,i,i+4)
      | throw (IO.userError s!"the checked block lost its ordinary call at {i}")
  unless (afterBlock.resAt.get? (0,key.lo,key.hi)).isNone do
    throw (IO.userError "a sibling, argument or tail supplied the inferred Some target")
  let .ok ((),bad) := (Check.stepStmtAt 18 (stmt key "read")).run base
    | throw (IO.userError "aliased nested call did not reach recording")
  let some (.fn "read") := bad.resAt.get? (0,key.lo,key.hi)
    | throw (IO.userError "alias failed to put a target at the inferred Some site")
  let .error (.alias 0 (.resolution,10,14)) := BodyLimits.Occurrence.check [file key] 0
    | throw (IO.userError "the occurrence walk accepted aliased callee resolutions")
  IO.println "Checked nested calls with distinct and shared resolution spans"

#eval show IO Unit from do
  let sp : Span := ⟨2,14⟩
  let p : _root_.Surface.Path := ⟨[⟨"Option",⟨2,8⟩⟩,⟨"Some",⟨10,14⟩⟩],sp⟩
  let arg : SExpr := .mk (.bool true) ⟨15,19⟩
  let call (name : Option Ident) : SExpr := .mk (.call (.mk (.path p) sp) [.mk name arg]) ⟨2,20⟩
  let base := { start with callables := start.callables.insert "Option::Some" (.fn [.bool] (.option .bool)) }
  let .ok (a,quiet) := (Check.exprAt 16 (call none) none).run base
    | throw (IO.userError "inferred Option::Some failed")
  let .error _ := (Check.exprAt 16 (call (some ⟨"x",default⟩)) none).run base
    | throw (IO.userError "inferred Option::Some accepted a named argument")
  let .ok (b,post) := (Check.exprAt 16 (call none) (some (.option .bool))).run base
    | throw (IO.userError "Option::Some with an expected option failed")
  let some (.fn "Option::Some") := post.resAt.get? (0,sp.lo,sp.hi)
    | throw (IO.userError "expected option lost the function resolution")
  unless a.ty == .option .bool && b.ty == a.ty && (quiet.resAt.get? (0,sp.lo,sp.hi)).isNone do
    throw (IO.userError "inferred Option::Some did not keep the argument type and omit the write")
  IO.println "Checked inferred and expected Option::Some"

#eval show IO Unit from do
  let member : Span := ⟨16,22⟩
  let call (name : String) : SExpr :=
    .mk (.method (.mk (.int 3) ⟨13,14⟩) ⟨name,member⟩ []) ⟨13,24⟩
  let defs := (start.callables.insert "Int::is_odd" (.fn [.int] .bool)).insert
    "Int::to_nat" (.fn [.int] .bool)
  let base := { start with callables := defs }
  let .ok (none,probe) := (Check.actionCallAt 16 (call "is_odd")).run base
    | throw (IO.userError "method without a definition key passed the action probe")
  let .ok (v,post) := (Check.exprAt 16 (call "is_odd") none).run probe
    | throw (IO.userError "user implementation on Int failed")
  let some (.fn "Int::is_odd") := post.resAt.get? (0,member.lo,member.hi)
    | throw (IO.userError "user implementation on Int lost its method resolution")
  let .ok (w,quiet) := (Check.exprAt 16 (call "to_nat") none).run base
    | throw (IO.userError "builtin Int.to_nat failed")
  unless v.ty == .bool && w.ty == .nat && (quiet.resAt.get? (0,member.lo,member.hi)).isNone do
    throw (IO.userError "builtin Int.to_nat dispatched to a user implementation")
  let path : Span := ⟨6,10⟩
  let recv : SExpr := .mk (.call (.mk (.path ⟨[⟨"read",path⟩],path⟩) path) []) ⟨6,12⟩
  let rhs : SExpr := .mk (.method recv ⟨"to_nat",member⟩ []) ⟨6,24⟩
  let instanceStart := { base with inMono := true, callables := defs.insert "read" (.fn [] .int) }
  let .ok (none,probed) := (Check.actionCallAt 16 rhs).run instanceStart
    | throw (IO.userError "builtin method on a call failed its action probe")
  let some (.fn "read") := probed.monoRes.get? ("test",0,path.lo,path.hi)
    | throw (IO.userError "negative action probe skipped the receiver")
  let .ok (result,checked) := (Check.exprAt 16 rhs (some .nat)).run probed
    | throw (IO.userError "builtin method failed after a receiver write")
  let some (.fn "read") := checked.monoRes.get? ("test",0,path.lo,path.hi)
    | throw (IO.userError "value checking lost the receiver resolution")
  unless result.ty == .nat && (checked.monoRes.get? ("test",0,member.lo,member.hi)).isNone &&
      (checked.resAt.get? (0,member.lo,member.hi)).isNone do
    throw (IO.userError "the receiver supplied a builtin method resolution")
  IO.println "Checked user and builtin methods on Int"

#eval show IO Unit from do
  let sp : Span := ⟨13,31⟩
  let p : _root_.Surface.Path := ⟨[⟨"Rational",⟨13,21⟩⟩,⟨"from_int",⟨23,31⟩⟩],sp⟩
  let arg : SExpr := .mk (.int 1) ⟨32,33⟩
  let rhs : SExpr := .mk (.call (.mk (.path p) sp) [.mk none arg]) ⟨13,34⟩
  let functions := start.callables.insert "Rational::from_int" (.fn [.int] .bool)
  let ordinary := { start with callables := functions }
  let .ok (v,post) := (Check.exprAt 16 rhs none).run ordinary
    | throw (IO.userError "ordinary Rational::from_int call failed")
  let some (.fn "Rational::from_int") := post.resAt.get? (0,sp.lo,sp.hi)
    | throw (IO.userError "ordinary Rational call lost its function resolution")
  let .ok (w,quiet) := (Check.exprAt 16 rhs none).run { ordinary with staticOnly := true }
    | throw (IO.userError "static Rational::from_int failed")
  unless v.ty == .bool && w.ty == .rational && (quiet.resAt.get? (0,sp.lo,sp.hi)).isNone do
    throw (IO.userError "Rational intrinsic did not respect checker mode")
  IO.println "Checked ordinary and static Rational dispatch"

private def nestedAnn : TypeExpr :=
  .mk (.tuple [rangeAnn true,.mk (.tuple [rangeAnn false]) default]) default

private def pathAnn : TypeExpr := .mk (.path ⟨[⟨"T",default⟩],default⟩ []) default

private def simpleAnn (x : String) : TypeExpr :=
  .mk (.path ⟨[⟨x,default⟩],default⟩ []) default

private def mixedAnn : TypeExpr :=
  .mk (.tuple [pathAnn,simpleAnn "Self",simpleAnn "Bool",nestedAnn]) default

theorem substitutedName {env : Annotation.Context}
    (hit : env.subst.lookup "T" = some .bool) :
    Annotation.Scoped env pathAnn :=
  .localName (a := .bool) hit

/-- A generic index hit prevents scalar fallback. The original run
must have succeeded at the generic instantiation itself. -/
theorem genericShadowsScalar {s u : St} {name : String} {d a}
    (miss : s.tySubst.lookup name = none) (hit : Annotation.generic s name = true)
    (run : (Check.tyAt d (simpleAnn name)).run s = .ok (a,u)) :
    (Check.instGenericAt (d-1) (s.units[s.cur]!.pre ++ name) [] default).run s = .ok (a,u) :=
  Annotation.genericRun (home := s.cur) (x := ⟨name,default⟩)
    (p := ⟨[⟨name,default⟩],default⟩) ⟨by simp [Annotation.context,Check.scopedPath.go],fun _ _ => miss,hit⟩ run

private def importedRange : TypeExpr :=
  let bound (i : Nat) : SExpr :=
    .mk (.path ⟨[⟨"lib",⟨i,i+3⟩⟩,⟨"K",⟨i+5,i+6⟩⟩],⟨i,i+6⟩⟩) ⟨i,i+6⟩
  .mk (.range (bound 91) (bound 99) false) ⟨91,105⟩

private def appliedAnn (name : String) (args : List TypeExpr) : TypeExpr :=
  .mk (.path ⟨[⟨name,default⟩],default⟩ args) default

private def outcome := appliedAnn "Result" [pathAnn,simpleAnn "Bool"]

theorem resultScope {env : Annotation.Context} (hit : env.subst.lookup "T" = some .int)
    (off : env.generic "Result" = false) (scalar : env.generic "Bool" = false)
    (builtin : env.names.contains (env.units[env.cur]!.pre ++ "Result") = false) :
    Annotation.Scoped env outcome :=
  .result off builtin (.localName hit) (.scalar .bool scalar)

#eval show IO Unit from do
  let param : Ident := ⟨"T",default⟩
  let box : StructItem := ⟨⟨"Box",default⟩,[param],[⟨⟨"value",default⟩,outcome,default⟩],[],default⟩
  let alias : TypeItem := ⟨⟨"Wrapped",default⟩,[param],.alias (appliedAnn "Box" [pathAnn]),default⟩
  let variant : TypeItem := ⟨⟨"Choice",default⟩,[param],
    .variant [⟨⟨"Take",default⟩,.positional [outcome],default⟩],default⟩
  let generics := (start.genericTypes.insert "Wrapped" (alias,0)).insert "Choice" (variant,0)
  let input := { start with
    genericStructs := start.genericStructs.insert "Box" (box,0)
    genericTypes := generics, tySubst := [("T",.int)] }
  let shadow : TypeItem := ⟨⟨"Bool",default⟩,[param],.alias pathAnn,default⟩
  let masked := { input with genericTypes := generics.insert "Bool" (shadow,0) }
  let .error _ := (Check.tyAt 16 (simpleAnn "Bool")).run masked
    | throw (IO.userError "generic Bool fell through to the scalar")
  let .ok (.int,_) := (Check.tyAt 16 (appliedAnn "Bool" [pathAnn])).run masked
    | throw (IO.userError "generic Bool did not use its substituted argument")
  let .error _ := (Check.instTysAt 1 "Wrapped" [.int] default).run input
    | throw (IO.userError "cold generic alias succeeded without fuel for its target")
  let .ok (wrapped,filled) := (Check.instTysAt 20 "Wrapped" [.int] default).run input
    | throw (IO.userError "generic alias with nested Result failed")
  let .ok (choice,after) := (Check.instTysAt 20 "Choice" [.nat] default).run filled
    | throw (IO.userError "generic variant with a second Result failed")
  let .ok (viaPath,_) := (Check.tyAt 4 (appliedAnn "Wrapped" [pathAnn])).run after
    | throw (IO.userError "generic path did not replay at cached depth")
  unless viaPath == wrapped do throw (IO.userError "generic replay changed the struct id")
  let .ok (again,warm) := (Check.instTysAt 1 "Wrapped" [.int] default).run after
    | throw (IO.userError "generic alias was lost after a variant allocation")
  let .ok (r,final) := (Check.tyAt 2 outcome).run warm
    | throw (IO.userError "Result from the struct field did not replay")
  let some other := final.monoTypes.lookup ("$Result",[.nat,.bool])
    | throw (IO.userError "missing Result from the variant")
  unless wrapped == again && wrapped != choice &&
      final.monoTypes.lookup ("Box",[.int]) == some wrapped &&
      final.monoTypes.lookup ("Choice",[.nat]) == some choice &&
      final.monoTypes.lookup ("$Result",[.int,.bool]) == some r &&
      other != r &&
      final.monoTypes.length == 5 && final.types.size == 4 do
    throw (IO.userError "nested instance allocation changed a key, id or type argument")
  IO.println "Checked alias, struct, variant and Result cache retention"

private def mapAnn :=
  appliedAnn "Map" [importedRange,appliedAnn "Seq" [appliedAnn "Option" [
    appliedAnn "Set" [simpleAnn "u16"]]]]

theorem mapScope : Annotation.Scoped (Annotation.context start) mapAnn := by
  have width : ("u16".drop 1).copy = "16" := by
    apply String.toList_injective
    rw [String.toList_copy_drop]; rfl
  have fixed : Check.bvType? "u16" = some (.bv false 16) := by simp [Check.bvType?,width]
  have off (name) : (Annotation.context start).generic name = false := by
    simp [Annotation.context,Annotation.Context.generic,Annotation.genericKey,start]
  exact .map (off _) .range (.unary .seq (off _) (.unary .option (off _)
    (.unary .set (off _) (.scalar (.fixed fixed) (off _)))))

private def aliasPair :=
  appliedAnn "Map" [simpleAnn "U",appliedAnn "Option" [pathAnn]]

theorem aliasPairScope {env : Annotation.Context}
    (u : Annotation.Declared env "U") (t : Annotation.Declared env "T")
    (map : env.generic "Map" = false) (opt : env.generic "Option" = false) :
    Annotation.Scoped env aliasPair :=
  .map map (.declared u) (.unary .option opt (.declared t))

private def libPath : _root_.Surface.Path :=
  ⟨[⟨"lib",default⟩,⟨"T",default⟩],default⟩

private def traitAnn : TypeExpr :=
  .mk (.anyTrait ⟨[⟨"Trait",default⟩],default⟩ []) default

theorem libScope {env : Annotation.Context} {home x}
    (path : Annotation.Imported env libPath home x) :
    Annotation.Scoped env (.mk (.path libPath []) default) :=
  .imported path

theorem traitScope (env : Annotation.Context) : Annotation.Scoped env traitAnn := .trait

theorem importedScope (env : Annotation.Context) : Annotation.Scoped env importedRange := .range

#eval show IO Unit from do
  let root := { (default : Check.SrcUnit) with uses := [("lib",1)] }
  let home := { (default : Check.SrcUnit) with pre := "leaf::" }
  let item : ConstItem := ⟨⟨"K",default⟩,simpleAnn "Int",none,default⟩
  let constant : Check.ConstDef := ⟨item,1,some (.mk (.int 4) default),1,false⟩
  let b := { start with units := #[root,home], consts := start.consts.insert "leaf::K" constant }
  let param : Ident := ⟨"T",default⟩
  let box : StructItem := ⟨⟨"Box",default⟩,[param],[],[],default⟩
  let fn := { (default : FnItem) with name := ⟨"interval",default⟩, ret := importedRange }
  let imp : ImplItem := { typeParams := [param], traitPath := none, traitArgs := []
                          ty := box.name, tyArgs := [pathAnn], items := [fn], span := default }
  let active := { b with inMono := true
                         genericStructs := b.genericStructs.insert "Box" (box,0)
                         genericImpls := b.genericImpls.insert "Box" [(0,imp)] }
  let .ok (.def_ id,allocated) := (Check.instTysAt 20 "Box" [.int] default).run active
    | throw (IO.userError "generic owner allocation failed")
  let .ok ((),stamped) := (Check.ensureMonoAt 32 id).run allocated
    | throw (IO.userError "instance signature with imported bounds failed")
  let some (.const "leaf::K") := stamped.resAt.get? (0,91,97)
    | throw (IO.userError "instance setup skipped the declaration's ordinary resolution")
  unless stamped.pending.length == 1 && stamped.inMono && stamped.within == some "test" &&
      (stamped.monoRes.get? ("test",0,91,97)).isNone do
    throw (IO.userError "instance setup wrote the caller slot or lost its owner")
  let read : SExpr := .mk (.path ⟨[⟨"read",⟨111,115⟩⟩],⟨111,115⟩⟩) ⟨110,116⟩
  let lower : SExpr := .mk (.call read []) ⟨110,118⟩
  let interval : TypeExpr := .mk (.range lower (.mk (.int 4) ⟨120,121⟩) true) ⟨110,121⟩
  let caller := { active with callables := active.callables.insert "read" (.fn [] .int) }
  let .ok (_,checked) := (Check.tyAt 22 (appliedAnn "Option" [interval])).run caller
    | throw (IO.userError "range endpoint call in a specialized annotation failed")
  let some (.fn "read") := checked.monoRes.get? ("test",0,111,115)
    | throw (IO.userError "range endpoint missed the caller's specialized resolution")
  unless (checked.resAt.get? (0,111,115)).isNone &&
      (checked.monoRes.get? ("test",0,110,116)).isNone do
    throw (IO.userError "endpoint resolution leaked to the ordinary table or expression span")
  let .ok (a,mid) := (Check.tyAt 18 importedRange).run b
    | throw (IO.userError "imported constant bound failed")
  let .ok (t,_) := (Check.tyAt 22 importedRange).run mid
    | throw (IO.userError "cached imported bound failed")
  unless a == .range "leaf::K" "(leaf::K - 1)" && a == t do
    throw (IO.userError "range replay lost the constant home or upper adjustment")
  let .ok (m,after) := (Check.tyAt 22 mapAnn).run b
    | throw (IO.userError "map with imported range key failed")
  let .ok (n,_) := (Check.tyAt 24 mapAnn).run after
    | throw (IO.userError "cached map replay failed")
  unless m == .map a (.seq (.option (.set (.bv false 16)))) && m == n do
    throw (IO.userError "nested container replay changed a bound or a fixed width")
  let aliases := (b.names.insert "T" (.alias mapAnn 0)).insert "U" (.alias pathAnn 0)
  let base := { b with names := aliases }
  let .error _ := (Check.typeNamedAt 1 "U" ⟨"U",default⟩).run base
    | throw (IO.userError "unexpected cold alias success at one fuel")
  let .ok (fresh,filled) := (Check.typeNamedAt 26 "U" ⟨"U",default⟩).run base
    | throw (IO.userError "alias chain failed to fill the cache")
  let .ok (cached,_) := (Check.typeNamedAt 1 "U" ⟨"U",⟨123,124⟩⟩).run filled
    | throw (IO.userError "alias did not replay at one fuel")
  unless fresh == m && cached == m && filled.aliasTys.get? "T" == some m do
    throw (IO.userError "alias chain lost the imported range or intermediate type")
  let .ok (first,afterPair) := (Check.tyAt 26 aliasPair).run base
    | throw (IO.userError "nested type aliases did not check")
  let .ok (second,_) := (Check.tyAt 5 aliasPair).run afterPair
    | throw (IO.userError "nested type aliases did not replay from the key cache")
  unless first == .map m (.option m) && first == second do
    throw (IO.userError "map key and nested value disagreed on a shared alias")
  let importedNames := b.names.insert "leaf::T" (.alias (simpleAnn "Bool") 1)
  let external := { b with names := importedNames.insert "T" (.alias (simpleAnn "Int") 0) }
  let imported : TypeExpr := .mk (.path libPath []) default
  let loopHome := { home with uses := [("back",0)] }
  let loopState := { external with units := #[root,loopHome], tySubst := [("T",.nat)] }
  let roundTrip : TypeExpr := .mk (.path
    ⟨[⟨"lib",default⟩,⟨"back",default⟩,⟨"T",default⟩],default⟩ []) default
  let .ok (.nat,_) := (Check.tyAt 1 roundTrip).run loopState
    | throw (IO.userError "path back to the caller lost the local substitution")
  let .ok (.bool,foreign) := (Check.tyAt 16 imported).run external
    | throw (IO.userError "lib::T did not select the imported alias")
  let .ok (.bool,warm) := (Check.tyAt 2 imported).run foreign
    | throw (IO.userError "lib::T missed its qualified cache entry")
  let .error _ := (Check.tyAt 16 traitAnn).run warm
    | throw (IO.userError "unselected trait resolved")
  let chosen := { warm with plain := [("Trait","T")] }
  let .ok (.int,impl) := (Check.tyAt 16 traitAnn).run chosen
    | throw (IO.userError "trait did not use its selected local alias")
  let .ok (.int,_) := (Check.tyAt 3 traitAnn).run impl
    | throw (IO.userError "selected alias did not replay")
  unless impl.aliasTys.get? "leaf::T" == some .bool && impl.aliasTys.get? "T" == some .int do
    throw (IO.userError "local and imported aliases collided")
  let scalars := { b with staticOnly := true, plain := [("Trait","Rational")] }
  let .ok (.rational,_) := (Check.tyAt 3 traitAnn).run scalars
    | throw (IO.userError "static scalar fallback failed")
  let .ok (.rational,_) := (Check.tyAt 3 (simpleAnn "Rational")).run scalars
    | throw (IO.userError "local scalar fallback failed")
  let .error _ := (Check.tyAt 16 (simpleAnn "Result")).run b
    | throw (IO.userError "builtin Result accepted zero arguments")
  IO.println "Checked fresh and cached imported bounds and nested container types"

#eval show IO Unit from do
  let b := { start with tySubst := [("T",.bool),("Bool",.nat)], selfTy? := some .int }
  let .ok (t,mid) := (Check.tyAt 12 mixedAnn).run b
    | throw (IO.userError "mixed annotation failed")
  let .ok (u,_) := (Check.tyAt 14 mixedAnn).run mid
    | throw (IO.userError "mixed replay failed")
  unless t == .tuple [.bool,.int,.nat,.tuple [.range "0" "3",.tuple [.range "0" "2"]]] && t == u do
    throw (IO.userError "tuple lost its substitution or Self")
  let .ok (.bool,_) := (Check.tyAt 8 (simpleAnn "Self")).run {b with tySubst := [("Self",.bool)]}
    | throw (IO.userError "Self did not honor substitution precedence")
  let pureStart := { start with callables := start.callables.insert "take" (.fn [] pair) }
  let .ok (none,a) := (Check.actionCallAt 12 callExpr).run pureStart
    | throw (IO.userError "pure function passed the action probe")
  let .ok (_,z) := (Check.exprAt 12 callExpr none).run a
    | throw (IO.userError "pure value check failed")
  let some (.fn "take") := (ctx z).resAtRec 0 ⟨13,17⟩
    | throw (IO.userError "pure value lost the callee write")
  let p : _root_.Surface.Path := ⟨[⟨"Some",⟨13,17⟩⟩],⟨13,17⟩⟩
  let inferred : SExpr := .mk (.call (.mk (.path p) p.span) [.mk none literal]) ⟨13,20⟩
  let .ok (_,without) := (Check.exprAt 12 inferred none).run start
    | throw (IO.userError "inferred Some failed")
  unless ((ctx without).resAtRec 0 p.span).isNone do
    throw (IO.userError "inferred Some unexpectedly wrote a callee target")
  IO.println "Checked local type scope, pure dispatch and inferred Some"

theorem nestedClosed : ¬ Annotation.NeedsLookup nestedAnn := by
  have closed (i : Bool) : ¬ Annotation.NeedsLookup (rangeAnn i) := by
    intro need
    cases need with
    | range bad => exact bad ⟨0,3,_,_,rfl,rfl⟩
  intro h
  cases h with
  | component mem child =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact closed true child
    cases child with
    | component m c =>
      simp only [List.mem_singleton] at m
      exact closed false (m ▸ c)

theorem nestedOpen : Annotation.NeedsLookup
    (.mk (.tuple [nestedAnn,pathAnn]) default) :=
  .component (.tail _ (.head _)) .path

#eval show IO Unit from do
  let .ok (a,u) := (Check.tyAt 10 nestedAnn).run start
    | throw (IO.userError "fresh literal endpoint check failed")
  let .ok (b,_) := (Check.tyAt 12 nestedAnn).run { u with tySubst := [("T",.bool)] }
    | throw (IO.userError "cached literal endpoint check failed")
  unless a == .tuple [.range "0" "3", .tuple [.range "0" "2"]] && a == b do
    throw (IO.userError "nested inclusive and exclusive ranges failed to replay")
  let .ok (.bool,_) := (Check.tyAt 10 pathAnn).run { start with tySubst := [("T",.bool)] }
    | throw (IO.userError "missing Bool substitution")
  let .ok (.int,_) := (Check.tyAt 10 pathAnn).run { start with tySubst := [("T",.int)] }
    | throw (IO.userError "missing Int substitution")
  IO.println "Checked nested range replay and substitution-dependent annotations"

/-- A change in the result type is visible even when the key, item,
arity and action kind stay the same. -/
theorem pairSignature {z : St} (kept : Calls.Link actionStart z)
    (unique : z.callableOrder.Nodup) :
    BodyHistory.signature (z.callables.get? "take") = some ⟨[],true,pair⟩ := by
  have decl : BodyHistory.Declaration actionStart "take" takeFn 0 ⟨[],true,pair⟩ := by
    refine ⟨?_,?_,rfl,rfl⟩
    · simp [actionStart]
    · simp [actionStart,BodyHistory.signature]
  exact (kept.keep unique decl).callable

theorem changedResult :
    Calls.Link actionStart (pairRecord true) ∧
    ¬ Calls.Link actionStart { (pairRecord true) with
      callables := actionStart.callables.insert "take" (.action [] .bool) } := by
  refine ⟨.same rfl rfl rfl,?_⟩
  intro substituted
  have hit := pairSignature substituted (by simp [pairRecord,actionStart,start])
  simp [BodyHistory.signature,pair] at hit

private def seven : SExpr := .mk (.int 7) ⟨608,609⟩

/-- Replay a single site with a new expected type. The second call
satisfies Progress and passes the site check while changing the raw read.
It is outside the committed statement trace. -/
theorem slotReplay :
    ∃ v post w later,
      (Check.exprAt 4 seven none).run start = .ok (v,post) ∧
      (Check.exprAt 4 seven (some .nat)).run post = .ok (w,later) ∧
      BodyHistory.Pass.Progress true post later ∧
      v.ty = .int ∧ w.ty = .nat ∧
      TypeWrite.slot post "test" seven.sp = some .int ∧
      (ctx later).tyAtRec 0 seven.sp = some .nat ∧
      TypeWrite.Survives (ctx post) post seven.sp ∧
      BodyLimits.site (ctx later) seven.sp = .ok () ∧
      ¬ TypeWrite.Survives (ctx later) post seven.sp := by
  let post := { start with typed := #[("",seven.sp,.int)], tyAt := start.tyAt.insert (0,608,609) .int }
  let inner := { post with tyAt := post.tyAt.insert (0,608,609) .int }
  let later := { inner with
    typed := #[("",seven.sp,.int),("",seven.sp,.nat)]
    tyAt := inner.tyAt.insert (0,608,609) .nat
    typeClash := inner.afterType .expression none seven.sp .int }
  have first : (Check.exprAt 4 seven none).run start =
      .ok ({ ty := .int, lit := some 7 },post) := by
    rw [Check.exprAt,StateT.run_bind,Check.exprInnerAt,StateT.run_bind]
    have body : (Check.exprBodyAt 2 seven none).run start =
        .ok ({ ty := .int, lit := some 7 },start) := by rfl
    rw [body,BodyHistory.okBind]
    simp [Check.unit,StateT.run_bind,StateT.run_get,StateT.run_set,
      post,start,seven,Expr.sp]
    rfl
  have again : (Check.exprAt 4 seven (some .nat)).run post =
      .ok ({ ty := .nat, lit := some 7 },later) := by
    rw [Check.exprAt,StateT.run_bind,Check.exprInnerAt,StateT.run_bind]
    have body : (Check.exprBodyAt 2 seven (some .nat)).run post =
        .ok ({ ty := .int, lit := some 7 },post) := by rfl
    rw [body,BodyHistory.okBind]
    simp [Check.unit,StateT.run_bind,StateT.run_get,StateT.run_set,
      post,start,seven,Expr.sp]
    rfl
  refine ⟨_,_,_,_,first,again,((BodyHistory.Pass.step 4).exprAt _ _).progress again,
    rfl,rfl,?_,?_,⟨by intro h; contradiction,?_⟩,?_,?_⟩
  · simp [TypeWrite.slot,seven,Expr.sp,post,start]
  · simp [ctx,Cx.tyAtRec,Cx.forCall,seven,Expr.sp,later,inner,post,start]
  · simp [TypeWrite.slot,ctx,Cx.tyAtRec,Cx.forCall,post,start]
  · simp [BodyLimits.site,BodyLimits.typeSite,BodyLimits.typed,BodyLimits.layout,
      Bind.bind,Except.bind,Cx.tyAtRec,Cx.wantAtRec,ctx,Cx.forCall,seven,Expr.sp,
      later,inner,post,start,St.afterType]
    rfl
  · intro kept
    have h := kept.2
    simp [TypeWrite.slot,ctx,Cx.tyAtRec,Cx.forCall,seven,later,inner,post,start,Expr.sp] at h

/-- A local push and a fresh temporary preserve the selected slot,
including the failure of an out-of-run replay to preserve it. -/
theorem slotAfterBinding :
    ∃ v post w later,
      (Check.exprAt 4 seven none).run start = .ok (v,post) ∧
      (Check.exprAt 4 seven (some .nat)).run post = .ok (w,later) ∧
      TypeWrite.Survives ((ctx post).deeper.bind "(tuple)") post seven.sp ∧
      ¬ TypeWrite.Survives ((ctx later).deeper.bind "(tuple)") post seven.sp := by
  obtain ⟨v,post,w,later,first,again,_,_,_,_,_,keep,_,lost⟩ := slotReplay
  exact ⟨v,post,w,later,first,again,keep.ofCaller rfl,fun h => lost (h.ofCaller rfl)⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt

open Pipeline.Surface.Tr.Fragment.Whole.Records in
#eval show Lean.CoreM Unit from do
  let proofs := [
    ``valueNil, ``actionNil, ``returnSelf, ``guardCons, ``actionIf, ``actionBlock,
    ``returnStruct, ``stateResult, ``stepsCons, ``blockRun, ``stepBlockRun, ``valuesCons,
    ``stepsInduction, ``valuesInduction, ``unannotatedRun, ``valueName, ``valueIf,
    ``valueBlock, ``guardRun, ``scopeExtend, ``entryUnique, ``noOtherReplay, ``wrapValue,
    ``wrapAction, ``handlesTerm, ``noBoolAsInt, ``noBoolToIntReturn, ``receiverPresent,
    ``valueSuffix, ``actionSuffix, ``annotatedTail, ``rhsRun, ``letTerm, ``valuePattern,
    ``valueInduction, ``ordinary, ``stepName, ``stepPattern, ``stepMatch, ``stepBound,
    ``binaryDraw, ``stepDraw, ``actionInduction,
    ``patternCaller, ``moveCaller, ``tuplePlan, ``tupleMissing, ``tupleCheck,
    ``tupleMove, ``wildPost, ``noCycle, ``wildRead, ``matchMove,
    ``bindingCaller, ``sourceBool, ``namedSlotMove, ``namedSlotLayout, ``missingSlot,
    ``pairReads, ``initScope, ``stateScope, ``checkedEntries, ``committedOfSource,
    ``BodyHistory.bindRun, ``BodyHistory.bindResult, ``BodyHistory.okBind,
    ``BodyHistory.recorded, ``BodyHistory.passes, ``BodyHistory.scheduled,
    ``BodyHistory.checkedHistory, ``BodyHistory.scopeRun, ``BodyHistory.inUnitRun,
    ``BodyHistory.withSubstRun, ``BodyHistory.withBodyRun, ``BodyHistory.withSelfTyRun,
    ``BodyHistory.definitionRun, ``BodyHistory.dispatch_eq, ``BodyHistory.visitBlock,
    ``BodyHistory.parametersRun, ``BodyHistory.At.installed, ``BodyHistory.checkedAt,
    ``BodyHistory.atUnique, ``BodyHistory.pickRun,
    ``BodyBindings.visiblePush, ``BodyBindings.latest, ``BodyBindings.patternTrace,
    ``BodyBindings.patternRun, ``BodyBindings.patternVisible, ``BodyBindings.stepRun,
    ``BodyBindings.targetOrigins, ``BodyBindings.introducedOrigins, ``BodyBindings.planRun,
    ``BodyBindings.planReads, ``BodyBindings.valueReads, ``BodyBindings.actionReads,
    ``valueHead, ``actionHead, ``valueSuffixes, ``actionSuffixes, ``traceBlock,
    ``traceResult, ``BlockTrace.ordinary, ``plainAt, ``StmtReached.plain,
    ``BodyLimits.Scanned.notGuarded, ``BodyLimits.Scanned.notTry,
    ``checkedStatements, ``checkedReached, ``writeScope, ``nameScope, ``predicateResult,
    ``selectedKeyUnique, ``stateEntry, ``checkedRoot, ``BodyLimits.roots_installed,
    ``BodySound.recordingAtEntry, ``BodySound.selectedTables, ``checkedRootLookup,
    ``BodyLimits.length_le_cost, ``BodyLimits.scanCost, ``oneOfPath, ``patternCost,
    ``actionLetCost, ``Move.cost, ``StmtPath.room, ``StmtReached.letRoom, ``tightLet,
    ``BodyLimits.scanBlock, ``BodyLimits.BlockScan.suffix, ``BodyLimits.BlockScan.tail,
    ``BodyLimits.Scanned.actionRoom, ``BodyLimits.Scanned.branches,
    ``BodyLimits.Scanned.actionBlock, ``BodyLimits.Scanned.stateRecord,
    ``StmtPath.scanned, ``StmtReached.scannedTail, ``stepIfInduction, ``actionLeaf,
    ``actionChain, ``ActionReached.translateTail, ``missingElse, ``tightElse,
    ``BodyLimits.BlockScan.oneOf, ``BodyLimits.BlockScan.guard, ``BodyLimits.BlockScan.matchGuard,
    ``StmtReached.choiceRead, ``choiceRun, ``StmtReached.letCases, ``NonCall.negative,
    ``NonCall.noProbe, ``Rhs.unannotated, ``StepRhs.unannotated, ``Rhs.nameReads,
    ``NonCall.nameReads, ``StmtReached.drawReads, ``Separate.bind, ``Separate.binding,
    ``Separate.move, ``StmtPath.separate, ``Frame.installName, ``Frame.afterName, ``Frame.afterChoice,
    ``BodyLimits.BlockScan.predicateAnnotation, ``BodyLimits.BlockScan.actionAnnotation,
    ``replayRead, ``StmtReached.notChoice, ``StmtReached.predicateRead, ``StmtReached.actionRead,
    ``StmtReached.matchRead,
    ``BodyLimits.BlockScan.ordinary, ``BodyLimits.BlockScan.bound, ``BodyLimits.BlockScan.draw,
    ``Annotation.contextAfter, ``Annotation.localName, ``Annotation.scalarName,
    ``Annotation.Caches.trans, ``Annotation.Caches.checked, ``Annotation.Caches.typeRun,
    ``Annotation.Caches.listRun, ``Annotation.resultCheck, ``Annotation.resultCached, ``resultScope,
    ``Annotation.argsAgree, ``Annotation.genericRun, ``Annotation.instanceArgs,
    ``Annotation.instanceCached, ``Annotation.filledInstance, ``Annotation.Scoped.agree, ``StmtPath.typeScope, ``StmtPath.indexes, ``StmtReached.declaration,
    ``Annotation.contextEq, ``Annotation.boundIdentity, ``Annotation.boundAfter, ``Annotation.boundAgree, ``Annotation.rangeAgree, ``importedScope,
    ``Annotation.unaryRun, ``Annotation.mapRun, ``Annotation.namedReplay,
    ``Annotation.missingName, ``Annotation.namedAgree, ``Annotation.localPathRun, ``Annotation.importedRun, ``Annotation.importedAgree,
    ``Annotation.traitRun, ``Annotation.traitAgree, ``libScope, ``traitScope,
    ``Annotation.declaredRun, ``Annotation.declaredAgree, ``StmtReached.annotationTables, ``aliasPairScope, ``mapScope,
    ``substitutedName, ``genericShadowsScalar,
    ``Annotation.endpoint, ``Annotation.literalBound, ``Annotation.same, ``Annotation.checked, ``StmtReached.annotation, ``nestedClosed, ``nestedOpen,
    ``NonCall.noKey, ``LetLookups.noCall, ``LetLookups.ordinary, ``LetLookups.stepReads,
    ``LetLookups.valueReads, ``pairNoAction,
    ``annotationOwner, ``actionCallOwner, ``exprOwner, ``probeOwner, ``BeforeRhs.owner,
    ``guardBoolean, ``annotationEffect, ``probeEffect, ``rhsEffect, ``Frame.afterCheck,
    ``patternPost, ``RhsChildren.translate, ``valueCases, ``StmtReached.boundWrites,
    ``Frame.afterStep, ``actionLet, ``actionCases, ``children, ``committedRecording,
    ``StmtPath.recording, ``noLostRecording,
    ``BodyLimits.Scanned.stateValue, ``directRun, ``directReturn, ``callReturn, ``stepReturn,
    ``tailValueCall, ``noQuantifiedGuardStep,
    ``bareConstructorShort, ``ctorPayloadsNonempty, ``bareConstructorReady,
    ``constructorSeen, ``bareConstructorRoom, ``bareConstructorScanned,
    ``missingState, ``guardName,
    ``slotDepth, ``slotRoles, ``Spare.deeper, ``Spare.bind,
    ``Spare.binding, ``Spare.move, ``StmtPath.spare, ``Frame.temp,
    ``Guard.variableRead, ``Guard.Reads.field, ``Guard.protectedTemp, ``Guard.unchanged,
    ``Guard.empty, ``Guard.named, ``Guard.letsAppend, ``Guard.readyAppend, ``Guard.Valid.joined,
    ``Guard.Reads.tag, ``Guard.Reads.payload, ``Guard.Valid.wrapped,
    ``Guard.fieldBudget, ``Guard.FieldBudget.cons, ``Guard.Fields.run, ``Guard.tupleLayout,
    ``Guard.sameCtor, ``Guard.sameLay, ``Guard.Reads.cast, ``Guard.Fields.payload,
    ``Guard.Lexical.frame, ``Guard.Valid.before, ``Guard.ordered, ``Guard.zipLayouts,
    ``Guard.positionalOrder, ``Guard.fieldFound, ``Guard.namedOrder,
    ``Guard.checked, ``Guard.matching,
    ``someEmptyBinding, ``someBareConstructor,
    ``Frame.singleBinding, ``complexBinding,
    ``destructRun, ``Frame.retarget, ``Frame.preserve, ``Frame.aliasResult, ``Frame.boundWildcard,
    ``leafTable, ``leafGuard,
    ``TupleTargets.bind, ``TupleNamespaces.binding, ``StmtPath.tupleTargets, ``Guard.loopSeen,
    ``TupleLet.Valid.append, ``TupleLet.named, ``TupleLet.aliasSlot, ``TupleLet.nestedSlot,
    ``TupleLet.reflexive, ``TupleLet.checked, ``TupleLet.binding, ``coercedPair,
    ``Guard.lookupIndex, ``Guard.payloads, ``Guard.tableOfLookup, ``Guard.variantRun,
    ``Guard.ctorInfo, ``Guard.preferred, ``Guard.replayVariants, ``Guard.lookupAgreement,
    ``Guard.tableOfResolution, ``Guard.preferredTable,
    ``Guard.Observed.roleAt, ``Guard.Observed.path, ``Guard.Observed.binding, ``Guard.Observed.constructor,
    ``Guard.Observed.first, ``Guard.Observed.retains, ``Guard.Observed.selected,
    ``Guard.Observed.shortWrite, ``Guard.Observed.shortLookups, ``Guard.Observed.shortBinding,
    ``Guard.bareHit, ``Guard.bareMiss, ``Guard.ShortTables.transfer, ``Guard.probeThen,
    ``Guard.ShortTables.lookups, ``laterAllocation,
    ``Guard.scopeEq, ``Guard.foundIndex, ``Guard.Prefix.resolve, ``Guard.Prefix.table,
    ``Guard.Prefix.path, ``Guard.Prefixes.lookups, ``StmtPath.guardDepth, ``constructorReads,
    ``importedPrefix, ``importedLookups, ``nestedLookups, ``effectAlone, ``changedGlobal,
    ``BodyHistory.Index.step, ``BodyHistory.Index.stateAt, ``BodyHistory.Pass.unitAt,
    ``BodyHistory.Pass.intervals, ``BodyHistory.Pass.noOpaque, ``BodyHistory.Pass.registry,
    ``BodyHistory.guardInterval, ``Guard.orderedPrefixes, ``BodyHistory.committedConstructorTables,
    ``StmtPath.actionOccurrence, ``constructorFacts,
    ``Calls.scannedKey, ``Calls.keyRead, ``Calls.declarationAt, ``Calls.probeWrite,
    ``Calls.written, ``Calls.noSite, ``Calls.CallSite.bound, ``Calls.CallSite.value,
    ``Log.Progress.insert, ``Log.resultRun, ``Log.instanceRun,
    ``Log.write, ``Log.step, ``Log.visitLog, ``Log.sequence, ``Log.noOperations,
    ``Log.Chain.boundary, ``Log.blockBoundary, ``Log.origin, ``Log.Origin.read,
    ``Log.afterBlock, ``Log.sameVisit, ``Log.noShadow, ``Log.atHead,
    ``Log.Retained.dispatch, ``Calls.valueBody, ``Calls.genericWrite, ``Calls.ordinaryScalar, ``Calls.directWrite,
    ``Calls.Setup.matching, ``Calls.Setup.stamp, ``Calls.Setup.ensure, ``Calls.Setup.pureMethod,
    ``Calls.Setup.scopePath, ``Calls.Setup.qualify, ``Calls.Setup.result,
    ``Calls.Setup.instantiate, ``Calls.Setup.alias, ``Calls.Setup.named,
    ``Apart.quiet, ``Apart.seq, ``Apart.ret, ``Apart.getState, ``Apart.failure,
    ``Apart.branch, ``Apart.listMap, ``Apart.body, ``Apart.endpoint, ``Apart.ty,
    ``Sites.mark, ``Sites.many, ``Sites.arg, ``Sites.stmt, ``Sites.optional,
    ``Calls.Setup.receiverKey, ``Calls.Setup.methodKey, ``Calls.Setup.displayQuiet,
    ``Calls.arguments, ``Apart.changeState, ``Apart.attempt, ``Apart.generic,
    ``Apart.note, ``Apart.actuals, ``Apart.different, ``Apart.argsClear,
    ``Apart.methodParts, ``Apart.callParts, ``Apart.pathSpan, ``Apart.genericParts, ``Apart.action,
    ``Apart.Safe.defOf, ``Apart.Safe.showQ, ``Apart.Safe.bvWant, ``Apart.Safe.expectTy,
    ``Apart.Safe.variantCtors, ``Apart.Safe.structFields, ``Apart.Safe.structPattern,
    ``Apart.Safe.bind, ``Apart.Safe.addRef, ``Apart.Safe.addStep, ``Apart.Safe.enter,
    ``Apart.Safe.leave, ``Apart.Safe.scope, ``Apart.Safe.missing, ``Apart.Safe.resolveCtorAt,
    ``Apart.Safe.letPatternAt, ``Apart.Safe.patternAt, ``Apart.Safe.positional,
    ``Apart.annotation, ``Apart.statement, ``Sites.statementChange,
    ``Apart.eachStep, ``Apart.blockParts, ``Apart.valueBlock, ``Apart.stepBlock,
    ``Apart.Safe.allM, ``Apart.Safe.go, ``Apart.Safe.finite, ``Apart.Safe.notePat,
    ``Apart.Safe.exhaustive, ``Apart.valueDomain, ``Apart.typeDomain, ``Apart.binders,
    ``Apart.clearBlock, ``Apart.stepBranch, ``Apart.ifParts, ``Apart.tail,
    ``Calls.Setup.declaration, ``Apart.Values.down, ``Apart.Values.prev, ``Apart.Values.here,
    ``Apart.Safe.unit, ``Apart.Safe.q, ``Apart.Safe.lookup, ``Apart.Safe.usedCtor,
    ``Apart.Safe.usedCtorPath, ``Apart.Safe.needsContextAt, ``Apart.Safe.needsContext,
    ``Apart.Safe.scalarType?, ``Apart.Safe.derivedField, ``Apart.Safe.constTyAt,
    ``Apart.Safe.pathExprAt, ``Apart.innerTables, ``Apart.inner, ``Apart.Safe.findM?,
    ``Apart.defaultClear, ``Apart.sameType, ``Apart.mapParts, ``Apart.simple, ``Sites.noChange,
    ``Apart.Safe.ensureMonoAt, ``Apart.Safe.defKey?At, ``Apart.Safe.methodKey, ``Apart.Safe.pureMethodAt,
    ``Apart.selfCall, ``Apart.method, ``Apart.call, ``Apart.dispatch,
    ``Apart.binderDomain, ``Apart.comprehension, ``Apart.fields,
    ``Apart.Safe.discard, ``Apart.guarded, ``Apart.plainMatch,
    ``Apart.expectedTables, ``Apart.Safe.expectedV, ``Apart.Safe.pairCheckedV, ``Apart.Safe.binaryValuesAt,
    ``Apart.operands, ``Apart.chain, ``Apart.Bodies.prev, ``Apart.Bodies.probe, ``Apart.pairRhs, ``Apart.pair,
    ``Apart.defaultBinary, ``Apart.typedChain, ``Apart.binary, ``Apart.loopThen, ``Apart.conditional,
    ``Sites.fileRoom, ``Sites.AtLeast.member, ``Sites.AtMost.others, ``Sites.reservedBody, ``Sites.outside,
    ``Sites.Outside.function, ``Sites.otherSource, ``Sites.distinctDirect, ``Sites.otherDirect, ``Sites.directNeighbors,
    ``Sites.uniqueOwner, ``Sites.directOwner, ``Sites.directHeader, ``Sites.instanceSeparate,
    ``Sites.instanceNeighbor, ``Sites.instanceSource,
    ``Registry.Keep.same, ``Registry.Keep.trans, ``Registry.Sources.start, ``Registry.Sources.addBuiltin,
    ``Registry.Sources.addGeneric, ``Registry.Sources.push, ``Registry.Sources.drain, ``Registry.Sources.visits,
    ``Sites.queuedSource, ``Sites.neighbors,
    ``Log.advance_stampImplAt, ``Log.advance_ensureMonoAt, ``Log.advance_pureMethodAt, ``Log.frame,
    ``Registry.types, ``Registry.consts, ``Sites.declared, ``Sites.sources,
    ``Sites.Surrounds.run, ``Sites.through, ``Sites.writer,
    ``StmtReached.placed, ``StmtReached.ordinaryWriter,
    ``Sites.Installs.note, ``Sites.Installs.atVisit,
    ``Sites.Flow.children, ``Sites.Flow.prefix, ``Sites.preceding,
    ``Sites.Installs.earlier, ``Sites.Installs.head, ``Sites.Installs.children, ``Sites.Installs.later,
    ``StmtReached.localWrite,
    ``Sites.Ready.along, ``Sites.Ready.visit, ``Sites.Ready.block, ``Sites.Ready.model,
    ``Sites.Other.apart, ``Sites.OrdinaryWrite.visit, ``StmtReached.ordinaryWrite,
    ``Ordinary.note, ``Ordinary.Good.ofExpr, ``Ordinary.Safe.noteRes, ``Ordinary.Safe.noteOther,
    ``Ordinary.step, ``Ordinary.Safe.declarations, ``Ordinary.Safe.model, ``Ordinary.itemOK,
    ``Ordinary.Good.resolveModel, ``Ordinary.start, ``Ordinary.transfer, ``Ordinary.Safe.checkedBlock,
    ``Ordinary.carry, ``Ordinary.selectedBlock,
    ``Sites.LocalWrite.excluded, ``StmtReached.noInherited, ``letLookups,
    ``Calls.CallSite.actuals, ``StmtReached.boundScan, ``InlineScan.checks, ``StmtReached.boundLayouts,
    ``Calls.probeInputs, ``Calls.argumentCount, ``StmtReached.boundArity, ``InlineScan.arity, ``InlineScan.room,
    ``parameterLayouts, ``bindArguments, ``inlineTerms,
    ``StmtPath.pickFresh, ``Picks.closedKeys, ``Picks.preserved, ``Picks.present,
    ``Picks.updates, ``Picks.loop, ``Picks.mapsChild,
    ``BodyExpr.exprPreserves, ``BodyExpr.probePreserves, ``Frame.restore, ``annotationPreserves, ``BeforeRhs.preserves,
    ``Picks.inputs, ``Picks.scans, ``Picks.setLayout, ``Picks.mapLayout,
    ``BodyHistory.Slots.Domain.root, ``BodyHistory.Slots.Domain.operands, ``BodyHistory.Slots.Domain.survives,
    ``scannedSite, ``checkedLayout, ``Picks.operand, ``Picks.checkedMaps, ``Picks.checkedDraw,
    ``Picks.scannedCount, ``Picks.repeated,
    ``Destination.toNatTerm, ``Destination.natPartsTerm, ``Destination.natMeetTerm,
    ``Destination.natLayout, ``Destination.natReady,
    ``Destination.requirements, ``Destination.valueScan, ``Destination.finish, ``rhsChecked,
    ``Picks.Operand.lastVisit, ``Picks.terms, ``actionLetChildren,
    ``Pipeline.Surface.Tr.Fuel.atType,
    ``Picks.evaluated, ``Picks.intervalSize, ``Picks.observedRange, ``Picks.observedVariable,
    ``Picks.exclusive, ``Picks.rangeCount, ``Picks.literalEnd, ``Picks.observedInterval,
    ``Picks.rangeTranslation, ``Picks.observations,
    ``Picks.setSlot, ``Picks.constantTerm, ``Picks.constantCount, ``Picks.constantTranslation,
    ``Picks.simpleDest, ``Picks.scalarKeyElement,
    ``Picks.literalCount, ``Picks.initializerCount,
    ``Picks.literalMembers, ``Picks.literalSize, ``Picks.atomElement, ``Picks.plainElement,
    ``Picks.scalarElements, ``Picks.observedLiteral, ``Picks.literalTranslation,
    ``Picks.observedEmpty, ``Picks.count, ``Picks.Operand.room,
    ``Calls.probeTrace, ``StmtPath.receiverFresh, ``Invoke.visits, ``Invoke.sequence, ``Invoke.inputs,
    ``Invoke.Prefix.caller, ``Invoke.bind, ``Invoke.inline, ``invocations,
    ``branchRun,
    ``Sites.noOrdinary,
    ``Calls.probeChildren, ``Calls.builtinChildren, ``Calls.wrapperTables, ``Calls.valueChildren,
    ``Sites.AtMost.suffixCons, ``Sites.children, ``Sites.earlier, ``Sites.later, ``Sites.headChange,
    ``StmtReached.inherited, ``Calls.methodWrite, ``Calls.callWrite, ``Calls.notVeto, ``exprBodyOwner,
    ``Sites.AtLeast.seq, ``Sites.AtMost.split, ``Sites.AtMost.each, ``Sites.node,
    ``Sites.source, ``Sites.callee, ``Sites.separate, ``Sites.excludes, ``StmtReached.callSites,
    ``StmtReached.valueDispatch, ``Log.Retained.resolve, ``stepStmtOwner, ``StmtReached.positive, ``dispatchSites, ``dispatchConflict,
    ``TypeWrite.compatibleSelf, ``TypeWrite.coerced, ``TypeWrite.inner, ``TypeWrite.expected,
    ``TypeWrite.agreement, ``TypeWrite.read, ``BeforeRhs.effect, ``StmtReached.rawCompatible,
    ``bindingEffect, ``tailRecording, ``ResultStorage.read, ``GuardStorage.read, ``clashBlocksRead,
    ``Calls.pairedSetup, ``Calls.Link.same, ``Calls.Link.trans, ``Calls.Link.ofEffect,
    ``Calls.visitLinks, ``Calls.blockLinks, ``Calls.blockSignature, ``Calls.writesLink,
    ``StmtReached.headSignature, ``StmtReached.boundSignature, ``pairSignature, ``changedResult,
    ``slotReplay, ``slotInBlock, ``StmtPath.slot, ``SlotInSuffix.returned,
    ``BodyHistory.Slots.fromSlot, ``BodyHistory.Slots.committed, ``BodyHistory.Slots.Committed.survives,
    ``BodyHistory.committedExpressionSlot, ``StmtReached.survives, ``StmtReached.rhsSlot,
    ``guardStorage, ``resultStorage, ``BodySound.requestedContext,
    ``TypeWrite.Survives.ofCaller, ``StmtReached.valueWrites, ``StmtReached.valueSignature,
    ``slotAfterBinding,
    ``replayInput, ``selectedEntries, ``repeatedEntry]
  for thm in proofs do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on {ax}"
  IO.println s!"Verified {proofs.length} statement axiom reports"
