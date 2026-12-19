import Lean.CoreM
import Lean.Util.CollectAxioms
import Pipeline.Surface.Tr.Whole.Records.BodyConstantRows
import Pipeline.Surface.Tr.Whole.Records.BodyRecursiveSite

/-! F0019, #440. Check the first failure in a selected root before
assuming that the remaining body translates. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout

section Bindings
open _root_.Surface
open BodyLimits.Failure

private def drawLet (dom : Expr) : Expr :=
  .mk (.call (.mk (.path ⟨[⟨"one_of",12,18⟩],⟨12,18⟩⟩) ⟨12,18⟩) [.mk none dom]) ⟨12,25⟩

private def drawName : Pattern := .mk (.path ⟨[⟨"x",5,6⟩],⟨5,6⟩⟩) ⟨5,6⟩

theorem drawBinder {c : BodyLimits.ScanCx} {ann : Option TypeExpr} {dom : Expr} :
    BindingIssue c true (.mk .wild ⟨5,6⟩) ann (drawLet dom) ⟨5,6⟩ .choiceName ∧
    BindingReady c true drawName none (drawLet dom) :=
  ⟨.name rfl rfl rfl,⟨fun _ _ => rfl,fun _ h => by contradiction⟩,none,.none⟩

theorem drawScope {c : BodyLimits.ScanCx} {te : TypeExpr} {dom : Expr}
    (missing : c.source.get = none) :
    BindingIssue c true drawName (some te) (drawLet dom) te.sp .annotationScope := by
  refine .annotation ⟨fun _ _ => rfl,fun _ h => by contradiction⟩ rfl (.scope ?_)
  rintro _ ⟨_,_,eq,_⟩
  rw [missing] at eq
  contradiction

theorem drawNat {c : BodyLimits.ScanCx} {te : TypeExpr} {dom : Expr}
    (fit : Fits c true te (drawLet dom) .nat) :
    BindingIssue c true drawName (some te) (drawLet dom) te.sp .natChoice :=
  .annotation ⟨fun _ _ => rfl,fun _ h => by contradiction⟩ rfl (.nat fit rfl)

theorem inheritedMethod {c : BodyLimits.ScanCx} {x : Expr} {q ann}
    (ty : BodyLimits.typed c x.sp = some (.set .bool))
    (recorded : BodyLimits.resolved c ⟨15,18⟩ = some (.fn "other")) :
    BindingIssue c true q ann (.mk (.method x ⟨"len",15,18⟩ []) ⟨10,20⟩) ⟨15,18⟩ .siteConflict := by
  refine .key rfl rfl ⟨rfl,.inr ⟨by rw [recorded]; rfl,?_⟩⟩
  simp only [inherited,Expr.k,ty]
  rfl

private def emptyContext : BodyLimits.ScanCx :=
  let st : Check.St := {units := #[default], model := default, record := true}
  { st, unit := 0, fn := "run", source := Thunk.mk fun _ => some st }

private def natName : TypeExpr := .mk (.path ⟨[⟨"Nat",7,10⟩],⟨7,10⟩⟩ []) ⟨7,10⟩

#eval show IO Unit from do
  let dom := Expr.mk (.set [.mk (.int 0) ⟨20,21⟩]) ⟨19,22⟩
  let tail := Expr.mk .selfValue ⟨27,31⟩
  let check := fun q t => suffix 1000 emptyContext 1000 true
    [.let_ q (some t) (drawLet dom) ⟨1,25⟩] tail
  let .error ⟨.limit .choiceName,0,_,⟨5,6⟩,_⟩ := check (.mk .wild ⟨5,6⟩) natName
    | throw <| IO.userError "a bad choice name should precede the Nat check"
  let .error ⟨.limit .natChoice,0,_,⟨7,10⟩,_⟩ := check drawName natName
    | throw <| IO.userError "a named draw should reach the Nat check"
  let .error ⟨.limit .annotationScope,0,_,⟨7,10⟩,_⟩ := check drawName
      (.mk (.path ⟨[⟨"Unknown",7,10⟩],⟨7,10⟩⟩ []) ⟨7,10⟩)
    | throw <| IO.userError "a missing annotation should stop at the type"
  let .ok () := check drawName (.mk (.path ⟨[⟨"Int",7,10⟩],⟨7,10⟩⟩ []) ⟨7,10⟩)
    | throw <| IO.userError "a named Int draw should reach the tail"
  IO.println "Checked choice name, scope and Nat refusal order"

/-- The draw visits its domain. An ordinary predicate visits the
entire call instead. A bound action checks its pattern even earlier. -/
theorem drawOperand {c : BodyLimits.ScanCx} {dom : Expr} (plain : ¬ ∃ k v, Maps dom k v) :
    OperandLimit c 1 true drawName none (drawLet dom) dom.sp .bodyFuel :=
  .draw rfl rfl plain (.spent (Nat.zero_le _))

theorem boundPattern {c : BodyLimits.ScanCx} {e : Expr} {key args t sp}
    (plain : draw? e = none) (hit : boundKey c e = some key)
    (sig : c.st.callables.get? key = some (.action args t)) :
    OperandLimit c 2 true (.mk .wild sp) none e sp .bodyFuel :=
  .bound rfl plain hit sig (.spent (pat := .mk .wild sp))

theorem predicateBinding {c : BodyLimits.ScanCx} {q : Pattern} {e : Expr} :
    OperandLimit c 2 false q none e e.sp .bodyFuel :=
  .rhs (by intro bad; contradiction) (.value rfl (.spent (Nat.zero_le _)))

theorem natBinding {c : BodyLimits.ScanCx} {q : Pattern} {e : Expr} :
    OperandLimit c 3 false q (some .nat) e e.sp .bodyFuel :=
  .rhs (by intro bad; contradiction) (.expected rfl .spent)

#eval show IO Unit from do
  let x := Expr.mk (.int 1) ⟨19,20⟩
  let tail := Expr.mk (.bool true) ⟨27,31⟩
  for (step,ann,low) in [(false,none,2),(true,none,3),(false,some natName,4),(true,some natName,5)] do
    let run := fun n => suffix 1000 emptyContext n step [.let_ drawName ann x ⟨1,21⟩] tail
    let .error ⟨.limit .bodyFuel,0,_,⟨19,20⟩,_⟩ := run low
      | throw <| IO.userError s!"expected operand exhaustion at {low}, step={step}"
    if step && ann.isNone then
      -- At four the operand fits, but the action tail still needs two.
      let .error ⟨.limit .bodyFuel,0,_,⟨27,31⟩,_⟩ := run (low+1)
        | throw <| IO.userError "expected the first failure to move to the action tail"
    let enough := if step && ann.isNone then low+2 else low+1
    let .ok () := run enough
      | throw <| IO.userError s!"operand and tail should fit at {enough}, step={step}"
  IO.println "Checked value and Nat operand boundaries in predicates and actions"

theorem lastPick {c : BodyLimits.ScanCx} {keys vals : Expr}
    (closed : BodyLimits.enumeration c keys = .ok (.closed 10)) :
    PickLimit c 11 keys vals keys.sp .bodyFuel ∧
    (immediate c vals = false → PickLimit c 12 keys vals vals.sp .bodyFuel) :=
  ⟨.spent closed (by decide),fun slow =>
    .last closed (by decide) (.value slow (.spent (Nat.zero_le _)))⟩

#eval show IO Unit from do
  let range := fun (hi : Int) => Expr.mk (.range (.mk (.int 1) ⟨11,12⟩)
    (.mk (.int hi) ⟨15,17⟩) true) ⟨11,17⟩
  let vals := Expr.mk (.set [.mk (.bool true) ⟨22,26⟩]) ⟨21,27⟩
  let run := fun n keys => mapPicks 1000 emptyContext n keys vals
  let .error ⟨.limit .bodyFuel,0,_,⟨11,17⟩,_⟩ := run 11 (range 10)
    | throw <| IO.userError "ten picks exhausted before the last value set"
  let .error ⟨.limit .bodyFuel,0,_,⟨21,27⟩,_⟩ := run 12 (range 10)
    | throw <| IO.userError "the last pick should visit the value set at zero fuel"
  for (n,keys) in [(20,range 10),(11,range 0),(11,Expr.mk .selfValue ⟨11,17⟩)] do
    let .ok () := run n keys
      | throw <| IO.userError "map draw refused a covered, empty or fallback domain"
  let key := Expr.mk (.int 0) ⟨2,3⟩
  let dynamic := Expr.mk (.index (.mk (.map [(key,range 10)]) ⟨1,18⟩)
    (.mk (.int 0) ⟨19,20⟩)) ⟨1,21⟩
  let .error ⟨.limit .openEnumeration,0,_,⟨1,21⟩,_⟩ := run 100 dynamic
    | throw <| IO.userError "unknown map cardinality must stop at the domain"
  IO.println "Checked closed, empty, fallback and unknown map draws"
  let binder := fun name (off : Nat) hi =>
    let path : _root_.Surface.Path := ⟨[⟨"maps",off,off+4⟩],⟨off,off+4⟩⟩
    let pat := Pattern.mk (.path ⟨[⟨name,off-2,off-1⟩],⟨off-2,off-1⟩⟩) ⟨off-2,off-1⟩
    let keys := Expr.mk (.range (.mk (.int 1) ⟨off+6,off+7⟩)
      (.mk (.int hi) ⟨off+10,off+12⟩) true) ⟨off+6,off+12⟩
    let values := Expr.mk (.set [.mk (.bool true) ⟨off+17,off+21⟩]) ⟨off+16,off+22⟩
    let call := Expr.mk (.call (.mk (.path path) path.span)
      [.mk none keys,.mk none values]) ⟨off,off+23⟩
    Binder.mk pat (.in_ call) ⟨off-2,off+23⟩
  let choose := fun n bs => visit 1000 emptyContext n
    (.action (.mk (.any bs (.arms [])) ⟨0,61⟩))
  let second := [binder "a" 5 0,binder "b" 33 10]
  let .error ⟨.limit .bodyFuel,0,_,⟨39,45⟩,_⟩ := choose 14 second
    | throw <| IO.userError "the second binder should spend one unit before enumerating keys"
  let .error ⟨.limit .bodyFuel,0,_,⟨49,55⟩,_⟩ := choose 15 second
    | throw <| IO.userError "the last map pick should exhaust at the value set"
  let .ok () := choose 20 second
    | throw <| IO.userError "two indexed map choices should fit"
  IO.println "Checked the second map binder at the key and value boundaries"

/- A nested let checks a constructor-named local as a binding. A
positional constructor at the same child cannot pass the checker. -/
#eval show IO Unit from do
  let name : _root_.Surface.Path := ⟨[⟨"None",8,12⟩],⟨8,12⟩⟩
  let nest := fun (pat : Pattern) => Pattern.mk (.tuple [drawName,
    .mk (.tuple [pat,.mk .wild ⟨14,15⟩]) ⟨7,16⟩]) ⟨4,17⟩
  let checked := fun p => (Check.letPatternAt 3 (nest p)
    (.tuple [.bool,.tuple [.bool,.bool]]) .none).run emptyContext.st
  let .ok _ := checked (.mk (.path name) ⟨8,12⟩)
    | throw <| IO.userError "nested None must bind a local"
  let .error _ := checked (.mk (.positional name []) ⟨8,12⟩)
    | throw <| IO.userError "a positional constructor escaped let checking"
  IO.println "Checked nested name and positional constructor in let patterns"

#eval show IO Unit from do
  let p := Pattern.mk (.tuple [drawName,.mk .wild ⟨8,9⟩]) ⟨4,10⟩
  let rhs := Expr.mk (.tuple [.mk (.bool true) ⟨13,17⟩,.mk (.bool false) ⟨18,23⟩]) ⟨12,24⟩
  let stmt := Stmt.let_ p none rhs ⟨0,25⟩
  let .ok ((),st) := (Check.stepStmtAt 20 stmt).run emptyContext.st
    | throw <| IO.userError "tuple value failed the action checker"
  let some (.tuple [.bool,.bool]) := BodyLimits.typed {emptyContext.toCx with st} rhs.sp
    | throw <| IO.userError "negative action probe lost the tuple RHS type"
  IO.println "Checked tuple RHS recording after a negative action probe"

#eval show IO Unit from do
  let path := fun name i => _root_.Surface.Path.mk [⟨name,i,i+1⟩] ⟨i,i+1⟩
  let read := fun name i => Expr.mk (.path (path name i)) ⟨i,i+1⟩
  let bind := fun name i => Pattern.mk (.path (path name i)) ⟨i,i+1⟩
  let ty := TypeExpr.mk (.path ⟨[⟨"Bool",15,19⟩],⟨15,19⟩⟩ []) ⟨15,19⟩
  let rhs := Expr.mk (.binary .and (read "x" 22) (read "x" 27)) ⟨22,28⟩
  let body := Block.mk [
    .let_ drawName none (.mk (.bool true) ⟨7,11⟩) ⟨0,12⟩,
    .let_ (bind "y" 13) (some ty) rhs ⟨13,29⟩,
    .let_ (bind "x" 31) none (.mk (.int 1) ⟨35,36⟩) ⟨30,37⟩]
    (read "y" 38) ⟨0,40⟩
  for action in [false,true] do
    for (mono,synthetic) in [(false,false),(true,false),(false,true)] do
      let start := { emptyContext.st with within := some "run", inMono := mono, synthetic }
      let check := if action then Check.stepBlockAt 32 body .bool else
        (Check.blockAt 32 body (some .bool)) >>= fun _ => pure ()
      let .ok ((),st) := check.run start
        | throw <| IO.userError "annotated let between two bindings did not check"
      let run := fun st => visit 32 { emptyContext with st, key := "run" } 64 (.block action body)
      let .ok () := run st
        | throw <| IO.userError "a later shadow displaced the earlier Bool input"
      for i in [22,27] do
        let cx : BodyLimits.ScanCx := { emptyContext with st, key := "run" }
        let some .bool := BodyLimits.typed cx ⟨i,i+1⟩
          | throw <| IO.userError "wrong type under an annotated let"
        let erased := if mono || synthetic then
            {st with monoRes := st.monoRes.erase ("run",0,i,i+1)}
          else {st with resAt := st.resAt.erase (0,i,i+1)}
        let .error ⟨.missingRecord,0,"run",pos,_⟩ := run erased
          | throw <| IO.userError "erased nested let operand did not stop the scan"
        unless pos == ⟨i,i+1⟩ do throw <| IO.userError "wrong nested let operand"
  IO.println "Checked annotated let operands before a later shadow"

#eval show IO Unit from do
  let pair := Check.Ty.tuple [.bool,.bool]
  let path : _root_.Surface.Path := ⟨[⟨"pair",12,16⟩],⟨12,16⟩⟩
  let rhs := Expr.mk (.call (.mk (.path path) path.span) []) ⟨12,18⟩
  let pat := Pattern.mk (.tuple [drawName,.mk .wild ⟨8,9⟩]) ⟨4,10⟩
  let read := Expr.mk (.path ⟨[⟨"x",27,28⟩],⟨27,28⟩⟩) ⟨27,28⟩
  let body := Block.mk [.require (.mk (.bool true) ⟨0,4⟩) ⟨0,4⟩,
    .let_ pat none rhs ⟨4,19⟩, .require read ⟨20,28⟩] (.mk (.bool true) ⟨29,33⟩) ⟨0,34⟩
  let boolTy := fun i => TypeExpr.mk (.path ⟨[⟨"Bool",i,i+4⟩],⟨i,i+4⟩⟩ []) ⟨i,i+4⟩
  let ret := TypeExpr.mk (.tuple [boolTy 48,boolTy 53]) ⟨47,58⟩
  let value := Expr.mk (.tuple [.mk (.bool true) ⟨61,65⟩,.mk (.bool false) ⟨66,71⟩]) ⟨60,72⟩
  let fn : FnItem := ⟨false,.action,⟨"pair",40,44⟩,none,[],ret,.mk [] value ⟨59,73⟩,⟨35,73⟩,[]⟩
  for (mono,synthetic) in [(false,false),(true,false),(false,true)] do
    let start := { emptyContext.st with
      within := some "run", inMono := mono, synthetic
      fnDefs := emptyContext.st.fnDefs.insert "pair" (fn,0)
      callables := emptyContext.st.callables.insert "pair" (.action [] pair) }
    let .ok ((),st) := (Check.stepBlockAt 24 body .bool).run start
      | throw <| IO.userError "tuple action between guards failed the step checker"
    let cx : BodyLimits.ScanCx := { emptyContext with st, key := "run" }
    let some (.local_ "x") := BodyLimits.resolved cx ⟨27,28⟩
      | throw <| IO.userError "later guard lost the destructured action binding"
    let none := BodyLimits.typed cx rhs.sp
      | throw <| IO.userError "positive action probe unexpectedly checked a value"
    let some "pair" := boundKey cx rhs
      | throw <| IO.userError "lost action dispatch at the path span"
    let .ok () := visit 24 cx 64 (.block true body)
      | throw <| IO.userError "checked tuple action did not scan across the later guard"
    let .ok ((),clash) := (Check.noteRes path.span (.fn "other")).run st
      | throw <| IO.userError "conflicting name write failed"
    let .error ⟨.limit .siteConflict,0,"run",⟨12,16⟩,_⟩ :=
        visit 24 {cx with st := clash} 64 (.block true body)
      | throw <| IO.userError "conflicting dispatch should stop at the action name"
    let erased := if mono || synthetic then
        {st with monoRes := st.monoRes.erase ("run",0,12,16)}
      else {st with resAt := st.resAt.erase (0,12,16)}
    let none := boundKey {cx.toCx with st := erased} rhs
      | throw <| IO.userError "deleting the name kept the action dispatch"
    let .error ⟨.limit .unclassifiedIntrinsic,0,"run",⟨12,16⟩,"pair"⟩ :=
        visit 24 {cx with st := erased} 64 (.block true body)
      | throw <| IO.userError "an unresolved pair call should stop before destructuring"
    if mono || synthetic then
      let none := boundKey { cx with key := "other" } rhs
        | throw <| IO.userError "another owner inherited the specialized action"
    let pureOnly := { st with callables := st.callables.insert "pair" (.fn [] pair) }
    let none := boundKey { cx with st := pureOnly } rhs
      | throw <| IO.userError "a value signature dispatched as an action"
  IO.println "Checked ordinary and specialized tuple action dispatch"

#eval show IO Unit from do
  let path : _root_.Surface.Path := ⟨[⟨"advance",12,19⟩],⟨12,19⟩⟩
  let call := Expr.mk (.call (.mk (.path path) path.span) []) ⟨12,21⟩
  let method := Expr.mk (.method (.mk .selfValue ⟨7,11⟩) ⟨"advance",12,19⟩ []) ⟨7,21⟩
  let fn : FnItem := ⟨false,.action,⟨"advance",32,39⟩,none,[],
    .mk (.path ⟨[⟨"Bool",43,47⟩],⟨43,47⟩⟩ []) ⟨43,47⟩,
    .mk [] (.mk (.bool true) ⟨50,54⟩) ⟨49,55⟩,⟨28,55⟩,[]⟩
  let start := emptyContext.st
  let run := fun (ret : Check.Ty) (clash active : Bool) n e =>
    let st := { start with
      fnDefs := start.fnDefs.insert "advance" (fn,0)
      callables := start.callables.insert "advance" (.action [] ret)
      resAt := start.resAt.insert (0,12,19) (.fn "advance")
      resClash := if clash then start.resClash.insert (none,0,12,19) else start.resClash }
    let cx := { emptyContext with st, key := "run", stack := if active then ["run","advance"] else [] }
    visit 1000 cx n (.action e)
  let .error ⟨.limit .siteConflict,0,"run",⟨12,19⟩,_⟩ := run .bool true false 1 call
    | throw <| IO.userError "dispatch should check the path before inlining"
  let .error ⟨.limit .bodyFuel,0,"run",⟨12,21⟩,_⟩ := run .bool false false 1 call
    | throw <| IO.userError "the inline budget belongs to the whole call"
  let .error ⟨.limit .receiverForm,0,"run",⟨12,19⟩,_⟩ := run .bool false false 20 method
    | throw <| IO.userError "receiver mismatch should name the member"
  let .error ⟨.limit .natActionResult,0,"run",⟨12,21⟩,_⟩ := run .nat false false 20 call
    | throw <| IO.userError "Nat action result not reported"
  let .error ⟨.limit .staticScalar,0,"run",⟨12,21⟩,_⟩ := run .str false false 20 call
    | throw <| IO.userError "signature layout failure not reported"
  let .error ⟨.limit .actionCycle,0,"run",⟨12,21⟩,_⟩ := run .bool false true 20 call
    | throw <| IO.userError "active action not reported"
  let .ok () := run .bool false false 20 call
    | throw <| IO.userError "fresh action should visit its body"
  IO.println "Checked action lookup, inline budgets, signature limits and active calls"

#eval show IO Unit from do
  let boolTy := fun i => TypeExpr.mk (.path ⟨[⟨"Bool",i,i+4⟩],⟨i,i+4⟩⟩ []) ⟨i,i+4⟩
  let fn : FnItem := ⟨false,.action,⟨"go",32,34⟩,none,
    [.mk ⟨"x",35,36⟩ (boolTy 38) ⟨35,42⟩,.mk ⟨"y",44,45⟩ (boolTy 47) ⟨44,51⟩],
    boolTy 55,.mk [] (.mk (.bool true) ⟨62,66⟩) ⟨61,67⟩,⟨25,67⟩,[]⟩
  let path : _root_.Surface.Path := ⟨[⟨"go",1,3⟩],⟨1,3⟩⟩
  let call := Expr.mk (.call (.mk (.path path) path.span)
    [.mk none (.mk (.bool true) ⟨4,8⟩),.mk none (.mk (.bool false) ⟨10,15⟩)]) ⟨1,16⟩
  let start := emptyContext.st
  let st := { start with
    fnDefs := start.fnDefs.insert "go" (fn,0)
    callables := start.callables.insert "go" (.action [.bool,.bool] .bool)
    resAt := start.resAt.insert (0,1,3) (.fn "go") }
  let run := fun n => visit 1000 { emptyContext with st, key := "caller" } n (.action call)
  let .error ⟨.limit .bodyFuel,0,"caller",⟨4,8⟩,_⟩ := run 5
    | throw <| IO.userError "first actual did not run in caller scope"
  let .error ⟨.limit .bodyFuel,0,"caller",⟨10,15⟩,_⟩ := run 6
    | throw <| IO.userError "second actual did not spend the index offset"
  let .error ⟨.limit .bodyFuel,0,"go",⟨62,66⟩,_⟩ := run 7
    | throw <| IO.userError "action tail did not run in callee scope"
  let .ok () := run 8
    | throw <| IO.userError "action tail should fit at eight units"
  IO.println "Checked indexed actuals and the transition to callee scope"

/-- Two inlined actions spend four units apiece before the final
tail. Its lack of fuel excludes a successful scan of the outer call. -/
theorem nestedCallLimit {caller outer inner : BodyLimits.ScanCx}
    {x y z : Expr} {s t : Span} {d : Nat}
    (first : DispatchChild caller 7 x (.job outer 5 (.block true (.mk [] y s))))
    (second : DispatchChild outer 3 y (.job inner 1 (.block true (.mk [] z t)))) :
    ChildLimit (d+5) (.job caller 8 (.action x)) inner z.sp .bodyFuel ∧
    visit (d+5) caller 8 (.action x) ≠ .ok () := by
  have why : ChildLimit (d+5) (.job caller 8 (.action x)) inner z.sp .bodyFuel :=
    ⟨_,_,.down (.call first) (.down .tail (.down (.call second) (.down .tail .here))),.action⟩
  exact ⟨why,why.rejects⟩

#eval show IO Unit from do
  let call := fun name i =>
    let path : _root_.Surface.Path := ⟨[⟨name,i,i+3⟩],⟨i,i+3⟩⟩
    Expr.mk (.call (.mk (.path path) path.span) []) ⟨i,i+5⟩
  let action := fun name i tail => FnItem.mk false .action ⟨name,i,i+3⟩ none []
    (.mk (.path ⟨[⟨"Bool",i+4,i+8⟩],⟨i+4,i+8⟩⟩ []) ⟨i+4,i+8⟩)
    (.mk [] tail ⟨i+9,i+16⟩) ⟨i,i+16⟩ []
  let outer := action "mid" 20 (call "end" 30)
  let inner := action "end" 40 (.mk (.bool true) ⟨50,54⟩)
  let start := emptyContext.st
  let st := { start with
    fnDefs := (start.fnDefs.insert "mid" (outer,0)).insert "end" (inner,0)
    callables := (start.callables.insert "mid" (.action [] .bool)).insert "end" (.action [] .bool)
    resAt := (start.resAt.insert (0,1,4) (.fn "mid")).insert (0,30,33) (.fn "end") }
  let run := fun d n => visit d { emptyContext with st, key := "caller" } n (.action (call "mid" 1))
  for (depth,fuel) in [(5,10),(6,8),(6,9)] do
    let .error ⟨.limit .bodyFuel,0,"end",⟨50,54⟩,_⟩ := run depth fuel
      | throw <| IO.userError s!"nested failure lost its owner or span at depth {depth}, fuel {fuel}"
  let .ok () := run 6 10
    | throw <| IO.userError "two inlined calls should fit at depth six and fuel ten"
  IO.println "Checked nested action owners at the depth and fuel boundaries"

/-- A limit in the second arm alone rules out coverage. The proof
needs no hypothesis about the first arm or the conditional test. -/
theorem secondArmLimit {c : BodyLimits.ScanCx} {d : Nat} {test first : Expr}
    {yes : Block} {s t u : Span} :
    ChildLimit (d+3) (.job c 4 (.action (.mk (.if_ test yes
      (some (.mk (.any [] (.arms [first,.mk (.any [] (.arms [])) u])) t))) s))) c u .bodyFuel :=
  ⟨_,_,.down (.control .no) (.down (.control (.arm (.tail _ (.head _)))) .here),
    .control (.empty (.spent (Nat.le_refl 0)))⟩

#eval show IO Unit from do
  let test := Expr.mk (.bool true) ⟨4,8⟩
  let yes := Block.mk [] (.mk (.bool true) ⟨11,15⟩) ⟨10,16⟩
  let first := Expr.mk (.bool false) ⟨27,32⟩
  let no := Expr.mk (.any [] (.arms [first])) ⟨22,33⟩
  let run := fun n x => visit 10 emptyContext n (.action x)
  let branch := Expr.mk (.if_ test yes (some no)) ⟨1,33⟩
  for (n,lo) in [(2,4),(3,11),(4,27)] do
    let .error ⟨.limit .bodyFuel,_,_,s,_⟩ := run n branch
      | throw <| IO.userError s!"unexpected conditional result at fuel {n}"
    unless s.lo == lo do throw <| IO.userError s!"wrong failing branch at fuel {n}"
  let .ok () := run 5 branch
    | throw <| IO.userError "guard and both branches should fit at five"
  let draw := Expr.mk (.random ⟨"x",34,35⟩ (.mk (.set [first]) ⟨26,33⟩) yes) ⟨10,35⟩
  let .error ⟨.limit .bodyFuel,_,_,⟨27,32⟩,_⟩ := run 4 draw
    | throw <| IO.userError "random domain should fail before the outcome"
  let .ok () := run 5 draw
    | throw <| IO.userError "random outcome should fit after the domain"
  IO.println "Checked conditional tests, both branches, choice arms and random domains"

/-- The outer step spends one unit and a complex binding spends
another before reaching its pattern. -/
theorem wildcardBudget {c : BodyLimits.ScanCx} {d : Nat} {x : Expr} {s pos outer : Span}
    (read : c.patTyRec c.unit s = some .bool) :
    ChildLimit (d+1) (.job c 2 (.action (.mk (.any
      [.mk (.mk .wild s) (.in_ x) pos] (.arms [])) outer))) c s .bodyFuel := by
  refine ⟨_,_,.here,.control (.binder (i := 0) (.head _) ?_ (.pattern read rfl .spent))⟩
  rintro ⟨_,_,shape⟩
  cases shape with
  | draw name _ => contradiction

#eval show IO Unit from do
  let start := emptyContext.st
  let present := { start with patTy := start.patTy.insert (0,5,6) .bool }
  let clash := { present with typeClash := present.typeClash.insert (.pattern,none,0,5,6) }
  let specific := { clash with monoPat := clash.monoPat.insert ("choose",0,5,6) .bool }
  let badLayout := { present with patTy := present.patTy.insert (0,5,6) .str }
  let dom := Expr.mk (.set [.mk (.bool true) ⟨12,16⟩]) ⟨11,17⟩
  let run := fun st n => visit 10 { emptyContext with st, key := "choose" } n (.action
    (.mk (.any [.mk (.mk .wild ⟨5,6⟩) (.in_ dom) ⟨5,17⟩] (.arms [])) ⟨1,22⟩))
  let .error ⟨.limit .bodyFuel,_,_,⟨5,17⟩,_⟩ := run start 1
    | throw <| IO.userError "the binder budget should precede the pattern lookup"
  let .error ⟨.missingRecord,_,_,⟨5,6⟩,_⟩ := run start 2
    | throw <| IO.userError "an absent pattern type is not a named limit"
  let .error ⟨.limit .siteConflict,_,_,⟨5,6⟩,_⟩ := run clash 2
    | throw <| IO.userError "the effective pattern slot should be checked for conflicts"
  let .error ⟨.limit .staticScalar,_,_,⟨5,6⟩,_⟩ := run badLayout 2
    | throw <| IO.userError "layout should precede the pattern budget"
  let .error ⟨.limit .bodyFuel,_,_,⟨5,6⟩,_⟩ := run present 2
    | throw <| IO.userError "a wildcard still visits the binding pattern"
  let .error ⟨.limit .bodyFuel,_,_,⟨11,17⟩,_⟩ := run present 3
    | throw <| IO.userError "domain value should inherit the remaining budget"
  for st in [present,specific] do
    let .ok () := run st 7
      | throw <| IO.userError "an ordinary or specialized clean slot should cover the choice"
  IO.println "Checked choice binder budgets, layout, recording owner and domain visit"

/-- The type dispatch and the domain step each consume one unit per set
layer, including the final Bool. The failure belongs to the binder. -/
theorem typedBudget {c : BodyLimits.ScanCx} {d : Nat} {te : TypeExpr} {pos outer : Span}
    (read : c.patTyRec c.unit drawName.sp = some (.set (.set .bool))) :
    ChildLimit (d+1) (.job c 8 (.action (.mk (.any
      [.mk drawName (.type te) pos] (.arms [])) outer))) c pos .bodyFuel :=
  ⟨_,_,.here,.control (.size (i := 0) (.head _) read rfl)⟩

/-- At seven units the range dispatch succeeds but the lower endpoint
has no remaining fuel. Its recording owner need not be the caller. -/
theorem typedEndpoint {c : BodyLimits.ScanCx} {d u : Nat} {te : TypeExpr} {pos outer : Span}
    {lo hi : String} {e : Expr} {adj : Bool}
    (read : c.patTyRec c.unit drawName.sp = some (.range lo hi))
    (hit : c.st.boundExprs.get? lo = some (e,u,adj)) :
    ChildLimit (d+2) (.job c 7 (.action (.mk (.any
      [.mk drawName (.type te) pos] (.arms [])) outer))) (endpoint c lo u) e.sp .bodyFuel := by
  refine ⟨_,_,.down (.control (.rangeValue (i := 0) (fuel := 0) (.head _) read ?_ hit))
    .here,.value (.spent (Nat.zero_le _))⟩
  change (lo,0) ∈ (Sizing.interval c 2 lo hi).targets
  simp only [Sizing.interval,Sizing.next,Sizing.bound,hit,Option.isSome_some,↓reduceIte]
  exact List.mem_append_left _ (.head _)

#eval show IO Unit from do
  let start := emptyContext.st
  let run := fun (st : Check.St) t te n =>
    let st := { st with patTy := st.patTy.insert (0,5,6) t }
    visit 10 { emptyContext with st, key := "choose" } n (.action
      (.mk (.any [.mk drawName (.type te) ⟨5,102⟩] (.arms [])) ⟨1,110⟩))
  let bool := TypeExpr.mk (.path ⟨[⟨"Bool",16,20⟩],⟨16,20⟩⟩ []) ⟨16,20⟩
  let set := fun i (a : TypeExpr) => TypeExpr.mk
    (.path ⟨[⟨"Set",i,i+3⟩],⟨i,i+3⟩⟩ [a]) ⟨i,a.sp.hi+1⟩
  let sets := run start (.set (.set .bool)) (set 8 (set 12 bool))
  let .error ⟨.limit .bodyFuel,0,"choose",⟨5,102⟩,_⟩ := sets 8
    | throw <| IO.userError "a nested set should need six units after binder dispatch"
  let .ok () := sets 9 | throw <| IO.userError "a nested set should fit at nine units"
  let tuple := fun count => run start (.tuple (List.replicate count .bool))
    (.mk (.tuple (List.replicate count bool)) ⟨8,100⟩) 10
  let .ok () := tuple 12 | throw <| IO.userError "a product of exactly 4096 should fit"
  let .error ⟨.limit .productSize,0,"choose",⟨5,102⟩,_⟩ := tuple 13
    | throw <| IO.userError "a product of 8192 should exceed the cutoff"
  let int := TypeExpr.mk (.path ⟨[⟨"Int",8,11⟩],⟨8,11⟩⟩ []) ⟨8,11⟩
  let .error ⟨.limit .unenumerableType,0,"choose",⟨5,102⟩,_⟩ := run start .int int 10
    | throw <| IO.userError "Int has a layout but no finite domain"
  let lo := Expr.mk (.int 0) ⟨8,9⟩
  let hi := Expr.mk (.int 1) ⟨12,13⟩
  let range := fun st top => run st (.range "lo" "hi") (.mk (.range lo top true) ⟨8,top.sp.hi⟩)
  let bounds := fun st => range st hi
  let lt := { start with boundExprs := start.boundExprs.insert "lo" (lo,1,false)
                         boundNames := start.boundNames.insert "lo" { start.boundInfo "lo" with owner := "G" } }
  let both := { lt with boundExprs := lt.boundExprs.insert "hi" (hi,0,false) }
  let .error ⟨.limit .bodyFuel,1,"G",⟨8,9⟩,_⟩ := bounds both 7
    | throw <| IO.userError "a failing endpoint should retain its own unit, owner and span"
  let .ok () := bounds both 8 | throw <| IO.userError "the two bounds should share fuel"
  let .error ⟨.missingRecord,0,"choose",⟨5,102⟩,_⟩ := bounds lt 8
    | throw <| IO.userError "an absent upper bound is not a limit"
  let symbolic := Expr.mk .selfValue ⟨12,16⟩
  let unknown := { lt with boundExprs := lt.boundExprs.insert "hi" (symbolic,0,false) }
  let .error ⟨.limit .openEnumeration,0,"choose",⟨5,102⟩,_⟩ := range unknown symbolic 8
    | throw <| IO.userError "a recorded but unknown upper bound should stop enumeration"
  IO.println "Checked typed choice fuel, product cutoff and endpoint ownership"

/-- The second ordered arm inherits the cost of expanding the first
alternative. No hypothesis about the first arm's result is needed. -/
theorem orderedLimit {c : BodyLimits.ScanCx} {d : Nat} {x : Expr}
    {s a b z w : Span} (read : BodyLimits.typed c x.sp = some .bool) :
    ChildLimit (d+2) (.job c 6 (.action (.mk (.match_ x
      [.mk (.mk (.or [.mk (.bool false) a,.mk .wild b]) z)
        (.mk (.any [] (.arms [])) w) z]) s))) c w .bodyFuel := by
  refine ⟨_,_,.down (.control (.selected (m := 1)
    (e := .mk (.any [] (.arms [])) w) read ?_)) .here,
    .control (.empty (.spent (Nat.le_refl 0)))⟩
  exact .test (.arm (.test .here))

#eval show IO Unit from do
  let inner := Check.Ty.option .bool
  let outer := Check.Ty.option inner
  let roles := emptyContext.st.patternRoles
    |>.insert (none,0,13,17) (outer,.ctor outer 0)
    |>.insert (none,0,24,34) (outer,.ctor outer 1)
    |>.insert (none,0,29,33) (inner,.ctor inner 0)
  let start := { emptyContext.st with patternRoles := roles }
  let src := Expr.mk .selfValue ⟨6,10⟩
  let path := fun name i => _root_.Surface.Path.mk [⟨name,i,i+4⟩] ⟨i,i+4⟩
  let absent := Pattern.mk (.path (path "None" 13)) ⟨13,17⟩
  let somePat := fun q => Pattern.mk (.positional (path "Some" 24) [q]) ⟨24,34⟩
  let nested := Pattern.mk (.path (path "None" 29)) ⟨29,33⟩
  let wild := Pattern.mk .wild ⟨29,30⟩
  let last := Pattern.mk .wild ⟨42,43⟩
  let first := Expr.mk (.bool true) ⟨19,23⟩
  let good := Expr.mk (.bool true) ⟨37,41⟩
  let refused := Expr.mk (.guardedMatch good []) ⟨48,68⟩
  let run := fun (ty : Option Check.Ty) n arms =>
    let st := { start with tyAt := ty.elim start.tyAt (start.tyAt.insert (0,6,10)) }
    visit 12 { emptyContext with st } n (.action (.mk (.match_ src arms) ⟨0,70⟩))
  let opt := run (some (.option (.option .bool)))
  let arms := fun first q => [Arm.mk absent first ⟨13,22⟩,
    .mk (somePat q) good ⟨24,41⟩, .mk last refused ⟨42,68⟩]
  let .error ⟨.limit .bodyFuel,_,_,⟨6,10⟩,_⟩ := run none 2 []
    | throw <| IO.userError "the scrutinee runs before the type lookup"
  let .error ⟨.missingRecord,_,_,⟨6,10⟩,_⟩ := run none 3 []
    | throw <| IO.userError "an unrecorded scrutinee is not a named limit"
  let .error ⟨.limit .guardedMatch,_,_,⟨48,68⟩,_⟩ := opt 4 (arms refused nested)
    | throw <| IO.userError "the first flat action precedes a retry on Some(None)"
  let .error ⟨.limit .bodyFuel,_,_,⟨13,17⟩,_⟩ := opt 4 (arms first nested)
    | throw <| IO.userError "ordered matching restarts at the first pattern"
  let .error ⟨.limit .guardedMatch,_,_,⟨48,68⟩,_⟩ := opt 20 (arms first nested)
    | throw <| IO.userError "Some(None) must leave the wildcard reachable"
  let .ok () := opt 20 (arms first wild)
    | throw <| IO.userError "Some(_) covers the remaining constructor"
  let alt := Arm.mk (.mk (.or [absent,wild]) ⟨13,30⟩) good ⟨13,41⟩
  let .error ⟨.limit .bodyFuel,_,_,⟨13,17⟩,_⟩ := opt 3 [alt]
    | throw <| IO.userError "a flat probe should exhaust at the first alternative"
  let .ok () := opt 4 [alt]
    | throw <| IO.userError "a flat probe should fit with one more unit"
  let changed := { start with tyAt := start.tyAt.insert (0,6,10) outer
                              patternRoles := roles.insert (none,0,29,33) (inner,.binding) }
  let alternatives := [Arm.mk (.mk (.or [last,somePat nested]) ⟨24,43⟩) good ⟨24,68⟩]
  let .error ⟨.limit .patternReplay,0,_,⟨29,33⟩,_⟩ := visit 12 { emptyContext with st := changed }
      20 (.action (.mk (.match_ src alternatives) ⟨0,70⟩))
    | throw <| IO.userError "a wildcard hid a changed nested alternative"
  IO.println "Checked action match scrutinee, flat prefix and ordered retry"

/-- A recorded conversion consumes one unit before a value match.
The final check of the arm at its expected type consumes another. -/
theorem valueMatchLimit {c : BodyLimits.ScanCx} {d : Nat} {x y : Expr}
    {s pos z : Span} (slot : BodyLimits.typed c x.sp = some .bool)
    (converted : charge c s = 1) (slow : immediate c y = false) :
    ChildLimit (d+3) (.job c 4 (.value (.mk (.match_ x
      [.mk (.mk .wild pos) y z]) s))) c y.sp .bodyFuel := by
  refine ⟨_,_,.down (.branch (.selected (m := 1) slot ?_))
    (.down (.expected slow) .here),.value (.spent (Nat.zero_le _))⟩
  rw [valueBudget,converted]
  exact .test .here

#eval show IO Unit from do
  let start := emptyContext.st
  let src := Expr.mk (.bool true) ⟨6,10⟩
  let out := Expr.mk (.int 7) ⟨18,19⟩
  let st := { start with tyAt := (start.tyAt.insert (0,6,10) .bool).insert (0,0,21) .int }
  let converted := { st with wantAt := st.wantAt.insert (0,0,21) .nat }
  let run := fun st n k => visit 10 { emptyContext with st } n (.value (.mk k ⟨0,21⟩))
  let matchVal := ExprKind.match_ src [.mk (.mk .wild ⟨13,14⟩) out ⟨13,19⟩]
  for (ctx,n) in [(st,3),(converted,4)] do
    let .error ⟨.limit .bodyFuel,_,_,⟨18,19⟩,_⟩ := run ctx n matchVal
      | throw <| IO.userError "expected type should leave no fuel for the arm"
    let .ok () := run ctx (n+1) matchVal
      | throw <| IO.userError "a value match should fit one unit above the arm boundary"
  let yes := Block.mk [] (.mk (.int 0) ⟨12,13⟩) ⟨11,14⟩
  let branch := ExprKind.if_ src yes (some out)
  for (n,lo) in [(2,6),(3,12)] do
    let .error ⟨.limit .bodyFuel,_,_,sp,_⟩ := run st n branch
      | throw <| IO.userError "expected conditional value to fail in its test or positive block"
    unless sp.lo == lo do throw <| IO.userError "incorrect conditional value failure site"
  let .ok () := run st 4 branch
    | throw <| IO.userError "a conditional value should fit at four units"
  let .error ⟨.limit .bodyFuel,_,_,⟨12,13⟩,_⟩ := run st 2 (.block yes)
    | throw <| IO.userError "the block expression must pay for entering the value block"
  IO.println "Checked match conversion, expected arm and conditional value budgets"

/-- With four units, the second sequence item reaches its expected
type with just one unit left. Its value then has none. -/
theorem secondLiteralEntry {c : BodyLimits.ScanCx} {d : Nat} {x y : Expr} {s : Span}
    (plain : charge c s = 0) (slow : immediate c y = false) :
    ChildLimit (d+2) (.job c 4 (.value (.mk (.seq [x,y]) s))) c y.sp .bodyFuel := by
  refine ⟨_,_,.down (.entry (a := .values .seq [x,y]) (child := .expected c 1 y) ?_)
    (.down (.expected slow) .here),.value (.spent (Nat.zero_le _))⟩
  rw [valueBudget,plain]
  exact .item (i := 1) (x := y) (.tail _ (.head _))

#eval show IO Unit from do
  let x := Expr.mk (.bool true) ⟨2,6⟩
  let y := Expr.mk (.bool false) ⟨9,14⟩
  let run := fun st n k => visit 10 { emptyContext with st } n (.value (.mk k ⟨0,16⟩))
  let start := emptyContext.st
  let typed := fun t => { start with tyAt := start.tyAt.insert (0,0,16) t }
  for (k,n,lo) in [(ExprKind.tuple [x,y],3,9),(.seq [x,y],4,9),(.set [x,y],4,9),
      (.map [(x,y)],3,2),(.tuple [],1,0),(.map [],1,0)] do
    let .error ⟨.limit .bodyFuel,_,_,sp,_⟩ := run start n k
      | throw <| IO.userError "literal should exhaust at its entry or list terminator"
    unless sp.lo == lo do throw <| IO.userError "incorrect literal fuel failure site"
    let .ok () := run start (n+1) k
      | throw <| IO.userError "literal should fit one unit above its fuel boundary"
  let wrapped := Expr.mk (.seq [x,.mk (.try_ y) ⟨8,15⟩]) ⟨7,16⟩
  let .error ⟨.limit .resultTry,_,_,⟨8,15⟩,_⟩ := run start 8 (.map [(x,wrapped)])
    | throw <| IO.userError "map value should retain the nested sequence item's refusal"
  for (k,t) in [(ExprKind.seq [],Check.Ty.seq .bool),(.set [],.set .bool),(.set [],.map .bool .bool)] do
    let .error ⟨.missingRecord,_,_,⟨0,16⟩,_⟩ := run start 2 k
      | throw <| IO.userError "empty literal needs a type record"
    let .error ⟨.limit .emptyLiteralType,_,_,⟨0,16⟩,_⟩ := run (typed .bool) 2 k
      | throw <| IO.userError "Boolean layout should refuse an empty literal"
    let .ok () := run (typed t) 2 k
      | throw <| IO.userError "empty literal should fit its recorded layout"
    let e := Expr.mk k ⟨0,16⟩
    let .ok (_,value) := (Check.exprAt 20 e (some t)).run start
      | throw <| IO.userError "empty value did not check at its destination"
    let .ok ((),action) := (Check.stepAt 21 e t).run start
      | throw <| IO.userError "empty action result did not check at its destination"
    for post in [value,action] do
      let .ok () := run post 2 k
        | throw <| IO.userError "empty literal lost its checked type before the scan"
  IO.println "Checked literal entry budgets, nested map values and empty layouts"

/-- At three units, equality can still visit the raw left value.
If either operand has bitvector layout the expected-type visit spends
the last unit before that value. -/
theorem bitLeftLimit {c : BodyLimits.ScanCx} {d : Nat} {x y : Expr} {s : Span}
    (plain : charge c s = 0) (bits : ValueOperands.bits c x y = true)
    (slow : immediate c x = false) :
    ChildLimit (d+2) (.job c 3 (.value (.mk (.binary .eq x y) s))) c x.sp .bodyFuel := by
  refine ⟨_,_,.down (.operand (.binary (by decide)) (child := .expected c 1 x) ?_)
    (.down (.expected slow) .here),.value (.spent (Nat.zero_le _))⟩
  rw [valueBudget,plain,ValueOperands.plan,bits]
  exact .left (atType := true)

#eval show IO Unit from do
  let x := Expr.mk (.bool true) ⟨1,5⟩
  let y := Expr.mk (.bool false) ⟨9,14⟩
  let start := emptyContext.st
  let run := fun st n k => visit 10 { emptyContext with st } n (.value (.mk k ⟨0,15⟩))
  let bits := { start with tyAt := start.tyAt.insert (0,9,14) (.bv false 8) }
  for (ctx,k,n,lo) in [(start,ExprKind.component x 0 ⟨6,7⟩,2,1),
      (start,.index x y,2,9),(start,.range x y true,2,1),(start,.unary .not x,2,1),
      (start,.binary .add x y,3,1),(start,.binary .eq x y,3,9),(bits,.binary .eq x y,3,1)] do
    let .error ⟨.limit .bodyFuel,_,_,sp,_⟩ := run ctx n k
      | throw <| IO.userError "operand should exhaust at its boundary"
    unless sp.lo == lo do throw <| IO.userError "operand visited at the wrong budget"
    let .ok () := run ctx (n+1) k
      | throw <| IO.userError "operand should fit one unit above its boundary"
  let .error ⟨.limit .bitNot,_,_,⟨0,15⟩,_⟩ := run bits 1 (.unary .not y)
    | throw <| IO.userError "bitvector not must stop before visiting the operand"
  let .ok () := run start 1 (.unary .neg (.mk (.int 3) ⟨1,2⟩))
    | throw <| IO.userError "negated integer is terminal"
  let neg := fun raw => ExprKind.unary .neg (.mk (.bitVec raw) ⟨1,5⟩)
  let byte := { start with tyAt := start.tyAt.insert (0,1,5) (.bv false 8) }
  let direct := fun i => expected 10 { emptyContext with st := byte } 1 (.mk (.int i) ⟨1,5⟩)
  let .ok () := direct 255
    | throw <| IO.userError "a direct u8 should fit at one unit"
  let .error ⟨.limit .bitDigits,_,_,⟨1,5⟩,_⟩ := direct 256
    | throw <| IO.userError "direct u8 bypassed the width check"
  for raw in ["-_u8", "-1u8", "1i8", "256u8", "1__2u8"] do
    let .error ⟨.limit .bitDigits,_,_,⟨1,5⟩,_⟩ := run byte 2 (neg raw)
      | throw <| IO.userError s!"accepted invalid u8 literal {raw}"
  let .ok () := run byte 2 (neg "1u8")
    | throw <| IO.userError "negated bitvector literal should fit in two units"
  IO.println "Checked unary and binary operands, components, indexes and range budgets"

/-- Bitvector-set membership visits the second item at one unit
when the enclosing binary expression starts with six. -/
theorem memberItemLimit {c : BodyLimits.ScanCx} {d : Nat} {x a b : Expr} {s pos : Span}
    (plain : charge c s = 0) (bits : ValueOperands.bits c x (.mk (.set [a,b]) pos) = true)
    (slow : immediate c b = false) :
    ChildLimit (d+2) (.job c 6 (.value (.mk (.binary .in_ x (.mk (.set [a,b]) pos)) s)))
      c b.sp .bodyFuel := by
  refine ⟨_,_,.down (.member (child := .expected c 1 b) ?_)
    (.down (.expected slow) .here),.value (.spent (Nat.zero_le _))⟩
  simp only [valueBudget,plain,MemberVisit.right,Expr.k,bits,↓reduceIte]
  exact .entry (.item (i := 1) (x := b) (.tail _ (.head _)))

#eval show IO Unit from do
  let x := Expr.mk (.int 1) ⟨0,1⟩
  let a := Expr.mk (.int 2) ⟨6,7⟩
  let b := Expr.mk (.int 3) ⟨9,10⟩
  let start := emptyContext.st
  let bits := { start with tyAt := start.tyAt.insert (0,0,1) (.bv false 8) }
  let run := fun st n k => visit 10 { emptyContext with st } n
    (.value (.mk (.binary .in_ x (.mk k ⟨5,11⟩)) ⟨0,11⟩))
  let .error ⟨.limit .bodyFuel,_,_,⟨9,10⟩,_⟩ := run bits 6 (.set [a,b])
    | throw <| IO.userError "bitvector membership should exhaust at the second item"
  let .ok () := run bits 7 (.set [a,b])
    | throw <| IO.userError "nonempty bitvector set should fit without a second value visit"
  let .error ⟨.missingRecord,_,_,⟨5,11⟩,_⟩ := run bits 5 (.set [])
    | throw <| IO.userError "empty bitvector set must still look up its layout"
  let known := { bits with tyAt := bits.tyAt.insert (0,5,11) (.set (.bv false 8)) }
  let .ok () := run known 5 (.set [])
    | throw <| IO.userError "empty bitvector set should fit at the recorded layout"
  let .error ⟨.limit .bodyFuel,_,_,⟨6,7⟩,_⟩ := run bits 3 (.range a b true)
    | throw <| IO.userError "membership should visit the lower endpoint directly"
  let .ok () := run bits 4 (.range a b true)
    | throw <| IO.userError "endpoints should fit without a range wrapper"
  let .error ⟨.limit .resultTry,_,_,⟨8,10⟩,_⟩ := run start 4 (.range a (.mk (.try_ b) ⟨8,10⟩) true)
    | throw <| IO.userError "membership must retain the upper endpoint refusal"
  IO.println "Checked membership endpoints, bitvector set items and empty set lookup"

private def withRead (p : BodyHistory.Pass.NameSite) : BodyLimits.ScanCx :=
  let st := { emptyContext.st with
    monoRes := (∅ : Std.HashMap _ Check.Res).insert ("G<Int>::read",p) (.const "N") }
  { emptyContext with st, key := "G<Int>::read" }

/-- The caller table can contain a read at another address. Moving
that read onto the initializer's ordinary name breaks the proof. -/
theorem constantResolutionSites :
    let u := { emptyContext.st with
      resAt := (∅ : Std.HashMap _ Check.Res).insert (0,2,3) (.const "K") }
    NoOverlap (withRead (0,72,73)) u ∧ ¬ NoOverlap (withRead (0,2,3)) u := by
  dsimp only
  constructor
  · intro p present
    by_cases eq : (0,2,3) = p
    · subst p
      simp [withRead]
    · simp [eq] at present
  · intro bad
    have miss := bad (0,2,3) (by simp)
    simp [withRead] at miss

/-- A constant consumes the path and destination wrappers before
checking its value in the unit that supplied the assignment. -/
theorem constantValueLimit {c : BodyLimits.ScanCx} {d : Nat} {key : String}
    {item : Check.ConstDef} {x : Expr} {s : Span} {path : _root_.Surface.Path} {ty : Check.Ty}
    (plain : charge c s = 0) (hit : BodyLimits.resolved c path.span = some (.const key))
    (found : c.st.consts.get? key = some item) (value : item.value = some x)
    (read : BodyLimits.typed c s = some ty) :
    ChildLimit (d+1) (.job c 3 (.value (.mk (.path path) s)))
      (PathVisit.home c key item) x.sp .bodyFuel := by
  refine ⟨_,_,.down (.path .plain
    (child := .argument (PathVisit.home c key item) 1 ty x) ?_) (.down .argument .here),.spent⟩
  rw [valueBudget,plain]
  exact .constant hit found value read

#eval show IO Unit from do
  let k : Ident := ⟨"K",2,3⟩
  let base : ModelItem := ⟨⟨"Base",18,22⟩,none,
    [.const ⟨"K",28,29⟩ (.mk (.int 1) ⟨32,33⟩) ⟨23,34⟩],⟨12,35⟩⟩
  let child : ModelItem := ⟨⟨"Child",44,49⟩,some ⟨"Base",50,54⟩,
    [.const ⟨"K",62,63⟩ (.mk (.int 2) ⟨66,67⟩) ⟨56,68⟩],⟨38,69⟩⟩
  for replaceValue in [false,true] do
    let entry : File := ⟨[.const ⟨k,natName,none,⟨0,11⟩⟩,.model base,
      .model {child with entries := if replaceValue then child.entries else []}]⟩
    let .ok model := Check.resolveModel entry "Child"
      | throw <| IO.userError "failed to resolve inherited assignments"
    let unit := { (default : Check.SrcUnit) with file := entry }
    let .ok (_,ready) := ConstantRows.headers.run
        (BodyEntry.recordingStart {emptyContext.st with units := #[unit], model})
      | throw <| IO.userError "failed to install inherited K"
    let .ok ([],done) := Check.defineConsts.run ready
      | throw <| IO.userError "failed to check inherited K"
    let (selected,unused) := if replaceValue then (66,32) else (32,66)
    unless done.tyAt.get? (0,selected,selected+1) == some .nat &&
        (done.tyAt.get? (0,unused,unused+1)).isNone do
      throw <| IO.userError "model resolution selected the wrong assignment occurrence"
    -- The occurrence check sees every method body, even one with a formula header.
    let withMethod := fun off =>
      let ret := TypeExpr.mk (.path ⟨[⟨"Temporal",84,92⟩],⟨84,92⟩⟩ []) ⟨84,92⟩
      let fn : FnItem := ⟨false,.fn,⟨"test",78,82⟩,none,[],ret,
        .mk [] (.mk (.bool true) ⟨off,off+1⟩) ⟨94,101⟩,⟨75,101⟩,[]⟩
      let impl : ImplItem := ⟨[⟨"T",70,71⟩],[],none,[],⟨"G",72,73⟩,[],[fn],⟨69,102⟩⟩
      BodyLimits.Occurrence.check [⟨entry.items ++ [.impl impl]⟩] 0
    let .ok () := withMethod 96 | throw <| IO.userError "distinct method and assignment refused"
    let .error (.alias 0 (.expression,lo,hi)) := withMethod selected
      | throw <| IO.userError "method reused a model assignment site"
    unless lo == selected && hi == selected+1 do throw <| IO.userError "wrong assignment collision"
  IO.println "Checked inherited and overridden assignments against method body slots"

#eval show IO Unit from do
  -- The entry, importer and declaring file must all be different.
  let entry : File := ⟨[.use ⟨⟨[],⟨"middle",4,10⟩,⟨4,10⟩⟩,none,.path,[],⟨0,11⟩⟩]⟩
  let ref : Expr := .mk (.path ⟨[⟨"P",42,43⟩],⟨42,43⟩⟩) ⟨41,44⟩
  let setupWith := fun (ty : TypeExpr) (name : String) => do
    let leaf : File := ⟨[.const ⟨⟨"K",2,3⟩,ty,none,⟨0,11⟩⟩]⟩
    let binding := Given.const ⟨name,36,37⟩ ref ⟨30,45⟩
    let middle : File := ⟨[
      .const ⟨⟨"P",2,3⟩,natName,some (.mk (.int 7) ⟨14,15⟩),⟨0,16⟩⟩,
      .use ⟨⟨[],⟨"leaf",21,25⟩,⟨21,25⟩⟩,none,.path,[binding],⟨17,46⟩⟩]⟩
    let g : Graph := ⟨"root.spock","",[],[],[⟨"root.spock",none,entry⟩,
      ⟨"middle.spock",some "middle",middle⟩,⟨"leaf.spock",some "leaf",leaf⟩]⟩
    let units ← Check.mkUnits entry g
    ConstantRows.headers.run (BodyEntry.recordingStart {emptyContext.st with units})
  let interval := TypeExpr.mk (.range (.mk (.int 0) ⟨5,6⟩) (.mk (.int 9) ⟨9,10⟩) true) ⟨5,10⟩
  let .ok (_,initial) := setupWith interval "K"
    | throw <| IO.userError "missing imported constant with range type"
  let caller := {initial with
    within := some "G<Bool>::f", inMono := true, tySubst := [("T",.bool)], selfTy? := some .bool}
  let .ok (.range lo hi,typed) :=
      (Check.constTy "middle::leaf::K" ⟨60,75⟩).run caller
    | throw <| IO.userError "lazy imported constant type did not resolve"
  for (key,site) in [(lo,5),(hi,9)] do
    let some (e,2,false) := typed.boundExprs.get? key
      | throw <| IO.userError "endpoint not recorded in the leaf declaration unit"
    let some ⟨_,"",[],none⟩ := typed.boundNames.get? key
      | throw <| IO.userError "endpoint inherited the caller's specialization"
    unless e.sp.lo == site && e.sp.hi == site+1 &&
        (typed.tyAt.get? (2,site,site+1)).isSome &&
        [0,1].all (fun u => (typed.tyAt.get? (u,site,site+1)).isNone) do
      throw <| IO.userError "range endpoint recorded in the caller or assignment file"
  IO.println "Checked lazy constant range endpoints in the declaring unit under a specialized caller"
  let setup := setupWith natName
  let .ok (_,ready) := setup "K" | throw <| IO.userError "imported constant was not installed"
  let some row := ready.consts.get? "middle::leaf::K" | throw <| IO.userError "missing imported K"
  let .ok ([],done) := Check.defineConsts.run ready
    | throw <| IO.userError "imported value could not read the importing file's P"
  unless row.unit == 2 && row.valueUnit == 1 && !row.fromModel &&
      done.resAt.get? (1,42,43) == some (.const "middle::P") &&
      done.tyAt.get? (1,41,44) == some .nat &&
      [0,2].all (fun u => (done.resAt.get? (u,42,43)).isNone && (done.tyAt.get? (u,41,44)).isNone) do
    throw <| IO.userError "imported constant recorded outside its assignment unit"
  -- Read middle::leaf::K from unit 0. Its value is P in unit 1,
  -- even though the declaration of K belongs to unit 2.
  let path : _root_.Surface.Path :=
    ⟨[⟨"middle",60,66⟩,⟨"leaf",68,72⟩,⟨"K",74,75⟩],⟨60,75⟩⟩
  let read := Expr.mk (.path path) ⟨59,76⟩
  let .ok (_,checked) := (Check.exprAt checkDepth read none).run done
    | throw <| IO.userError "qualified constant read did not check"
  let follow := fun st n =>
    let caller := {emptyContext with st, key := "State::test", source := Thunk.mk fun _ => some st}
    visit 10 caller n (.value read)
  let .ok () := follow checked 9
    | throw <| IO.userError "two constant reads should reach P's literal at nine fuel"
  let .error ⟨.limit .bodyFuel,1,"State::test",⟨14,15⟩,_⟩ := follow checked 8
    | throw <| IO.userError "constant descent lost P's assignment site or the original caller"
  let .error ⟨.missingRecord,1,"State::test",⟨41,44⟩,_⟩ :=
      follow {checked with tyAt := checked.tyAt.erase (1,41,44)} 9
    | throw <| IO.userError "missing intermediate type did not stop the chain before P"
  let .error _ := setup "Other" | throw <| IO.userError "unrelated given supplied the missing K"
  -- The key of m[a == middle::leaf::K] reaches K via pairRhsAt.
  -- The negative action probe and the value pass both stop at exprInnerAt.
  let localRead := fun name off =>
    let sp := Span.mk off (off+1)
    Expr.mk (.path ⟨[⟨name,off,off+1⟩],sp⟩) sp
  let eq := Expr.mk (.binary .eq (localRead "a" 54) read) ⟨54,76⟩
  let recv := Expr.mk (.index (localRead "m" 52) eq) ⟨52,77⟩
  let root := Expr.mk (.method recv ⟨"len",78,81⟩ []) ⟨52,83⟩
  let key := "State::test"
  let cx := fun st => {emptyContext with st, key, source := Thunk.mk fun _ => some st}
  let scan := fun st => visit 48 (cx st) 96 (.value root)
  let .ok (_,bound) := (do
    Check.bind "m" (.map .bool (.seq .int))
    Check.bind "a" .nat).run done
    | throw <| IO.userError "could not bind the constant comparison"
  for (inMono,synthetic) in [(false,false),(true,false),(false,true)] do
    let initial := {bound with within := some key, inMono, synthetic}
    let .ok (none,probed) := (Check.actionCallAt 46 root).run initial
      | throw <| IO.userError "expected a negative action probe through K"
    let .ok (_,again) := (Check.exprAt 46 root none).run probed
      | throw <| IO.userError "constant replay failed"
    for state in [probed,again] do
      unless BodyLimits.typed (cx state) read.sp == some .nat &&
          BodyLimits.resolved (cx state) path.span == some (.const "middle::leaf::K") do
        throw <| IO.userError "intrinsic K lost its type or name slot"
    let .ok () := scan again | throw <| IO.userError "replayed K did not reach P"
    let marked := {again with monoClash := again.monoClash.insert (key,1,14,15)}
    let .error ⟨.limit .siteConflict,1,"State::test",⟨14,15⟩,_⟩ := scan marked
      | throw <| IO.userError "replayed K lost the caller key or P's assignment unit"
    let stale := if inMono || synthetic then
        {probed with monoRes := probed.monoRes.insert (key,0,60,75) (.local_ "old")}
      else {probed with resAt := probed.resAt.insert (0,60,75) (.local_ "old")}
    let .ok (_,conflict) := (Check.exprAt 46 root none).run stale
      | throw <| IO.userError "stale K stopped the checker before its second visit"
    let .error ⟨.limit .siteConflict,0,"State::test",⟨60,75⟩,_⟩ := scan conflict
      | throw <| IO.userError "constant conflict did not stop at the qualified name"
  IO.println "Checked replayed intrinsic constant reads across caller, assignment and declaration units"
  IO.println "Checked nested imports, two constant reads and a missing intermediate type"

#eval show IO Unit from do
  -- Each use assigns the same leaf declaration in a different instance.
  -- Its interior literal must still have a unique slot in the parent.
  let leaf : File := ⟨[.const ⟨⟨"K",2,3⟩,natName,none,⟨0,11⟩⟩]⟩
  let useK := fun (aliasName : String) (n site : Nat) =>
    let inner := Expr.mk (.int 7) ⟨site,site+1⟩
    let value := Expr.mk (.block (.mk [] inner ⟨n+18,n+24⟩)) ⟨n+17,n+25⟩
    let arg := Given.const ⟨"K",n+15,n+16⟩ value ⟨n+12,n+26⟩
    Item.use ⟨⟨[],⟨"leaf",n+1,n+5⟩,⟨n+1,n+5⟩⟩,some ⟨aliasName,n+6,n+11⟩,.path,
      [arg],⟨n,n+27⟩⟩
  for clash in [false,true] do
    let file : File := ⟨[useK "left" 0 20,useK "right" 30 (if clash then 20 else 50)]⟩
    let g : Graph := ⟨"root.spock","",[],[],[⟨"root.spock",none,file⟩,
      ⟨"leaf.spock",some "leaf",leaf⟩]⟩
    let .ok units := Check.mkUnits file g | throw <| IO.userError "failed to link use aliases"
    let .ok (_,ready) := ConstantRows.headers.run (BodyEntry.recordingStart {emptyContext.st with units})
      | throw <| IO.userError "failed to install aliased assignments"
    let some l := ready.consts.get? "left::K" | throw <| IO.userError "lost left::K"
    let some r := ready.consts.get? "right::K" | throw <| IO.userError "lost right::K"
    unless l.unit == 1 && r.unit == 2 && l.valueUnit == 0 && r.valueUnit == 0 &&
        (ready.consts.get? "leaf::K").isNone && BodyLimits.Declaration.check ready do
      throw <| IO.userError "wrong declaration or assignment key for aliased imports"
    let sites := BodyLimits.Occurrence.check (units.toList.map (·.file)) 0
    if clash then
      let .error (.alias 0 (.expression,20,21)) := sites
        | throw <| IO.userError "distinct keys hid an interior assignment collision"
    else
      let .ok () := sites | throw <| IO.userError "separate assignment spans rejected"
      let .ok ([],done) := Check.defineConsts.run ready
        | throw <| IO.userError "aliased assignments did not check"
      let .ok ([],first) := Check.defineConsts.run {ready with constOrder := ["left::K"]}
        | throw <| IO.userError "single imported assignment did not check"
      let saved := fun st off => BodyHistory.RecordingFrame.ordinarySlot 0 ⟨off,off+1⟩ st
      let reader := {emptyContext with st := done, key := "State::test"}
      unless saved first 20 == some .nat && (saved first 50).isNone &&
          BodyLimits.typed reader ⟨20,21⟩ == saved first 20 &&
          BodyLimits.typed reader ⟨50,51⟩ == some .nat &&
          (done.tyAt.get? (1,20,21)).isNone && (done.tyAt.get? (2,50,51)).isNone do
        throw <| IO.userError "later assignments lost or misplaced a nested post-coercion slot"
  IO.println "Checked two import aliases and a shared interior assignment span"

#eval show IO Unit from do
  -- Keep the resolution key distinct from the enclosing type slot.
  let path : _root_.Surface.Path := ⟨[⟨"K",2,3⟩],⟨2,3⟩⟩
  let start := emptyContext.st
  let x := Expr.mk (.int 7) ⟨40,41⟩
  -- The ordinary checker preserves declaration order even for a forward read.
  let dep := Item.const ⟨⟨"N",0,1⟩,natName,some (.mk (.path path) ⟨1,5⟩),⟨0,6⟩⟩
  let k : Ident := ⟨"K",10,11⟩
  let source := fun value => Item.const ⟨k,natName,value,⟨9,43⟩⟩
  let declared := fun (forward : Bool) value entries =>
    let items := if forward then [dep,source value] else [source value,dep]
    let unit : Check.SrcUnit := { (default : Check.SrcUnit) with file := ⟨items⟩ }
    (Check.declareConsts false).run {start with units := #[unit], model := { start.model with entries }}
  for (fromModel,forward) in [(false,false),(false,true),(true,false),(true,true)] do
    let order := if forward then ["N","K"] else ["K","N"]
    let .ok (_,checked) := declared forward (if fromModel then none else some x)
        (if fromModel then [.const k x ⟨50,60⟩] else [])
      | throw <| IO.userError "constant reference did not check in declaration order"
    let .ok (_,ready) := ConstantRows.headers.run (BodyEntry.recordingStart checked)
      | throw <| IO.userError "constant headers failed"
    unless checked.constOrder == order && ready.constOrder == order do
      throw <| IO.userError "header resolution reordered the constant checks"
    unless BodyLimits.Declaration.check ready &&
        !(BodyLimits.Declaration.check {ready with constOrder := ready.constOrder ++ ["K"]}) do
      throw <| IO.userError "declaration selection failed to distinguish a repeated K visit"
    let .ok ([],done) := Check.defineConsts.run ready
      | throw <| IO.userError "constant definitions failed"
    unless done.tyAt.get? (0,40,41) == some .nat && done.tyAt.get? (0,1,5) == some .nat &&
        done.record && !done.inMono && !done.synthetic && done.within.isNone &&
        done.monoTy.isEmpty && done.monoRes.isEmpty do
      throw <| IO.userError "constant assignment lost its ordinary Nat recording"
    let ordinary := {emptyContext with st := done, key := "State::test"}
    unless BodyLimits.typed ordinary ⟨1,5⟩ == some .nat &&
        BodyLimits.resolved ordinary path.span == some (.const "K") &&
        (BodyLimits.typed ordinary path.span).isNone &&
        (BodyLimits.resolved ordinary ⟨1,5⟩).isNone do
      throw <| IO.userError "ordinary caller confused the constant name and expression slots"
    -- A read of N in a specialization retains its caller key inside N's initializer.
    -- The recorded path to K is ordinary even though that caller table is populated.
    let owner := "G<Int>::read"
    let useN : _root_.Surface.Path := ⟨[⟨"N",72,73⟩],⟨72,73⟩⟩
    let reader : FnItem := ⟨false,.fn,⟨"read",62,66⟩,none,[],natName,
      .mk [] (.mk (.path useN) ⟨71,74⟩) ⟨70,75⟩,⟨61,75⟩,[]⟩
    let queued := {done with
      types := #[⟨"G<Int>",.struct []⟩], typeUnits := #[0]
      callables := done.callables.insert owner (.fn [] .nat)
      callableOrder := [owner], pending := [⟨0,.def_ 0,owner,reader,[("T",.int)]⟩]}
    let .ok ([],both) := Check.drainPending.run queued
      | throw <| IO.userError "specialized read of N did not check"
    let some rowN := both.consts.get? "N" | throw <| IO.userError "lost N"
    let home := PathVisit.home {emptyContext with st := both, key := owner} "N" rowN
    unless both.pending.isEmpty && !both.inMono && both.within.isNone &&
        both.monoTy.get? (owner,0,71,74) == some .nat && (both.monoTy.get? (owner,0,1,5)).isNone &&
        both.monoRes.get? (owner,0,72,73) == some (.const "N") &&
        both.monoRes.get? (owner,0,2,3) == none && home.key == owner &&
        BodyLimits.typed home ⟨1,5⟩ == some .nat &&
        BodyLimits.resolved home path.span == some (.const "K") do
      throw <| IO.userError "specialized caller shadowed the ordinary constant assignment"
    -- Two pure returns followed by N and K must retain the innermost
    -- recording owner, even when the missing slot belongs to an ordinary RHS.
    let callSite : _root_.Surface.Path := ⟨[⟨"read",81,85⟩],⟨81,85⟩⟩
    let call := Expr.mk (.call (.mk (.path callSite) callSite.span) []) ⟨81,87⟩
    let outer := {reader with name := ⟨"outer",90,95⟩, body := .mk [] call ⟨80,88⟩}
    let chain := {both with
      fnDefs := (both.fnDefs.insert owner (reader,0)).insert "outer" (outer,0)
      callables := both.callables.insert "outer" (.fn [] .nat)
      resAt := both.resAt.insert (0,81,85) (.fn owner)}
    let run := fun st => inlineCall 20 {emptyContext with st, key := "State::test"}
      30 ⟨96,101⟩ "outer" none []
    let .ok () := run chain
      | throw <| IO.userError "pure return chain did not reach both constants"
    let .error ⟨.missingRecord,0,who,⟨1,5⟩,_⟩ :=
        run {chain with tyAt := chain.tyAt.erase (0,1,5)}
      | throw <| IO.userError "return chain lost the missing type of N"
    unless who == owner do
      throw <| IO.userError "return chain retained the outer owner at the failed assignment"
    -- Keep the two expression spans distinct. Only the method's name
    -- span moves, first onto the type slot and then onto the name slot.
    for (nested,clash) in [(false,false),(false,true),(true,false),(true,true)] do
      let pos : Span := if clash then path.span else ⟨1,5⟩
      let rhs := Expr.mk (.path {useN with span := pos}) ⟨71,74⟩
      let tail := if nested then Expr.mk (.block (.mk [] rhs ⟨70,75⟩)) ⟨69,76⟩ else rhs
      let method := {reader with body := .mk [] tail ⟨68,77⟩}
      let impl : ImplItem := ⟨[⟨"T",56,57⟩],[],none,[],⟨"G",58,59⟩,[],[method],⟨55,76⟩⟩
      let unit := done.units[0]!
      let file : File := ⟨unit.file.items ++ [.impl impl]⟩
      let start := {queued with
        units := #[{unit with file}], pending := [⟨0,.def_ 0,owner,method,[("T",.int)]⟩]}
      let .ok ([],visited) := Check.drainPending.run start
        | throw <| IO.userError "specialized name-span control did not check"
      let .ok ([job],_) := (BodyHistory.queue checkDepth).run start
        | throw <| IO.userError "expected one committed specialized visit"
      let some block := BodyHistory.blockAt job
        | throw <| IO.userError "the specialized visit lost its block"
      let .ok ((),post) := (BodyHistory.checkBlock block.sig block.item).run block.start
        | throw <| IO.userError "the committed specialized body did not replay"
      let .some ((),sites) := (BodyHistory.Slots.bodySites block.item).run []
        | throw <| IO.userError "the committed source walk was truncated"
      let addr := (owner,0,pos.lo,pos.hi)
      unless block.key == owner && block.start.cur == 0 && block.start.inMono &&
          block.start.monoRes.get? addr == none && post.monoRes.get? addr == some (.const "N") &&
          job.after.monoRes.get? addr == visited.monoRes.get? addr &&
          sites.count (.resolution,pos.lo,pos.hi) == 1 && sites.count (.resolution,71,74) == 0 &&
          sites.count (.expression,69,76) == (if nested then 1 else 0) do
        throw <| IO.userError "resolution did not originate at the committed method name"
      let inside := {home with st := visited}
      unless visited.monoRes.get? (owner,0,pos.lo,pos.hi) == some (.const "N") &&
          visited.resAt.get? (0,2,3) == some (.const "K") &&
          BodyLimits.typed inside ⟨1,5⟩ == some .nat do
        throw <| IO.userError "control lost the two resolutions or the ordinary type"
      if clash then
        unless BodyLimits.resolved inside path.span == some (.const "N") do
          throw <| IO.userError "aliased specialization did not shadow the assignment name"
        let .error (.alias 0 (.resolution,2,3)) := BodyLimits.checkSpans visited
          | throw <| IO.userError "shared name span passed occurrence selection"
      else
        let .ok () := BodyLimits.checkSpans visited
          | throw <| IO.userError "distinct resolution and expression keys were rejected"
        unless BodyLimits.resolved inside path.span == some (.const "K") do
          throw <| IO.userError "a same-range type slot changed name resolution"
    let .ok ([],partialRun) := Check.defineConsts.run {ready with constOrder := ready.constOrder.take 1}
      | throw <| IO.userError "single constant control failed"
    let .ok (_,intrinsic) := (Check.exprInnerAt checkDepth x (some .nat)).run ready
      | throw <| IO.userError "failed to observe the intrinsic constant type"
    let saved := fun st => BodyHistory.RecordingFrame.ordinarySlot 0 x.sp st
    let first := if forward then (0,1,5) else (0,40,41)
    let second := if forward then (0,40,41) else (0,1,5)
    let initial := partialRun.tyAt.get? first
    unless initial == some .nat && (partialRun.tyAt.get? second).isNone &&
        done.tyAt.get? first == initial && both.tyAt.get? first == initial &&
        saved intrinsic == some .int && saved done == some .nat && saved both == some .nat do
      throw <| IO.userError "later checks lost the first assignment's post-expectedV slot"
    let overlap := { reader with body := .mk [] (.mk (.bool true) x.sp) ⟨70,75⟩ }
    let .ok ([],generated) := Check.drainPending.run {queued with
        callables := done.callables.insert owner (.fn [] .bool)
        pending := [⟨0,.def_ 0,owner,overlap,[("T",.int)]⟩]}
      | throw <| IO.userError "generated same-span write did not check"
    unless generated.monoTy.get? (owner,0,40,41) == some .bool &&
        saved generated == some .nat do
      throw <| IO.userError "generated Bool overwrote the ordinary Nat slot"
    let some row := checked.consts.get? "K"
      | throw <| IO.userError "referenced constant is missing"
    let wrong := { row with value := some (.mk (.bool false) ⟨40,41⟩) }
    let .ok ([_],recovered) := Check.defineConsts.run {ready with consts := ready.consts.insert "K" wrong}
      | throw <| IO.userError "failed assignment did not collect one diagnostic"
    unless (recovered.tyAt.get? (0,40,41)).isNone && (recovered.tyAt.get? (0,1,5)).isSome do
      throw <| IO.userError "constant recovery kept a failed recording or lost a successful one"
    unless done.constOrder == order do
      throw <| IO.userError "constant definitions changed the declaration schedule"
    unless row.fromModel == fromModel && row.value.isSome &&
        ((checked.consts.get? "N").bind (·.value)).isSome do
      throw <| IO.userError "constant schedule lost a value or its owner"
  let .error _ := declared true none []
    | throw <| IO.userError "constant without a value passed declaration checking"
  let item := { (default : Check.ConstDef) with value := some x, valueUnit := 1 }
  let st := { start with
    units := #[default,default]
    consts := start.consts.insert "K" item
    resAt := start.resAt.insert (0,2,3) (.const "K"), tyAt := start.tyAt.insert (0,0,5) .int }
  let run := fun st n k => visit 10 { emptyContext with st } n (.value (.mk k ⟨0,5⟩))
  let blank := { st with resAt := {}, tyAt := {}, constTys := start.constTys.insert "K" .int }
  let read := Check.exprAt 20 (.mk (.path path) ⟨0,5⟩) none
  let .ok (_,global) := read.run blank
    | throw <| IO.userError "constant path did not check"
  let .ok ((),localState) := (Check.bind "K" .bool).run blank
    | throw <| IO.userError "failed to bind the shadowing local"
  let .ok (_,localResult) := read.run localState
    | throw <| IO.userError "local path did not check"
  let .ok (_,instanceResult) := read.run {localState with inMono := true, within := some "g"}
    | throw <| IO.userError "specialized path did not check"
  unless global.resAt.get? (0,2,3) == some (.const "K") &&
      global.tyAt.get? (0,0,5) == some .int && global.resAt.get? (0,0,5) == none &&
      localResult.resAt.get? (0,2,3) == some (.local_ "K") &&
      localResult.tyAt.get? (0,0,5) == some .bool &&
      instanceResult.monoRes.get? ("g",0,2,3) == some (.local_ "K") &&
      instanceResult.resAt.get? (0,2,3) == none do
    throw <| IO.userError "path resolution used the wrong name, span or recording owner"
  -- Repeat the ordinary name span in a generic and a synthetic owner.
  -- Changing only the lookup key must switch which table supplies the name.
  for generated in [false,true] do
    let sibling := if generated then "helper" else "G<Int>::read"
    let other := { global with within := some sibling, inMono := !generated, synthetic := generated }
    let .ok (_,both) := (Check.noteRes path.span (.fn sibling)).run other
      | throw <| IO.userError "sibling resolution did not check"
    let cx := { emptyContext with st := both, key := "read" }
    unless both.monoRes.get? ("read",0,2,3) == none &&
        BodyLimits.resolved cx path.span == some (.const "K") &&
        BodyLimits.resolved {cx with key := sibling} path.span == some (.fn sibling) do
      throw <| IO.userError s!"same-span write by {sibling} crossed callable keys"
  -- The ordinary table keeps the last write, the instance table the first.
  -- Returning to the initial value must leave the conflict visible in both.
  for mono in [false,true] do
    let before := if mono then instanceResult else localResult
    let cx := { emptyContext with st := before, key := "g" }
    let other := Check.noteRes ⟨2,3⟩ (.fn "other")
    let .ok (_,away) := (Check.noteRes ⟨8,9⟩ (.fn "other")).run before
      | throw <| IO.userError "unrelated resolution failed"
    let .ok (_,changed) := other.run away
      | throw <| IO.userError "conflicting resolution failed"
    let .ok (_,restored) := (Check.noteRes ⟨2,3⟩ (.local_ "K")).run changed
      | throw <| IO.userError "restoring the original resolution failed"
    let pos := path.span
    unless BodyLimits.resolved {cx with st := away} pos == some (.local_ "K") &&
        !resolutionClash {cx with st := away} pos &&
        BodyLimits.resolved {cx with st := changed} pos ==
          some (if mono then .local_ "K" else .fn "other") &&
        resolutionClash {cx with st := changed} pos &&
        BodyLimits.resolved {cx with st := restored} pos == some (.local_ "K") &&
        resolutionClash {cx with st := restored} pos do
      throw <| IO.userError s!"lost resolution or conflict history, instance = {mono}"
    let .error ⟨.limit .siteConflict,0,_,⟨2,3⟩,_⟩ :=
        visit 10 {cx with st := restored} 5 (.value (.mk (.path path) ⟨0,5⟩))
      | throw <| IO.userError "restored resolution hid a conflicting write"
  for k in [ExprKind.path path,.genericPath path [] none] do
    let .error ⟨.limit .bodyFuel,0,_,⟨2,3⟩,_⟩ := run st 1 k
      | throw <| IO.userError "path budget belongs to the path span"
    let .error ⟨.limit .bodyFuel,1,_,⟨40,41⟩,_⟩ := run st 4 k
      | throw <| IO.userError "constant fuel failure should move to the assignment unit"
    let .ok () := run st 5 k
      | throw <| IO.userError "constant reference should fit in five units"
    let .error ⟨.missingRecord,0,_,⟨0,5⟩,_⟩ := run {st with tyAt := start.tyAt} 5 k
      | throw <| IO.userError "constant type is recorded at the expression span"
    let .error ⟨.limit .siteConflict,0,_,⟨2,3⟩,_⟩ :=
        run {st with resClash := st.resClash.insert (none,0,2,3)} 5 k
      | throw <| IO.userError "resolution conflict should use the path span"
  let nested := Expr.mk (.path path) ⟨20,23⟩
  let cycle := { st with
    consts := st.consts.insert "K" {item with value := some nested}
    resAt := st.resAt.insert (1,2,3) (.const "K") }
  let .error ⟨.limit .constantCycle,1,_,⟨2,3⟩,_⟩ := run cycle 10 (.path path)
    | throw <| IO.userError "constant recursion must be detected inside its assignment"
  IO.println "Checked both constant orders, specialized resolution collisions, assignment unit and recursion"

/-- A rejected spread base is enough to refute a successful record
visit, even when earlier fields may fail first. -/
theorem spreadLimit {c : BodyLimits.ScanCx} {d : Nat} {s z : Span} {x : Expr}
    {path args fs} (plain : charge c s = 0) :
    ChildLimit (d+2) (.job c 3 (.value (.mk (.struct path args fs
      (some (.mk (.try_ x) z))) s))) c z .resultTry := by
  have slow : immediate c (.mk (.try_ x) z) = false := by
    unfold immediate
    cases BodyLimits.typed c (Expr.mk (.try_ x) z).sp <;> try rfl
    rename_i t
    cases t <;> rfl
  refine ⟨_,_,.down (.record (child := .expected c 2 (.mk (.try_ x) z)) ?_)
    (.down (.expected slow) .here),.value (.terminal .result)⟩
  rw [valueBudget,plain]
  exact .spread

#eval show IO Unit from do
  let path : _root_.Surface.Path := ⟨[⟨"R",0,1⟩],⟨0,1⟩⟩
  let name : Ident := ⟨"x",4,5⟩
  let x := Expr.mk (.int 7) ⟨7,8⟩
  let base := Expr.mk (.try_ x) ⟨11,15⟩
  let start := emptyContext.st
  let fields : List Check.Field := [⟨"x",.int⟩]
  let st := { start with
    types := #[⟨"R",.struct fields⟩,⟨"V",.variant [⟨"R",fields⟩]⟩]
    tyAt := start.tyAt.insert (0,0,17) (.def_ 0) }
  let run := fun ctx n v b => visit 10 { emptyContext with st := ctx } n
    (.value (.mk (.struct path [] [(name,v)] b) ⟨0,17⟩))
  let .error ⟨.limit .bodyFuel,_,_,⟨7,8⟩,_⟩ := run st 4 (some x) (some base)
    | throw <| IO.userError "explicit field destination should exhaust before the spread"
  let .error ⟨.limit .resultTry,_,_,⟨11,15⟩,_⟩ := run st 5 (some x) (some base)
    | throw <| IO.userError "spread refusal must survive the preceding explicit field"
  let deep := {st with types := #[⟨"R",.struct [⟨"x",.option .nat⟩]⟩]}
  let short := fun r => {deep with resAt := st.resAt.insert (0,4,5) r}
  for (r,tag) in [(Check.Res.const "K",BodyLimits.Tag.constantShorthand),
      (.atom 0 0,.atomShorthand),(.local_ "x",.nestedNatShorthand),(.ctor .bool 0,.bodyFuel)] do
    let .error ⟨.limit actual,_,_,⟨4,5⟩,_⟩ := run (short r) 2 none none
      | throw <| IO.userError "shorthand should stop at the field name"
    unless actual == tag do throw <| IO.userError "wrong shorthand limit"
  let localField := { short (.local_ "x") with tyAt := st.tyAt.insert (0,4,5) (.option .int) }
  let .ok () := run localField 2 none none
    | throw <| IO.userError "recorded local should permit the nested Nat comparison"
  let .error ⟨.limit .optionStruct,_,_,⟨0,17⟩,_⟩ :=
      run {st with tyAt := st.tyAt.insert (0,0,17) (.option .int)} 5 (some x) none
    | throw <| IO.userError "Option in record syntax should stop before field lookup"
  let variant := {st with tyAt := st.tyAt.insert (0,0,17) (.def_ 1)}
  let .error ⟨.missingRecord,_,_,⟨0,1⟩,_⟩ := run variant 5 (some x) none
    | throw <| IO.userError "variant fields need a recorded constructor"
  let hit := {variant with resAt := st.resAt.insert (0,0,1) (.ctor (.def_ 1) 0)}
  let .ok () := run hit 5 (some x) none
    | throw <| IO.userError "recorded variant payload should accept its explicit field"
  let .error ⟨.limit .siteConflict,_,_,⟨0,1⟩,_⟩ :=
      run {hit with resClash := st.resClash.insert (none,0,0,1)} 5 (some x) none
    | throw <| IO.userError "conflicting variant resolution must stop at the constructor"
  IO.println "Checked record destinations, spread, shorthand and variant field lookup"

#eval show IO Unit from do
  let x := Expr.mk (.bool true) ⟨2,6⟩
  let b := Block.mk [] x ⟨1,7⟩
  let run := fun n k => visit 10 emptyContext n (.value (.mk k ⟨0,9⟩))
  for k in [ExprKind.if_ x b none,.any [] (.arms []),.random ⟨"v",1,2⟩ x b,
      .within 1 b,.lambda .pipe [] none x,.closure [] x,.hole] do
    let .error _ := (Check.exprAt 20 (.mk k ⟨0,9⟩) none).run emptyContext.st
      | throw <| IO.userError "checker accepted non-value syntax as a value"
    let .error ⟨.missingRecord,_,_,⟨0,9⟩,_⟩ := run 1 k
      | throw <| IO.userError "non-value syntax should keep the missing-record diagnostic"
    let .error ⟨.limit .bodyFuel,_,_,⟨0,9⟩,_⟩ := run 0 k
      | throw <| IO.userError "expression fuel must take precedence over non-value syntax"
  IO.println "Checked all seven non-value forms after the common fuel check"

theorem emptySetOfLimit {c : BodyLimits.ScanCx} {d n : Nat} {s : Span} {x : Expr} :
    ChildLimit (d+1) (.job c n (.value (.mk (.setOf x [] none) s))) c s .emptySetOf :=
  ⟨_,_,.here,.compound .setOf (.inl ⟨rfl,rfl⟩)⟩

theorem fieldConflict {c : BodyLimits.ScanCx} {d n : Nat} {s : Span} {x : Expr} {f : Ident}
    (clash : resolutionClash c f.span = true) :
    ChildLimit (d+1) (.job c n (.value (.mk (.field x f) s))) c f.span .siteConflict :=
  ⟨_,_,.here,.compound .field (Requirements.fieldClash (n := valueBudget c n s) (x := x) clash)⟩

/-- A checked local getter whose declaration includes an unused parameter
takes the named-limit branch at the caller. No callee failure is needed. -/
theorem extraGetterParameter {c : BodyLimits.ScanCx} {d n : Nat} {s : Span} {x : Expr} {f : Ident}
    {fn : FnItem} {key ps r owner row fs}
    (decl : BodyHistory.Declaration c.st key fn c.unit ⟨ps,false,r⟩)
    (receiver : fn.selfParam.isSome = true) (extra : fn.params ≠ [])
    (inactive : ((c.recs.lookup key).isSome || c.active.contains key) = false)
    (hit : BodyLimits.resolved c f.span = some (.fn key)) (clear : resolutionClash c f.span = false)
    (base : BodyLimits.typed c x.sp = some (.def_ owner)) (record : c.st.types[owner]? = some row)
    (kind : row.kind = .struct fs) (absent : fs.any (·.name == f.text) = false)
    (room : valueBudget c n s > 0) :
    ChildLimit (d+1) (.job c n (.value (.mk (.field x f) s))) c f.span .callArity := by
  refine ⟨_,_,.here,.compound .field ?_⟩
  change (Requirements.field (Requirements.source c) (valueBudget c n s) x f).issue f.span (.limit .callArity)
  cases eq : valueBudget c n s with
  | zero => rw [eq] at room; contradiction
  | succ => exact Requirements.fieldArity decl receiver extra inactive hit clear base record kind absent

theorem quantifiedBody {c : BodyLimits.ScanCx} {d : Nat} {s : Span} {b : Block} :
    ChildEdge (d+1) (.job c 3 (.value (.mk (.quant .all [] b) s))) d
      (.job c (valueBudget c 3 s - 2) (.block false b)) := by
  refine .compound .quant ?_ rfl
  exact .inr ⟨true,⟨(none,()),rfl,rfl⟩,rfl⟩

#eval show IO Unit from do
  let path : _root_.Surface.Path := ⟨[⟨"f",12,13⟩],⟨12,13⟩⟩
  let call := ExprKind.call (.mk (.path path) path.span) []
  let x := Expr.mk (.bool true) ⟨7,11⟩
  let bad := Expr.mk (.try_ x) ⟨50,55⟩
  let fn : FnItem := ⟨false,.fn,⟨"f",32,33⟩,none,[],
    .mk (.path ⟨[⟨"Bool",43,47⟩],⟨43,47⟩⟩ []) ⟨43,47⟩,
    .mk [] bad ⟨49,56⟩,⟨28,56⟩,[]⟩
  let start := emptyContext.st
  let st := { start with fnDefs := start.fnDefs.insert "f" (fn,0)
                         callables := start.callables.insert "f" (.fn [] .bool)
                         resAt := start.resAt.insert (0,12,13) (.fn "f") }
  let run := fun st stack recs k =>
    visit 12 { emptyContext with st, key := "caller", stack, recs } 20 (.value (.mk k ⟨7,23⟩))
  let .error ⟨.limit .resultTry,0,"f",⟨50,55⟩,_⟩ := run st [] [] call
    | throw <| IO.userError "ordinary pure call lost its callee"
  let active := ["caller","f"]
  let .error ⟨.limit .resultTry,0,"f",⟨50,55⟩,_⟩ := run st active [] call
    | throw <| IO.userError "first recursive call skipped its body"
  let .ok () := run st active [("f",.bool,.bool)] call
    | throw <| IO.userError "installed recursive signature should cut off the body"
  let .error ⟨.limit .recursiveSignature,0,"caller",⟨12,13⟩,_⟩ :=
      run st active [("f",.bool,.int)] call
    | throw <| IO.userError "incompatible recursive result should stop at the name"
  let short := { st with callables := st.callables.insert "f" (.fn [.bool] .bool) }
  let .error ⟨.limit .callArity,0,"caller",⟨12,13⟩,"f"⟩ := run short [] [] call
    | throw <| IO.userError "ordinary call zipped away the missing argument"
  let .error ⟨.limit .recursiveSignature,0,"caller",⟨12,13⟩,"f"⟩ := run short active [] call
    | throw <| IO.userError "recursive arity lost its signature diagnostic"
  let field := ExprKind.field x ⟨"f",12,13⟩
  let .ok () := run start [] [] field
    | throw <| IO.userError "ordinary field should require only the receiver"
  let .error ⟨.limit .receiverForm,0,"caller",⟨12,13⟩,_⟩ := run st [] [] field
    | throw <| IO.userError "resolved field should check receiver form"
  let rng := Expr.mk (.range x bad true) ⟨7,55⟩
  let .error ⟨.limit .resultTry,0,"caller",⟨50,55⟩,_⟩ :=
      run start [] [] (.method rng ⟨"len",56,59⟩ [])
    | throw <| IO.userError "range length skipped its upper endpoint"
  let seq := { st with tyAt := st.tyAt.insert (0,7,11) (.seq .bool) }
  let .error ⟨.limit .siteConflict,0,"caller",⟨12,13⟩,_⟩ :=
      run seq [] [] (.method x ⟨"len",12,13⟩ [])
    | throw <| IO.userError "intrinsic inherited an unrelated function"
  IO.println "Checked field dispatch, pure recursion, installed signatures and method lookup"

#eval show IO Unit from do
  let start := emptyContext.st
  let name : _root_.Surface.Path := ⟨[⟨"i",5,6⟩],⟨5,6⟩⟩
  let pat := Pattern.mk (.path name) name.span
  let key := Expr.mk (.path name) name.span
  let bind := fun e => Binder.mk pat (.in_ e) ⟨5,18⟩
  let x := Expr.mk (.bool true) ⟨10,14⟩
  let bad := Expr.mk (.try_ x) ⟨22,27⟩
  let bs := fun xs => [bind (.mk (.seq xs) ⟨9,15⟩)]
  let st := { start with patTy := start.patTy.insert (0,5,6) .bool
                         tyAt := start.tyAt.insert (0,9,15) (.seq .bool) }
  let run := fun st k => visit 12 { emptyContext with st, key := "p" } 20 (.value (.mk k ⟨1,32⟩))
  let .error ⟨.limit .emptySetOf,0,"p",⟨1,32⟩,_⟩ := run st (.setOf bad [] none)
    | throw <| IO.userError "empty set comprehension should stop before the projection"
  let .error ⟨.missingRecord,0,"p",⟨5,6⟩,_⟩ := run start (.setOf bad (bs []) none)
    | throw <| IO.userError "missing binder type should remain a missing record"
  let .ok () := run st (.seqOf bad (bs []) (some bad))
    | throw <| IO.userError "empty sequence should skip the projection and filter"
  let .error ⟨.limit .resultTry,0,"p",⟨22,27⟩,_⟩ := run st (.seqOf x (bs [x]) (some bad))
    | throw <| IO.userError "nonempty sequence should reach the filter"
  let .error ⟨.limit .mapKey,0,"p",⟨10,14⟩,_⟩ := run st (.mapOf x bad (bs [x]))
    | throw <| IO.userError "unrelated key should stop at the key span"
  let .error ⟨.limit .resultTry,0,"p",⟨22,27⟩,_⟩ := run st (.mapOf key bad [bind x])
    | throw <| IO.userError "matching key should reach the map projection"
  let body := Block.mk [] bad ⟨21,28⟩
  let .error ⟨.limit .sequenceSum,0,"p",⟨9,15⟩,_⟩ := run st (.quant .sum (bs [x]) body)
    | throw <| IO.userError "sequence sum should fail at its domain"
  let .error ⟨.limit .resultTry,0,"p",⟨22,27⟩,_⟩ := run st (.quant .all [bind x] body)
    | throw <| IO.userError "universal quantification should enter its block"
  let inner := Pattern.mk (.path ⟨[⟨"j",17,18⟩],⟨17,18⟩⟩) ⟨17,18⟩
  let nested := { st with patTy := (st.patTy.insert (0,5,6) (.set (.set .bool))).insert (0,17,18) .bool }
  let union := fun n => visit 12 { emptyContext with st := nested, key := "p" } n
    (.value (.mk (.setOf x [bind (.mk .selfValue ⟨10,14⟩),
      .mk inner (.in_ (.mk .selfValue ⟨22,26⟩)) ⟨17,26⟩] none) ⟨1,32⟩))
  let .error ⟨.limit .bodyFuel,0,"p",⟨5,18⟩,_⟩ := union 6
    | throw <| IO.userError "outer union probe should exhaust at the first binder"
  let .ok () := union 7 | throw <| IO.userError "union probe should fit one unit later"
  IO.println "Checked domain records, sequence cutoff, comprehension keys and quantified bodies"

theorem secondGuardLimit {c : BodyLimits.ScanCx} {d : Nat} {x y tail : Expr} {s a b : Span}
    (slow : immediate c y = false) :
    ChildLimit (d+2) (.job c 3 (.block false
      (.mk [.require x a,.require y b] tail s))) c y.sp .bodyFuel := by
  refine ⟨_,_,.down (.statement (before := [.require x a]) (after := [])
    (n := 2) .guard rfl rfl) (.down (.expected slow) .here),.value (.spent (Nat.zero_le _))⟩

#eval show IO Unit from do
  let x := Expr.mk (.bool true) ⟨3,7⟩
  let y := Expr.mk (.bool false) ⟨10,15⟩
  let run := fun n second => visit 5 { emptyContext with key := "nested" } n
    (.block false (.mk [.require x ⟨1,7⟩,second] (.mk (.bool true) ⟨16,20⟩) ⟨0,21⟩))
  let guard := Stmt.require y ⟨8,15⟩
  let .error ⟨.limit .bodyFuel,0,"nested",⟨10,15⟩,_⟩ := run 3 guard
    | throw <| IO.userError "the second guard should pay for the first statement"
  let .ok () := run 4 guard | throw <| IO.userError "both guards and tail should fit at four"
  let .error ⟨.missingRecord,0,"nested",⟨10,15⟩,_⟩ :=
      run 4 (.requireLet (.mk .wild ⟨8,9⟩) y ⟨8,15⟩)
    | throw <| IO.userError "absent scrutinee type should remain a missing record"
  IO.println "Checked nested statement prefix fuel and missing guard records"

/-- An initial guard reaches its own value after the expected-type wrapper.
The diagnostic retains the span of the expression. -/
theorem initialGuardTry {st : Check.St} {rs : BodyLimits.RequestRoots st}
    {x tail : Expr} {s a sp : Span} {ys : List Stmt}
    (body : rs.initial.fn.body = .mk (.require (.mk (.try_ x) s) a :: ys) tail sp) :
    RequestLimit rs (rootCx st rs.initial) s .resultTry := by
  have slow : immediate (rootCx st rs.initial) (.mk (.try_ x) s) = false := by
    unfold immediate
    split <;> first | contradiction | rfl
  refine .child (before := []) .initial body .guard rfl ?_
  exact ⟨1000,_,.down (.expected (n := 998) slow) .here,.value (.terminal .result)⟩

/-- A predicate let reaches the RHS as a value without a step-action probe. -/
theorem predicateLetTry {st : Check.St} {rs : BodyLimits.RequestRoots st}
    {j : Nat} {q} {x tail : Expr} {s a sp : Span} {ys : List Stmt}
    (hit : rs.tests[j]? = some q)
    (body : q.val.fn.body = .mk (.let_ drawName none (.mk (.try_ x) s) a :: ys) tail sp) :
    RequestLimit rs (rootCx st q.val) s .resultTry := by
  refine .child (before := []) (.predicate hit) body
    (.let_ ⟨by intro h; contradiction,by intro h; contradiction⟩ .none
      (.plain (by intro h; contradiction))) (.inl rfl) ?_
  exact ⟨1000,_,.here,.value (e := .mk (.try_ x) s) (.terminal .result)⟩

/-- Charging for the keys leaves just the expected-type wrapper
and no fuel for the value at the last pick. -/
theorem nextMapPick {st : Check.St} {rs : BodyLimits.RequestRoots st}
    {keys vals dom tail : Expr} {a sp : Span} {ys : List Stmt}
    (shape : Maps dom keys vals)
    (size : BodyLimits.enumeration (rootCx st rs.next) keys = .ok (.closed 997))
    (slow : immediate (rootCx st rs.next) vals = false)
    (body : rs.next.fn.body = .mk (.let_ drawName none (drawLet dom) a :: ys) tail sp) :
    RequestLimit rs (rootCx st rs.next) vals.sp .bodyFuel := by
  refine .child (before := []) .next body
    (.let_ ⟨fun _ _ => rfl,fun _ h => by contradiction⟩ .none (.maps rfl shape))
    (PickChild.last size (by decide)) ?_
  exact ⟨1000,_,.down (.expected (n := 0) slow) .here,.value (.spent (Nat.zero_le _))⟩

/-- A later predicate occurrence still supplies a real refusal at its
own tail, without requiring successful scans of earlier occurrences. -/
theorem predicateTry {st : Check.St} {rs : BodyLimits.RequestRoots st}
    {j : Nat} {q} {ys : List _root_.Surface.Stmt} {x : _root_.Surface.Expr} {s sp : Span}
    (hit : rs.tests[j]? = some q) (body : q.val.fn.body = .mk ys (.mk (.try_ x) s) sp)
    (selected : BodyLimits.roots st = .ok rs) : BodyLimits.scan st ≠ .ok () :=
  RequestLimit.rejects (.tail (.predicate hit) body ⟨_,_,.here,.value (.terminal .result)⟩) selected

/-- After 998 guards the next action can enter the return but has
no fuel for its receiver operand. -/
theorem guardBoundary {st : Check.St} {rs : BodyLimits.RequestRoots st}
    {ys : List _root_.Surface.Stmt} {s sp : Span} (size : ys.length = 998)
    (guards : ∀ y ∈ ys, ∃ x site, y = .require x site)
    (body : rs.next.fn.body = .mk ys (.mk .selfValue s) sp)
    (selected : BodyLimits.roots st = .ok rs) : BodyLimits.scan st ≠ .ok () := by
  have cost : ys.map (BodyLimits.stmtCost true) = List.replicate 998 1 := by
    rw [← size,← List.map_const']
    apply List.map_congr_left
    intro y mem
    obtain ⟨_,_,rfl⟩ := guards y mem
    rfl
  refine RequestLimit.rejects (a := rootCx st rs.next) (s := s) (tag := .bodyFuel)
    (.tail .next body ?_) selected
  rw [afterPrefix,cost,List.sum_replicate_nat,Nat.mul_one]
  change ChildLimit 1000 (.job (rootCx st rs.next) 1 (.action (.mk .selfValue s)))
    (rootCx st rs.next) s .bodyFuel
  exact ⟨999,_,.down (.returned (n := 0) rfl) .here,.value (.spent (Nat.zero_le _))⟩

/-- A computed endpoint inherits its writer's owner below the state
layout, also when the key was shared. -/
theorem endpointTry {st : Check.St} {rs : BodyLimits.RequestRoots st}
    {k u adj} {x : _root_.Surface.Expr} {s : Span}
    (source : BoundAt rs k (.mk (.try_ x) s) u adj)
    (selected : BodyLimits.roots st = .ok rs) : BodyLimits.scan st ≠ .ok () :=
  RequestLimit.rejects (.bound source ⟨_,_,.here,.value (.terminal .result)⟩) selected

/-- A failure in the tail of a computed endpoint belongs to the inner
expression. No successful scan of another endpoint is needed. -/
theorem endpointBlock {st : Check.St} {rs : BodyLimits.RequestRoots st}
    {k u adj} {x : Expr} {s sp outer : Span}
    (source : BoundAt rs k (.mk (.block (.mk [] (.mk (.try_ x) s) sp)) outer) u adj) :
    RequestLimit rs (endpoint (BodyLimits.stateScope st rs.initial.unit) k u) s .resultTry := by
  let c := endpoint (BodyLimits.stateScope st rs.initial.unit) k u
  have pos : 0 < valueBudget c (1000-2) outer := by
    unfold valueBudget charge
    split <;> decide
  suffices child : ∀ n, ChildLimit 1000 (.job c (n+1)
      (.block false (.mk [] (.mk (.try_ x) s) sp))) c s .resultTry by
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    change valueBudget c (1000-2) outer = n+1 at hn
    obtain ⟨i,leaf,path,why⟩ := child n
    rw [← hn] at path
    exact .bound source ⟨i,leaf,.down (.branch .block) path,why⟩
  intro n
  exact ⟨999,_,.down .tail .here,.value (e := .mk (.try_ x) s) (.terminal .result)⟩

/-- Predicate lets must record their RHS even if the scan later fails. -/
theorem predicateRhs {g : Graph} {model : String} {st : Check.St}
    {rs : BodyLimits.RequestRoots st} {r : BodyLimits.Root} {i : Nat}
    {xs ys : List Stmt} {q ann s tail sp} {rhs : Expr}
    (init : st.callables.get? rs.initial.key = some (.action [] rs.state))
    (next : st.callables.get? rs.next.key = some (.action [rs.state] rs.state))
    (hc : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (member : RootAt rs i false r)
    (body : r.fn.body = .mk (xs ++ .let_ q ann rhs s :: ys) tail sp) :
    ∃ t, BodyLimits.typed (rootCx st r) rhs.sp = some t := by
  rcases member.typedOrProbe init next hc selected body (by intro h; contradiction) with
    found | ⟨bad,_⟩
  · exact found
  contradiction

/-- A pure helper can return a record without entering the Result loop.
A destructuring let in that helper still gets its own RHS slot. -/
theorem helperRhs {g : Graph} {model : String} {c : BodyLimits.ScanCx}
    {rs : BodyLimits.RequestRoots c.st} {f : FnItem} {id : Nat}
    {q ann s tail sp pos} {a b : Expr}
    (hc : Check.checkModel g model true = .ok c.st)
    (selected : BodyLimits.roots c.st = .ok rs)
    (item : c.st.fnDefs.get? c.key = some (f,c.unit))
    (sig : c.st.callables.get? c.key = some (.fn [.int,.int] (.def_ id)))
    (body : f.body = .mk [.let_ q ann (.mk (.tuple [a,b]) pos) s] tail sp) :
    ∃ t, BodyLimits.typed c pos = some t := by
  have ev := recordedCall (c := c) (sig := ⟨[.int,.int],false,.def_ id⟩)
    hc selected item (by rw [sig]; rfl) (fun _ _ _ => rfl) body
  rcases RecordedSuffix.typedOrProbe (before := []) (after := []) ev selected body
    (by intro h; contradiction) with found | ⟨bad,_⟩
  · exact found
  contradiction

/-- The sole statement of this action is a match guard. It cannot be
the site of a missing record, even when the scrutinee itself fails. -/
theorem inlineGuard {g : Graph} {model : String} {c : BodyLimits.ScanCx}
    {rs : BodyLimits.RequestRoots c.st} {f : FnItem} {params result}
    {q rhs s tail sp i n} {p : BodyLimits.Problem}
    (hc : Check.checkModel g model true = .ok c.st)
    (selected : BodyLimits.roots c.st = .ok rs)
    (item : c.st.fnDefs.get? c.key = some (f,c.unit))
    (sig : c.st.callables.get? c.key = some (.action params result))
    (body : f.body = .mk [.requireLet q rhs s] tail sp) :
    ¬ Frontier p i (.job c n (.block true f.body)) := by
  intro more
  obtain ⟨before,stmt,after,y,site,eq,gap⟩ := actionFrontier hc selected item sig rfl more
  rw [body] at eq
  cases before with
  | nil => cases eq; cases gap
  | cons => simp at eq

/-- Destructuring after a propagation needs the tuple's own slot. The
preceding binding reads only its inner expression. -/
theorem resultTuple {g : Graph} {model : String} {c : BodyLimits.ScanCx}
    {rs : BodyLimits.RequestRoots c.st} {f : FnItem} {id : Nat}
    {params tail sp} {inner a b : Expr}
    (hc : Check.checkModel g model true = .ok c.st)
    (selected : BodyLimits.roots c.st = .ok rs)
    (item : c.st.fnDefs.get? c.key = some (f,c.unit))
    (sig : c.st.callables.get? c.key = some (.fn params (.def_ id)))
    (body : f.body = .mk [
      .let_ drawName none (.mk (.try_ inner) ⟨9,13⟩) ⟨1,14⟩,
      .let_ (.mk (.tuple [.mk .wild ⟨20,21⟩,.mk .wild ⟨23,24⟩]) ⟨19,25⟩)
        none (.mk (.tuple [a,b]) ⟨28,34⟩) ⟨15,35⟩] tail sp) :
    ∃ t, BodyLimits.typed c ⟨28,34⟩ = some t := by
  obtain ⟨_,_,_,_,eq,_,read⟩ := resultRead
    (before := [.let_ drawName none (.mk (.try_ inner) ⟨9,13⟩) ⟨1,14⟩])
    (after := []) hc selected item sig body rfl
  cases eq
  exact read rfl

theorem pureCallLeaf {g : Graph} {m : String} {c a : BodyLimits.ScanCx}
    {rs : BodyLimits.RequestRoots c.st} {n i k : Nat} {p : BodyLimits.Problem}
    {s : Span} {f : Expr} {args : List Arg} {b : Block}
    (hc : Check.checkModel g m true = .ok c.st) (selected : BodyLimits.roots c.st = .ok rs)
    (need : (Requirements.forValue c n s (.call f args)).needs (.job a k (.block false b))) :
    ¬ Frontier p i (.job a k (.block false b)) := by
  have hit : Requirements.CallTarget c.st (.job a k (.block false b)) :=
    Requirements.CallForm.targets (c := c) (n := n) (s := s) (k := .call f args) .call need
  exact Requirements.CallTarget.pure hit hc selected

/-- A selected operand can cross several scopes before calling an
action. Even then its callee cannot stop at a local guard. -/
theorem nestedActionGuard {g : Graph} {model : String} {x : Child}
    {rs : BodyLimits.RequestRoots x.state} {c a : BodyLimits.ScanCx}
    {d i n k : Nat} {p : BodyLimits.Problem} {q rhs site tail sp f args pos}
    (hc : Check.checkModel g model true = .ok x.state)
    (selected : BodyLimits.roots x.state = .ok rs)
    (path : ChildPath d x (i+1) (.job c n (.action (.mk (.call f args) pos))))
    (edge : ChildEdge (i+1) (.job c n (.action (.mk (.call f args) pos))) i
      (.job a k (.block true (.mk [.requireLet q rhs site] tail sp)))) :
    ¬ Frontier p i (.job a k (.block true (.mk [.requireLet q rhs site] tail sp))) := by
  intro more
  have hit := edge.callTarget (.action .function)
  rw [path.state] at hit
  obtain ⟨_,before,stmt,after,y,b,eq,gap⟩ := Requirements.CallTarget.probe hit hc selected more
  cases before with
  | nil => cases eq; cases gap
  | cons => simp at eq

/-- A retry can expand the outer and inner or-pattern. Both action
and value scans must still read the original Boolean scrutinee. -/
theorem nestedOrRead {c : BodyLimits.ScanCx} {x y : Expr} {p : BodyLimits.Problem}
    {n i : Nat} {s : Span} (hit : BodyLimits.typed c x.sp = some .bool) :
    let pats := Pattern.mk (.or [
      .mk (.or [.mk (.bool true) ⟨10,14⟩]) ⟨9,15⟩, .mk .wild ⟨17,18⟩]) ⟨9,18⟩
    let e := Expr.mk (.match_ x [.mk pats y ⟨9,23⟩]) s
    ¬ Frontier p i (.job c n (.action e)) ∧ ¬ Frontier p i (.job c n (.value e)) := by
  intro pats e
  have impossible : ¬ MatchGap c p x [.mk pats y ⟨9,23⟩] := by
    intro gap
    apply gap.excludes hit
    intro q rhs z mem
    cases List.mem_singleton.mp mem
    apply ArmPlan.AlternativesKnown.or
    intro a ha
    rcases List.mem_cons.mp ha with rfl | last
    · apply ArmPlan.AlternativesKnown.or
      intro b hb
      cases List.mem_singleton.mp hb
      intro q alt
      cases alt
      exact PatternKnown.simple rfl
    cases List.mem_singleton.mp last
    intro q alt
    cases alt
    exact PatternKnown.simple rfl
  exact ⟨fun bad => impossible bad.actionMatch,fun bad => impossible bad.valueMatch⟩

/-- A positional alternative can bind a payload under the names
exported by an earlier branch. Replay must preserve its writes. -/
theorem replayPayload {d : Nat} {b z : Check.St} {t : Check.Ty} {ip}
    (run : (Check.patternAt d
      (.mk (.positional ⟨[⟨"Some",9,13⟩],⟨9,13⟩⟩ [drawName]) ⟨9,16⟩)
      (.option t) (some [("x",t)])).run b = .ok (ip,z)) :
    (Check.patternAt d
      (.mk (.positional ⟨[⟨"Some",9,13⟩],⟨9,13⟩⟩ [drawName]) ⟨9,16⟩)
      (.option t) none).run b = .ok (ip,z) :=
  PatternReplay.erase run

/-- Even when the tested constructor is in the second branch of
an inner or-pattern, its lookups come from its own checker scope. -/
theorem laterConstructor {c : BodyLimits.ScanCx} {d : Nat}
    {b z : Check.St} {ip : Check.IPat} {t : Check.Ty} {first second last : Pattern}
    (reg : BodyStmt.Guard.Registry c.st)
    (state : BodyHistory.Index.State (BodyHistory.Index.extent b) b)
    (valid : BodyHistory.Index.Good (BodyHistory.Index.extent b) t)
    (run : (Check.patternAt d (.mk (.or [first,
      .mk (.or [second,last]) ⟨12,27⟩]) ⟨4,27⟩) t none).run b = .ok (ip,z))
    (unit : b.cur = c.unit) (later : BodyHistory.Pass.Tables z c.st)
    (ready : c.unit < c.st.units.size ∧ c.st.opaqueTys = []) :
    PatternKnown c last t := by
  have fact := PatternReplay.alternatives (cx := c) reg state valid run unit later ready
  intro n loc kind why
  exact fact last (.or (List.mem_cons_of_mem _ List.mem_cons_self)
    (.or (List.mem_cons_of_mem _ List.mem_cons_self) .here)) why

/-- Two matches between the root and a literal still protect the
literal's own recording, independently of the two arm lists. -/
theorem nestedLiteral {c : BodyLimits.ScanCx} {lit : CollectionLiteral}
    {s t u : Span} {xs ys : List Arm} {p i n}
    (ok : ValueRecording c (.mk (.match_ (.mk (.match_ (.mk lit.kind s) xs) t) ys) u)) :
    ¬ Frontier p i (.job c n (.value (.mk lit.kind s))) :=
  ok.scrutinee.1.scrutinee.1.checkedValue.noLiteral

#eval show IO Unit from do
  let item := Expr.mk (.bool true) ⟨23,27⟩
  let keys := Expr.mk (.set [item]) ⟨22,28⟩
  let branch := fun lo => Arm.mk (.mk .wild ⟨lo,lo+1⟩)
    (.mk (.bool true) ⟨lo+5,lo+9⟩) ⟨lo,lo+9⟩
  let inner := Expr.mk (.match_ keys [branch 31]) ⟨15,42⟩
  let outer := Expr.mk (.match_ inner [branch 45]) ⟨8,56⟩
  let .ok (_,st) := (Check.exprAt 34 outer none).run emptyContext.st
    | throw <| IO.userError "nested match failed to check"
  let cx := { emptyContext.toCx with st }
  unless BodyLimits.typed cx keys.sp == some (.set .bool) &&
      BodyLimits.typed cx inner.sp == some .bool && BodyLimits.typed cx outer.sp == some .bool do
    throw <| IO.userError "nested match lost the set slot or a match result"
  IO.println "Checked a set literal beneath two match scrutinees"

/-- The leading arm needs context. Selecting index 1 first must still
check index 0, using the sibling type inferred from index 1. -/
theorem laterSeed {xs : List Arm} {b z u : Check.St} {order : List Nat}
    (size : xs.length = 2) (plan : ValueArms.Schedule xs b none z order)
    (search : ((List.range xs.length).findM? (ValueArms.infer (ValueArms.plain xs))).run b =
      .ok (some 1,u)) : order = [1,0] := by
  rw [(plan.seeded search).2,size]
  rfl

#eval show IO Unit from do
  let src := Expr.mk (.bool false) ⟨6,11⟩
  let empty := Arm.mk (.mk (.bool false) ⟨14,19⟩) (.mk (.set []) ⟨23,25⟩) ⟨14,25⟩
  let seed := Arm.mk (.mk .wild ⟨27,28⟩)
    (.mk (.set [.mk (.bool true) ⟨33,37⟩]) ⟨32,38⟩) ⟨27,38⟩
  let run := fun arms want => (Check.exprAt 34
    (.mk (.match_ src arms) ⟨0,40⟩) want).run emptyContext.st
  let .ok (some 1,_) := ((List.range 2).findM?
      (ValueArms.infer (ValueArms.plain [empty,seed]))).run emptyContext.st
    | throw <| IO.userError "expected the second arm to supply the set type"
  for want in [none,some (Check.Ty.set .bool)] do
    let .ok (v,st) := run [empty,seed] want
      | throw <| IO.userError "match failed to check the context-dependent arm"
    let cx := { emptyContext.toCx with st }
    unless BodyLimits.typed cx src.sp == some .bool && BodyLimits.typed cx ⟨0,40⟩ == some (.set .bool) do
      throw <| IO.userError "value match overwrote its scrutinee or lost the outer result"
    unless v.ty == .set .bool && BodyLimits.typed cx ⟨23,25⟩ == some (.set .bool) &&
        BodyLimits.typed cx ⟨32,38⟩ == some (.set .bool) do
      throw <| IO.userError "source-order match recordings were lost"
  let .ok ((),post) := (Check.stepAt 32 (.mk (.match_ src [empty,seed]) ⟨0,40⟩)
    (.set .bool)).run emptyContext.st
    | throw <| IO.userError "action match failed to check"
  let cx := { emptyContext.toCx with st := post }
  unless BodyLimits.typed cx src.sp == some .bool && BodyLimits.typed cx ⟨32,38⟩ == some (.set .bool) do
    throw <| IO.userError "action arms overwrote the scrutinee or lost the last branch"
  IO.println "Checked value match arm visits with a later inference seed and an expected type"

/- The second arm both supplies the inferred type and binds a local.
Its two operand resolutions must survive the later empty-set check. -/
#eval show IO Unit from do
  let path := fun name off =>
    _root_.Surface.Path.mk [⟨name,off,off+1⟩] ⟨off,off+1⟩
  let read := fun name off => Expr.mk (.path (path name off)) ⟨off,off+1⟩
  let .ok (_,start) := (Check.bind "b" .bool).run emptyContext.st
    | throw <| IO.userError "failed to bind the match scrutinee"
  let first := Arm.mk (.mk (.bool false) ⟨10,15⟩) (.mk (.set []) ⟨19,21⟩) ⟨10,21⟩
  let both := Expr.mk (.binary .and (read "a" 29) (read "b" 34)) ⟨29,35⟩
  let seed := Arm.mk (.mk (.path (path "a" 23)) ⟨23,24⟩)
    (.mk (.set [both]) ⟨28,36⟩) ⟨23,36⟩
  let root := Expr.mk (.match_ (read "b" 6) [first,seed]) ⟨0,38⟩
  let .ok (some 1,_) := ((List.range 2).findM?
      (ValueArms.infer (ValueArms.plain [first,seed]))).run start
    | throw <| IO.userError "expected the binding arm to supply the set type"
  for want in [none,some (Check.Ty.set .bool)] do
    let .ok (v,st) := (Check.exprAt 64 root want).run start
      | throw <| IO.userError "match with inferred arm binding did not check"
    let .ok (none,_) := (Check.lookup "a").run st
      | throw <| IO.userError "pattern binding leaked out of the arm"
    let cx := { emptyContext with st }
    unless v.ty == .set .bool && BodyLimits.typed cx.toCx both.sp == some .bool do
      throw <| IO.userError "match lost the inferred result or its descendant type"
    let .ok () := visit 48 cx 96 (.value root)
      | throw <| IO.userError "scanner rejected the checked match"
    for off in [6,29,34] do
      let broken := { cx with st := { st with resAt := st.resAt.erase (0,off,off+1) } }
      let .error ⟨.missingRecord,0,_,pos,_⟩ := visit 48 broken 96 (.value root)
        | throw <| IO.userError "scanner missed a deleted match resolution"
      unless pos == Span.mk off (off+1) do
        throw <| IO.userError "match resolution failure at the wrong span"
    let broken := { cx with st := { st with tyAt := st.tyAt.erase (0,19,21) } }
    let .error ⟨.missingRecord,0,_,⟨19,21⟩,_⟩ := visit 48 broken 96 (.value root)
      | throw <| IO.userError "scanner missed the deleted first arm type"
  let .ok ((),post) := (Check.stepAt 64 root (.set .bool)).run start
    | throw <| IO.userError "action match with a binding arm did not check"
  let cx := { emptyContext with st := post }
  let .ok () := visit 48 cx 96 (.action root)
    | throw <| IO.userError "scanner rejected the recorded action match"
  for off in [6,29,34] do
    let broken := { cx with st := { post with resAt := post.resAt.erase (0,off,off+1) } }
    let .error ⟨.missingRecord,0,_,pos,_⟩ := visit 48 broken 96 (.action root)
      | throw <| IO.userError "scanner missed a deleted action match resolution"
    unless pos == Span.mk off (off+1) do
      throw <| IO.userError "action match lost the selected child location"
  let broken := { cx with st := { post with tyAt := post.tyAt.erase (0,19,21) } }
  let .error ⟨.missingRecord,0,_,⟨19,21⟩,_⟩ := visit 48 broken 96 (.action root)
    | throw <| IO.userError "scanner missed the deleted first action arm type"
  IO.println "Checked action match scrutinee, binding arm and earlier empty set"
  IO.println "Checked scoped match recordings through sibling inference and coverage"

#eval show IO Unit from do
  let .ok (_,start) := (Check.bind "x" .bool).run emptyContext.st
    | throw <| IO.userError "failed to bind the middle operand"
  let x := Expr.mk (.path ⟨[⟨"x",8,9⟩],⟨8,9⟩⟩) ⟨8,9⟩
  for op in [BinaryOp.and, .or, .implies] do
    let lhs := Expr.mk (.binary op (.mk (.bool true) ⟨0,4⟩) x) ⟨0,9⟩
    let root := Expr.mk (.binary op lhs (.mk (.bool false) ⟨13,18⟩)) ⟨0,18⟩
    let .ok (_,st) := (Check.exprAt 40 root none).run start
      | throw <| IO.userError "logical chain did not check"
    let cx := { emptyContext with st }
    let middle := if op == .implies then some Check.Ty.bool else none
    unless BodyLimits.typed cx.toCx lhs.sp == middle &&
        BodyLimits.typed cx.toCx root.sp == some .bool &&
        BodyLimits.typed cx.toCx x.sp == some .bool &&
        st.resAt.get? (0,8,9) == some (.local_ "x") do
      throw <| IO.userError "logical chain did not retain the checked operands"
    let .ok () := visit 24 cx 32 (.value root)
      | throw <| IO.userError "scanner required a skipped intermediate recording"
  IO.println "Checked flattened logical chains and the ordinary implication visit"

#eval show IO Unit from do
  let .ok (_,start) := (Check.bind "i" .int).run emptyContext.st
    | throw <| IO.userError "failed to bind the sequence index"
  let endpoint := fun off val =>
    let seq := Expr.mk (.seq [.mk (.int val) ⟨off+1,off+2⟩]) ⟨off,off+3⟩
    let pos := Span.mk (off+4) (off+5)
    let idx := Expr.mk (.path ⟨[⟨"i",off+4,off+5⟩],pos⟩) pos
    Expr.mk (.index seq idx) ⟨off,off+6⟩
  let lo := endpoint 0 7
  let hi := endpoint 9 8
  let root := Expr.mk (.range lo hi true) ⟨0,15⟩
  let .ok (_,st) := (Check.exprAt 48 root none).run start
    | throw <| IO.userError "range with two sequence lookups did not check"
  let cx := { emptyContext with st }
  unless BodyLimits.typed cx.toCx lo.sp == some .int &&
      BodyLimits.typed cx.toCx hi.sp == some .int &&
      st.resAt.get? (0,4,5) == some (.local_ "i") &&
      st.resAt.get? (0,13,14) == some (.local_ "i") do
    throw <| IO.userError "lost a range endpoint or index recording"
  let .ok () := visit 24 cx 32 (.value root)
    | throw <| IO.userError "scanner rejected the recorded range"
  for key in [(0,4,5),(0,13,14)] do
    let broken := { cx with st := { st with resAt := st.resAt.erase key } }
    let .error ⟨.missingRecord,0,_,sp,_⟩ := visit 24 broken 32 (.value root)
      | throw <| IO.userError "erased index resolution was not required"
    unless (sp.lo,sp.hi) == key.2 do
      throw <| IO.userError "missing index reported at the wrong occurrence"
  IO.println "Checked both index paths beneath range endpoints"

#eval show IO Unit from do
  let .ok (_,start) := (Check.bind "b" (.bv false 8)).run emptyContext.st
    | throw <| IO.userError "failed to bind the bitvector"
  let lhs := Expr.mk (.path ⟨[⟨"b",0,1⟩],⟨0,1⟩⟩) ⟨0,1⟩
  let rhs := Expr.mk (.set [.mk (.int 3) ⟨6,7⟩]) ⟨5,8⟩
  let test := Expr.mk (.binary .in_ lhs rhs) ⟨0,8⟩
  let .ok (_,st) := (Check.exprAt 32 test none).run start
    | throw <| IO.userError "bitvector membership did not check"
  let .error _ := (Check.exprAt 30 lhs (some .int)).run start
    | throw <| IO.userError "test requires an incompatible expected Int"
  let .ok (_,inner) := (Check.exprInnerAt 29 lhs (some .int)).run start
    | throw <| IO.userError "membership left operand failed its intrinsic visit"
  let cx := { emptyContext with st }
  unless BodyLimits.typed cx.toCx lhs.sp == some (.bv false 8) &&
      inner.tyAt.get? (0,0,1) == some (.bv false 8) &&
      st.resAt.get? (0,0,1) == some (.local_ "b") do
    throw <| IO.userError "membership lost its intrinsic operand recording"
  let .ok () := visit 24 cx 32 (.value test)
    | throw <| IO.userError "scanner rejected the intrinsic operand"
  let .ok (_,plain) := (Check.bind "b" .int).run emptyContext.st
    | throw <| IO.userError "failed to bind the integer"
  let .ok (_,post) := (Check.exprAt 32 test none).run plain
    | throw <| IO.userError "ordinary integer membership did not check"
  let .ok (_,checked) := (Check.exprAt 30 lhs (some .int)).run plain
    | throw <| IO.userError "ordinary integer operand failed its expected-type check"
  unless post.tyAt.get? (0,0,1) == some .int && checked.tyAt.get? (0,0,1) == some .int do
    throw <| IO.userError "lost integer operand recording"
  let .ok () := visit 24 { emptyContext with st := post } 32 (.value test)
    | throw <| IO.userError "scanner rejected ordinary integer membership"
  IO.println "Checked intrinsic bitvector recording under an Int probe"

#eval show IO Unit from do
  let name := fun text off =>
    let pos := Span.mk off (off+1)
    Expr.mk (.path ⟨[⟨text,off,off+1⟩],pos⟩) pos
  let x := name "x" 0
  let y := name "y" 5
  let check := fun (t u : Check.Ty) (op : BinaryOp) l want => do
    let .ok (_,a) := (Check.bind "x" t).run emptyContext.st
      | throw <| IO.userError "failed to bind x"
    let .ok (_,start) := (Check.bind "y" u).run a
      | throw <| IO.userError "failed to bind y"
    let root := Expr.mk (.binary op l y) ⟨0,6⟩
    let .ok (_,st) := (Check.exprAt 48 root want).run start
      | throw <| IO.userError "binary operands did not check"
    let cx := { emptyContext with st }
    unless BodyLimits.typed cx.toCx l.sp == some t && BodyLimits.typed cx.toCx y.sp == some u &&
        st.resAt.get? (0,5,6) == some (.local_ "y") do
      throw <| IO.userError "lost an operand type or the right resolution"
    let .ok () := visit 24 cx 32 (.value root)
      | throw <| IO.userError "binary operand scan failed"
    let broken := { cx with st := { st with resAt := st.resAt.erase (0,5,6) } }
    let .error ⟨.missingRecord,0,_,⟨5,6⟩,_⟩ := visit 24 broken 32 (.value root)
      | throw <| IO.userError "scanner lost the missing right operand"
    return (start,st)
  let (start,st) ← check (.option .int) (.option .nat) .eq x none
  let .ok (v,replay) := (Check.exprAt 44 y (some (.option .int))).run start
    | throw <| IO.userError "expected-type replay did not check"
  unless st.wantAt.get? (0,5,6) == none && v.ty == .option .int &&
      replay.wantAt.get? (0,5,6) == some (.option .int) do
    throw <| IO.userError "pairRhs must retain the intrinsic Option Nat without replaying expectedV"
  let _ ← check (.bv false 8) (.bv false 8) .eq (.mk (.int 0) ⟨0,1⟩) none
  let _ ← check (.seq .bool) (.seq .bool) .eq (.mk (.seq []) ⟨0,2⟩) none
  let _ ← check (.set .bool) (.set .bool) .union (.mk (.set []) ⟨0,2⟩) (some (.set .bool))
  IO.println "Checked intrinsic RHS, right-first inference and expected collection operands"

#eval show IO Unit from do
  let name := fun text off =>
    let pos := Span.mk off (off+1)
    Expr.mk (.path ⟨[⟨text,off,off+1⟩],pos⟩) pos
  let x := name "x" 0
  let y := name "y" 4
  let z := name "z" 8
  let check := fun (t : Check.Ty) (op : BinaryOp) want => do
    let .ok (_,a) := (Check.bind "x" t).run emptyContext.st
      | throw <| IO.userError "failed to bind x"
    let .ok (_,b) := (Check.bind "y" t).run a
      | throw <| IO.userError "failed to bind y"
    let .ok (_,start) := (Check.bind "z" t).run b
      | throw <| IO.userError "failed to bind z"
    let left := Expr.mk (.binary op x y) ⟨0,5⟩
    let root := Expr.mk (.binary op left z) ⟨0,9⟩
    let .ok (_,st) := (Check.exprAt 48 root want).run start
      | throw <| IO.userError "typed chain did not check"
    let cx := { emptyContext with st }
    unless BodyLimits.typed cx.toCx left.sp == none do
      throw <| IO.userError "the chain no longer skips the prefix recording"
    let .ok () := visit 24 cx 32 (.value root)
      | throw <| IO.userError "typed chain scan failed"
    for off in [4,8] do
      let span := Span.mk off (off+1)
      unless BodyLimits.typed cx.toCx span == some t do
        throw <| IO.userError "lost a typed chain operand"
      let broken := { cx with st := { st with resAt := st.resAt.erase (0,off,off+1) } }
      let .error ⟨.missingRecord,0,_,site,_⟩ := visit 24 broken 32 (.value root)
        | throw <| IO.userError "scanner missed a deleted chain resolution"
      unless site == span do
        throw <| IO.userError "scanner reported the wrong chain operand"
  check .int .sub none
  for op in [BinaryOp.add,.mul,.div,.rem] do
    check .int op none
    check (.bv false 8) op none
  for (op,t) in [(.union,Check.Ty.set .bool),(.intersect,.set .bool),(.concat,.seq .bool)] do
    check t op none
    check t op (some t)
  IO.println "Checked flattened typed and arithmetic chains and missing operand resolutions"

#eval show IO Unit from do
  let name := fun text off =>
    let pos := Span.mk off (off+1)
    Expr.mk (.path ⟨[⟨text,off,off+1⟩],pos⟩) pos
  let x := name "x" 0
  let check := fun (t u : Check.Ty) (r : Expr) (sites : List Nat) => do
    let .ok (_,a) := (Check.bind "x" t).run emptyContext.st
      | throw <| IO.userError "failed to bind the membership element"
    let .ok (_,start) := (Check.bind "y" u).run a
      | throw <| IO.userError "failed to bind the domain input"
    let root := Expr.mk (.binary .in_ x r) ⟨0,r.sp.hi⟩
    let .ok (_,st) := (Check.exprAt 48 root none).run start
      | throw <| IO.userError "membership operands did not check"
    let cx := { emptyContext with st }
    unless BodyLimits.typed cx.toCx x.sp == some t &&
        BodyLimits.typed cx.toCx r.sp == some (.set t) do
      throw <| IO.userError "membership lost its element or domain type"
    let .ok () := visit 24 cx 32 (.value root)
      | throw <| IO.userError "scanner rejected recorded membership"
    for off in 0 :: sites do
      let broken := { cx with st := { st with resAt := st.resAt.erase (0,off,off+1) } }
      let .error ⟨.missingRecord,0,_,pos,_⟩ := visit 24 broken 32 (.value root)
        | throw <| IO.userError "scanner missed a deleted membership resolution"
      unless pos == Span.mk off (off+1) do
        throw <| IO.userError "wrong missing membership site"
  check .int (.set .int) (name "y" 5) [5]
  check .int .int (.mk (.set []) ⟨5,7⟩) []
  check .int .int (.mk (.range (name "y" 5) (name "y" 8) true) ⟨5,9⟩) [5,8]
  check (.bv false 8) (.bv false 8) (.mk (.set [name "y" 6, name "y" 9]) ⟨5,11⟩) [6,9]
  IO.println "Checked membership through context, domain, range and bitvector set visits"

#eval show IO Unit from do
  let x := Expr.mk (.path ⟨[⟨"x",1,2⟩],⟨1,2⟩⟩) ⟨1,2⟩
  let check := fun (t : Check.Ty) (kind : ExprKind) => do
    let .ok (_,start) := (Check.bind "x" t).run emptyContext.st
      | throw <| IO.userError "failed to bind the operand"
    let root := Expr.mk kind ⟨0,4⟩
    let .ok (_,st) := (Check.exprAt 48 root none).run start
      | throw <| IO.userError "projection or unary operand did not check"
    let cx := { emptyContext with st }
    let .ok () := visit 24 cx 32 (.value root)
      | throw <| IO.userError "scanner rejected the recorded operand"
    let broken := { cx with st := { st with resAt := st.resAt.erase (0,1,2) } }
    let .error ⟨.missingRecord,0,_,⟨1,2⟩,_⟩ := visit 24 broken 32 (.value root)
      | throw <| IO.userError "scanner missed the operand resolution"
  check (.tuple [.int,.bool]) (.component x 0 ⟨3,4⟩)
  check .int (.unary .neg x)
  check .bool (.unary .not x)
  let arg := Expr.mk (.int 128) ⟨1,4⟩
  let root := Expr.mk (.unary .neg arg) ⟨0,4⟩
  let .ok (_,st) := (Check.exprAt 48 root (some (.bv true 8))).run emptyContext.st
    | throw <| IO.userError "the signed minimum did not check"
  let cx := { emptyContext with st }
  unless BodyLimits.typed cx.toCx arg.sp == none do
    throw <| IO.userError "the signed minimum no longer skips the positive operand"
  let .ok () := visit 24 cx 32 (.value root)
    | throw <| IO.userError "scanner demanded the skipped positive operand"
  IO.println "Checked projection and unary visits including the signed minimum"

#eval show IO Unit from do
  let name := fun text off =>
    let pos := Span.mk off (off+1)
    Expr.mk (.path ⟨[⟨text,off,off+1⟩],pos⟩) pos
  let .ok (_,start) := (Check.bind "x" .bool).run emptyContext.st
    | throw <| IO.userError "failed to bind the collection element"
  let check := fun (kind : ExprKind) (want : Option Check.Ty) (ty : Check.Ty)
      (sites : List Nat) => do
    let root := Expr.mk kind ⟨0,19⟩
    let .ok (v,st) := (Check.exprAt 64 root want).run start
      | throw <| IO.userError "collection elements did not check"
    unless v.ty == ty do throw <| IO.userError "unexpected inferred collection type"
    let cx := { emptyContext with st }
    let .ok () := visit 32 cx 64 (.value root)
      | throw <| IO.userError "scanner rejected recorded collection elements"
    for off in sites do
      let broken := { cx with st := { st with resAt := st.resAt.erase (0,off,off+1) } }
      let .error ⟨.missingRecord,0,_,pos,_⟩ := visit 32 broken 64 (.value root)
        | throw <| IO.userError "scanner missed a deleted collection resolution"
      unless pos == Span.mk off (off+1) do
        throw <| IO.userError "scanner lost the collection element's source span"
    return cx
  let empty := Expr.mk (.set []) ⟨1,3⟩
  let .error _ := (Check.exprAt 64 empty none).run start
    | throw <| IO.userError "the first element must need context"
  let items := [empty,Expr.mk (.set [name "x" 6]) ⟨5,8⟩,Expr.mk (.set [name "x" 12]) ⟨11,14⟩]
  for (kind,ty) in [(ExprKind.seq items,Check.Ty.seq (.set .bool)),(.set items,.set (.set .bool))] do
    for want in [none,some ty] do
      let cx ← check kind want ty [6,12]
      unless BodyLimits.typed cx.toCx empty.sp == some (.set .bool) do
        throw <| IO.userError "the empty first element lost its inferred type"
      let broken := { cx with st := { cx.st with tyAt := cx.st.tyAt.erase (0,1,3) } }
      let .error ⟨.missingRecord,0,_,⟨1,3⟩,_⟩ :=
          visit 32 broken 64 (.value (.mk kind ⟨0,19⟩))
        | throw <| IO.userError "scanner missed the deleted contextual type"
  let x := name "x"
  let pairs := [(x 1,x 5),(x 10,x 15)]
  for (kind,ty) in [(ExprKind.map pairs,Check.Ty.map .bool .bool),
      (.tuple [x 1,x 5,x 10,x 15],.tuple [.bool,.bool,.bool,.bool])] do
    for want in [none,some ty] do
      let _ ← check kind want ty [1,5,10,15]
  IO.println "Checked reordered set and sequence inference, tuple slots and both map columns"

#eval show IO Unit from do
  let x := fun off =>
    let pos := Span.mk off (off+1)
    Expr.mk (.path ⟨[⟨"x",off,off+1⟩],pos⟩) pos
  let .ok (_,start) := (Check.bind "x" .bool).run emptyContext.st
    | throw <| IO.userError "failed to bind conditional input"
  let first := Expr.mk (.set []) ⟨3,5⟩
  let .error _ := (Check.exprAt 64 first none).run start
    | throw <| IO.userError "the first branch must need context"
  let last := Expr.mk (.set [x 23]) ⟨22,25⟩
  let finalElse := Expr.mk (.block (.mk [] last ⟨20,27⟩)) ⟨19,28⟩
  let ty := Check.Ty.set .bool
  for seedThen in [true,false] do
    let yes := Expr.mk (.set (if seedThen then [x 13] else [])) ⟨12,15⟩
    let nested := Expr.mk (.if_ (x 9) (.mk [] yes ⟨11,16⟩) (some finalElse)) ⟨8,28⟩
    let root := Expr.mk (.if_ (x 1) (.mk [] first ⟨2,6⟩) (some nested)) ⟨0,28⟩
    for want in [none,some ty] do
      let .ok (v,st) := (Check.exprAt 64 root want).run start
        | throw <| IO.userError "conditional branches did not check"
      let cx := { emptyContext with st }
      unless v.ty == ty && BodyLimits.typed cx.toCx nested.sp == some ty &&
          BodyLimits.typed cx.toCx finalElse.sp == none &&
          BodyLimits.typed cx.toCx last.sp == some ty do
        throw <| IO.userError "expected a typed nested if and a peeled final block"
      let .ok () := visit 48 cx 96 (.value root)
        | throw <| IO.userError "scanner rejected a recorded conditional"
      for off in (if seedThen then [1,9,13,23] else [1,9,23]) do
        let broken := { cx with st := { st with resAt := st.resAt.erase (0,off,off+1) } }
        let .error ⟨.missingRecord,0,_,pos,_⟩ := visit 48 broken 96 (.value root)
          | throw <| IO.userError "scanner missed a deleted conditional resolution"
        unless pos == Span.mk off (off+1) do
          throw <| IO.userError "conditional resolution failure at the wrong span"
      for e in (if seedThen then [first] else [first,yes]) do
        let broken := { cx with st := { st with tyAt := st.tyAt.erase (0,e.sp.lo,e.sp.hi) } }
        let .error ⟨.missingRecord,0,_,pos,_⟩ := visit 48 broken 96 (.value root)
          | throw <| IO.userError "scanner missed a deleted branch type"
        unless pos == e.sp do throw <| IO.userError "branch type failure at the wrong span"
  IO.println "Checked conditional inference from a later branch and a peeled final block"

-- A final else block re-enters stepAt. Its guard and its inner
-- conditional have separate recordings under the same action owner.
#eval show IO Unit from do
  let x := fun off =>
    let pos := Span.mk off (off+1)
    Expr.mk (.path ⟨[⟨"x",off,off+1⟩],pos⟩) pos
  let .ok (_,start) := (Check.bind "x" .bool).run emptyContext.st
    | throw <| IO.userError "failed to bind action input"
  let inner := Expr.mk (.if_ (x 22) (.mk [] (x 25) ⟨24,27⟩) (some (x 30))) ⟨21,31⟩
  let body := Block.mk [.require (x 17) ⟨16,19⟩] inner ⟨15,32⟩
  let finalElse := Expr.mk (.block body) ⟨14,33⟩
  let nested := Expr.mk (.if_ (x 8) (.mk [] (x 11) ⟨10,13⟩) (some finalElse)) ⟨7,33⟩
  let root := Expr.mk (.if_ (x 1) (.mk [] (x 4) ⟨3,6⟩) (some nested)) ⟨0,33⟩
  let .ok ((),st) := (Check.stepAt 64 root .bool).run start
    | throw <| IO.userError "nested conditional action did not check"
  let cx := { emptyContext with st }
  let .ok () := visit 48 cx 96 (.action root)
    | throw <| IO.userError "scanner rejected a recorded action chain"
  for off in [1,4,8,11,17,22,25,30] do
    let broken := { cx with st := { st with resAt := st.resAt.erase (0,off,off+1) } }
    let .error ⟨.missingRecord,0,_,pos,_⟩ := visit 48 broken 96 (.action root)
      | throw <| IO.userError s!"missed a deleted action recording at {off}"
    unless pos == Span.mk off (off+1) do
      throw <| IO.userError s!"reported a different branch for deletion at {off}"
  IO.println "Checked action chains, final block guards and nested conditional tails"

#eval show IO Unit from do
  let read := fun name off =>
    Expr.mk (.path ⟨[⟨name,off,off+1⟩],⟨off,off+1⟩⟩) ⟨off,off+1⟩
  let .ok (_,start) := (Check.bind "b" .bool).run emptyContext.st
    | throw <| IO.userError "failed to bind the outer random input"
  let domain := Expr.mk (.set [read "b" 7]) ⟨6,9⟩
  let outcome := Block.mk [] (.mk (.binary .and (read "x" 14) (read "b" 19)) ⟨14,20⟩) ⟨12,21⟩
  let root := Expr.mk (.random ⟨"x",2,3⟩ domain outcome) ⟨0,22⟩
  let .ok ((),st) := (Check.stepAt 64 root .bool).run start
    | throw <| IO.userError "random action with scoped outcome did not check"
  let cx := { emptyContext with st }
  let .ok () := visit 48 cx 96 (.action root)
    | throw <| IO.userError "scanner rejected the recorded random action"
  for off in [7,14,19] do
    let broken := { cx with st := { st with resAt := st.resAt.erase (0,off,off+1) } }
    let .error ⟨.missingRecord,0,_,pos,_⟩ := visit 48 broken 96 (.action root)
      | throw <| IO.userError s!"missed a deleted random resolution at {off}"
    unless pos == Span.mk off (off+1) do
      throw <| IO.userError "scanner reported a different random child"
  IO.println "Checked random domain and outcome resolutions across the draw binding"

-- The second binder reads the first. Test both forms of choice body
-- and distinguish a missing binder recording from a domain child.
#eval show IO Unit from do
  let path := fun name off => _root_.Surface.Path.mk [⟨name,off,off+1⟩] ⟨off,off+1⟩
  let read := fun name off => Expr.mk (.path (path name off)) ⟨off,off+1⟩
  let binder := fun name prev off => Binder.mk
    (.mk (.path (path name off)) ⟨off,off+1⟩)
    (.in_ (.mk (.set [read prev (off+4)]) ⟨off+3,off+6⟩)) ⟨off,off+6⟩
  let .ok (_,start) := (Check.bind "b" .bool).run emptyContext.st
    | throw <| IO.userError "failed to bind the outer choice input"
  let bs := [binder "x" "b" 3, binder "y" "x" 10]
  for body in [AnyBody.arms [read "x" 19,read "y" 23],
      .block (.mk [.require (read "x" 19) ⟨18,21⟩] (read "y" 23) ⟨17,25⟩)] do
    let root := Expr.mk (.any bs body) ⟨0,26⟩
    let .ok ((),st) := (Check.stepAt 64 root .bool).run start
      | throw <| IO.userError "action choice with dependent binders did not check"
    let cx := { emptyContext with st }
    let .ok () := visit 48 cx 96 (.action root)
      | throw <| IO.userError "scanner rejected a recorded choice"
    for off in [7,14,19,23] do
      let broken := { cx with st := { st with resAt := st.resAt.erase (0,off,off+1) } }
      let .error ⟨.missingRecord,0,_,pos,_⟩ := visit 48 broken 96 (.action root)
        | throw <| IO.userError s!"missed deleted choice resolution at {off}"
      unless pos == Span.mk off (off+1) do
        throw <| IO.userError "choice failure reported at the wrong child"
    let missing := { cx with st := { st with patTy := st.patTy.erase (0,10,11) } }
    let .error ⟨.missingRecord,0,_,⟨10,11⟩,_⟩ := visit 48 missing 96 (.action root)
      | throw <| IO.userError "choice lost the second binder failure location"
  IO.println "Checked dependent action choices, both body forms and missing pattern slots"

/- A nested block shadows the input after reading it on the RHS. The
last two reads are below the block tail, beyond both bindings. -/
#eval show IO Unit from do
  let path := fun name off =>
    _root_.Surface.Path.mk [⟨name,off,off+1⟩] ⟨off,off+1⟩
  let read := fun name off => Expr.mk (.path (path name off)) ⟨off,off+1⟩
  let bind := fun name off => Pattern.mk (.path (path name off)) ⟨off,off+1⟩
  let .ok (_,start) := (Check.bind "x" .bool).run emptyContext.st
    | throw <| IO.userError "failed to bind nested block input"
  let boolTy := TypeExpr.mk (.path ⟨[⟨"Bool",9,13⟩],⟨9,13⟩⟩ []) ⟨9,13⟩
  let outer := Stmt.let_ (bind "y" 6) (some boolTy) (read "x" 16) ⟨2,18⟩
  let pair := Expr.mk (.tuple [read "y" 34,read "x" 37]) ⟨33,39⟩
  let pat := Pattern.mk (.tuple [bind "x" 25,bind "z" 28]) ⟨24,30⟩
  let inner := Stmt.let_ pat none pair ⟨20,40⟩
  let tail := Expr.mk (.binary .and (read "x" 41) (read "z" 46)) ⟨41,47⟩
  let body := Expr.mk (.block (.mk [inner] tail ⟨19,49⟩)) ⟨19,49⟩
  let root := Expr.mk (.block (.mk [outer] body ⟨0,51⟩)) ⟨0,51⟩
  for want in [none,some Check.Ty.bool] do
    let .ok (v,st) := (Check.exprAt 64 root want).run start
      | throw <| IO.userError "nested value block failed to check"
    let cx := { emptyContext with st }
    unless v.ty == .bool do throw <| IO.userError "nested block returned the wrong type"
    for name in ["y","z"] do
      let .ok (none,_) := (Check.lookup name).run st
        | throw <| IO.userError "nested block leaked a binding"
    let .ok () := visit 48 cx 96 (.value root)
      | throw <| IO.userError "scanner rejected recorded let inputs or block tail"
    for off in [16,34,37,41,46] do
      let broken := { cx with st := { st with resAt := st.resAt.erase (0,off,off+1) } }
      let .error ⟨.missingRecord,0,_,pos,_⟩ := visit 48 broken 96 (.value root)
        | throw <| IO.userError "scanner missed a deleted nested resolution"
      unless pos == Span.mk off (off+1) do
        throw <| IO.userError "nested resolution failure at the wrong span"
    let broken := { cx with st := { st with tyAt := st.tyAt.erase (0,33,39) } }
    let .error ⟨.missingRecord,0,_,⟨33,39⟩,_⟩ := visit 48 broken 96 (.value root)
      | throw <| IO.userError "tuple unpacking missed the deleted input type"
  IO.println "Checked nested block inputs, tuple unpacking and tail reads across shadowing"

-- Check the field or method access itself. A scanner sentinel in the derived body
-- distinguishes arrival at the callee from a failure at its receiver.
#eval show IO Unit from do
  let input := Expr.mk (.path ⟨[⟨"r",0,1⟩],⟨0,1⟩⟩) ⟨0,1⟩
  let key := "R::extra"
  let bad := Expr.mk (.try_ (.mk (.bool true) ⟨50,54⟩)) ⟨50,55⟩
  let fn : FnItem := ⟨false,.fn,⟨"extra",26,31⟩,some ⟨.move,32,36⟩,[],
    .mk (.path ⟨[⟨"Bool",40,44⟩],⟨40,44⟩⟩ []) ⟨40,44⟩,
    .mk [] bad ⟨48,56⟩,⟨23,56⟩,[]⟩
  let start := emptyContext.st
  let st := { start with
    types := #[⟨"R",.struct [⟨"flag",.bool⟩]⟩]
    derived := [(0,"extra",key,.bool)]
    fnDefs := start.fnDefs.insert key (fn,0)
    callables := start.callables.insert key (.fn [.def_ 0] .bool) }
  let .ok (_,bound) := (Check.bind "r" (.def_ 0)).run st
    | throw <| IO.userError "failed to bind the field receiver"
  for (name,method) in [("flag",false),("extra",false),("extra",true)] do
    let ident := Ident.mk name ⟨2,2+name.length⟩
    let access := if method then ExprKind.method input ident [] else ExprKind.field input ident
    let root := Expr.mk access ⟨0,2+name.length+(if method then 2 else 0)⟩
    let .ok (v,recorded) := (Check.exprAt 40 root none).run bound
      | throw <| IO.userError s!"failed to check access {name}"
    unless v.ty == .bool do throw <| IO.userError "unexpected access type"
    for stack in [[],["caller",key]] do
      let cx := { emptyContext with st := recorded, key := "caller", stack }
      let erased := {cx with st := {recorded with resAt := recorded.resAt.erase (0,0,1)}}
      let .error ⟨.missingRecord,0,"caller",⟨0,1⟩,_⟩ := visit 32 erased 64 (.value root)
        | throw <| IO.userError s!"missed receiver deletion for {name}"
      if name == "flag" then
        let .ok () := visit 32 cx 64 (.value root)
          | throw <| IO.userError "direct field failed after receiver check"
      else
        let .error ⟨.limit .resultTry,0,"R::extra",⟨50,55⟩,_⟩ := visit 32 cx 64 (.value root)
          | throw <| IO.userError "derived access failed to enter its body"
  IO.println "Checked direct and derived field receiver recordings through recursive dispatch"

-- Change only the name resolution between the action probe and value visit.
-- Ordinary writes replace the old value, instance writes retain it. Both must report the clash.
private def replayRead (probed : Check.St) (root : Expr) (name : String) (pos : Span) : IO Unit := do
  let cx : Check.St → BodyLimits.ScanCx := fun st => {emptyContext with st, key := "caller"}
  let some (.local_ found) := BodyLimits.resolved (cx probed) pos
    | throw <| IO.userError "probe skipped the path resolution"
  unless found == name do throw <| IO.userError "probe recorded the wrong local"
  let specialized := probed.inMono || probed.synthetic
  let stale := if specialized then
      {probed with monoRes := probed.monoRes.insert ("caller",0,pos.lo,pos.hi) (.local_ "old")}
    else {probed with resAt := probed.resAt.insert (0,pos.lo,pos.hi) (.local_ "old")}
  let .ok (_,again) := (Check.exprAt 46 root none).run stale
    | throw <| IO.userError "stale resolution stopped the second visit before the scan"
  let some (.local_ winner) := BodyLimits.resolved (cx again) pos
    | throw <| IO.userError "replay lost its local"
  unless winner == (if specialized then "old" else name) do
    throw <| IO.userError "replay selected the wrong resolution table"
  let .error ⟨.limit .siteConflict,0,"caller",sp,_⟩ := visit 32 (cx again) 64 (.value root)
    | throw <| IO.userError "scanner missed the resolution conflict"
  unless sp == pos do throw <| IO.userError "scanner blamed a different name span"

-- An action let checks r.rows[i].len() twice up to the method name.
-- Exercise direct and derived collections and a non-integer key.
#eval show IO Unit from do
  let key := "R::more"
  let result := Check.Ty.seq (.seq .int)
  let seq := fun i (a : TypeExpr) => TypeExpr.mk
    (.path ⟨[⟨"Seq",i,i+3⟩],⟨i,i+3⟩⟩ [a]) ⟨i,a.sp.hi+1⟩
  let int := TypeExpr.mk (.path ⟨[⟨"Int",48,51⟩],⟨48,51⟩⟩ []) ⟨48,51⟩
  let value := Expr.mk (.seq [.mk (.seq [.mk (.int 1) ⟨58,59⟩]) ⟨57,60⟩]) ⟨56,61⟩
  let fn : FnItem := ⟨false,.fn,⟨"more",26,30⟩,some ⟨.move,31,35⟩,[],
    seq 40 (seq 44 int),.mk [] value ⟨54,63⟩,⟨23,63⟩,[]⟩
  let start := emptyContext.st
  let st := {start with
    types := #[⟨"R",.struct [⟨"rows",result⟩,⟨"keys",.map .bool (.seq .int)⟩]⟩]
    derived := [(0,"more",key,result)]
    fnDefs := start.fnDefs.insert key (fn,0)
    callables := start.callables.insert key (.fn [.def_ 0] result) }
  let .ok (_,ready) := (Check.exprAt 40 value (some result)).run {st with within := some key}
    | throw <| IO.userError "derived sequence did not check"
  let read := fun name off =>
    let sp := Span.mk off (off+1)
    Expr.mk (.path ⟨[⟨name,off,off+1⟩],sp⟩) sp
  let cx : Check.St → BodyLimits.ScanCx := fun st => {emptyContext with st, key := "caller"}
  for name in ["rows","more","keys"] do
    let dest := if name == "keys" then Check.Ty.bool else .int
    let .ok (_,bound) := (do Check.bind "r" (.def_ 0); Check.bind "i" dest).run ready
      | throw <| IO.userError "binding the receiver and key failed"
    let field := Expr.mk (.field (read "r" 0) ⟨name,2,6⟩) ⟨0,6⟩
    let indexed := Expr.mk (.index field (read "i" 7)) ⟨0,9⟩
    let root := Expr.mk (.method indexed ⟨"len",10,13⟩ []) ⟨0,15⟩
    let pat := Pattern.mk (.path ⟨[⟨"n",16,17⟩],⟨16,17⟩⟩) ⟨16,17⟩
    let body := Block.mk [.let_ pat none root ⟨0,17⟩] (read "n" 19) ⟨0,20⟩
    for (inMono,synthetic) in [(false,false),(true,false),(false,true)] do
      let initial := {bound with within := some "caller", inMono, synthetic}
      let .ok (none,probed) := (Check.actionCallAt 46 root).run initial
        | throw <| IO.userError s!"expected a negative probe on {name}"
      let .ok ((),done) := (Check.stepBlockAt 48 body .int).run initial
        | throw <| IO.userError s!"indexed action let failed on {name}"
      for state in [probed,done] do
        unless BodyLimits.typed (cx state) ⟨7,8⟩ == some dest &&
            BodyLimits.typed (cx state) indexed.sp == some (.seq .int) do
          throw <| IO.userError s!"lost the key or indexed result on {name}"
      let scan := fun st => visit 32 (cx st) 64 (.block true body)
      let .ok () := scan done
        | throw <| IO.userError s!"indexed receiver failed to scan on {name}"
      replayRead probed root "r" ⟨0,1⟩
      replayRead probed root "i" ⟨7,8⟩
      if name == "more" then
        let broken := {done with fnDefs := done.fnDefs.erase key}
        let .error ⟨.missingRecord,0,"caller",⟨2,6⟩,_⟩ := scan broken
          | throw <| IO.userError "indexed receiver skipped the derived field call"
        let inside := {done with monoClash := done.monoClash.insert (key,0,56,61)}
        let .error ⟨.limit .siteConflict,0,"R::more",⟨56,61⟩,_⟩ := scan inside
          | throw <| IO.userError "indexed receiver skipped the derived body or used the caller key"
  IO.println "Checked repeated direct and derived fields with sequence and Boolean map indices"

-- A method receiver can contain a projected map key. An i8 minimum
-- is immediate, but a suffixed bitvector still visits its operand.
#eval show IO Unit from do
  let read := fun name off =>
    let sp := Span.mk off (off+1)
    Expr.mk (.path ⟨[⟨name,off,off+1⟩],sp⟩) sp
  let part := fun i => Expr.mk (.component (read "p" 3) i ⟨5,6⟩) ⟨3,6⟩
  let byte := Expr.mk (.bitVec "1u8") ⟨3,6⟩
  let examples := [(Check.Ty.int, UnaryOp.neg, part 0), (.bool,.not,part 1),
    (.bv true 8,.neg,.mk (.int 128) ⟨3,6⟩), (.bv false 8,.neg,byte), (.bv false 8,.not,byte)]
  let cx : Check.St → BodyLimits.ScanCx := fun st => {emptyContext with st, key := "caller"}
  for (dest,op,arg) in examples do
    let .ok (_,bound) := (do
      Check.bind "p" (.tuple [.int,.bool])
      Check.bind "m" (.map dest (.seq .int))).run emptyContext.st
      | throw <| IO.userError "binding the tuple and map failed"
    let key := Expr.mk (.unary op arg) ⟨2,6⟩
    let indexed := Expr.mk (.index (read "m" 0) key) ⟨0,7⟩
    let root := Expr.mk (.method indexed ⟨"len",8,11⟩ []) ⟨0,13⟩
    for (inMono,synthetic) in [(false,false),(true,false),(false,true)] do
      let initial := {bound with within := some "caller", inMono, synthetic}
      let .ok (none,probed) := (Check.actionCallAt 46 root).run initial
        | throw <| IO.userError "unary key did not take the negative probe"
      let .ok (_,done) := (Check.exprAt 46 root none).run probed
        | throw <| IO.userError "unary key failed during the second receiver visit"
      let skipped := arg.k matches .int _
      for state in [probed,done] do
        unless BodyLimits.typed (cx state) key.sp == some dest &&
            BodyLimits.typed (cx state) arg.sp == (if skipped then none else some dest) do
          throw <| IO.userError "unexpected recording for the unary key or operand"
      let scan := fun st => visit 32 (cx st) 64 (.value root)
      let marked := {done with monoClash := done.monoClash.insert ("caller",0,3,6)}
      if op == .not && Check.isBv dest then
        for st in [done,marked] do
          let .error ⟨.limit .bitNot,0,"caller",⟨2,6⟩,_⟩ := scan st
            | throw <| IO.userError "bitvector inversion should stop before the conflicting operand"
        continue
      let .ok () := scan done
        | throw <| IO.userError "recorded unary key was refused"
      if let .component .. := arg.k then
        replayRead probed root "p" ⟨3,4⟩
      if skipped then
        let .ok () := scan marked
          | throw <| IO.userError "the signed minimum visited the skipped magnitude"
        let .error ⟨.limit .siteConflict,0,"caller",⟨2,6⟩,_⟩ :=
            scan {marked with monoClash := marked.monoClash.insert ("caller",0,2,6)}
          | throw <| IO.userError "the signed minimum skipped the unary expression itself"
      else
        let .error ⟨.limit .siteConflict,0,"caller",⟨3,6⟩,_⟩ := scan marked
          | throw <| IO.userError "unary replay skipped a required operand"
  IO.println "Checked repeated tuple projections, unary keys and skipped signed magnitudes"

-- Each access is the intrinsic right operand of a comparison. Its
-- child still has a full check, including the map's Boolean index.
#eval show IO Unit from do
  let st := {emptyContext.st with types := #[⟨"R",.struct [⟨"x",.int⟩]⟩]}
  let .ok (_,bound) := (do
    Check.bind "m" (.map .bool (.seq .int))
    Check.bind "a" .int
    Check.bind "r" (.def_ 0)
    Check.bind "t" (.tuple [.int,.bool])
    Check.bind "b" (.map .bool .int)
    Check.bind "i" .bool
    Check.bind "x" .int).run st
    | throw <| IO.userError "could not bind access operands"
  let read := fun name off =>
    let sp := Span.mk off (off+1)
    Expr.mk (.path ⟨[⟨name,off,off+1⟩],sp⟩) sp
  let cases := [("r",ExprKind.field (read "r" 7) ⟨"x",9,10⟩),
    ("t",.component (read "t" 7) 0 ⟨9,10⟩),("b",.index (read "b" 7) (read "i" 9)),
    ("x",.unary .neg (read "x" 7))]
  for (name,kind) in cases do
    let rhs := Expr.mk kind ⟨6,11⟩
    let eq := Expr.mk (.binary .eq (read "a" 2) rhs) ⟨2,11⟩
    let recv := Expr.mk (.index (read "m" 0) eq) ⟨0,12⟩
    let root := Expr.mk (.method recv ⟨"len",13,16⟩ []) ⟨0,18⟩
    for (inMono,synthetic) in [(false,false),(true,false),(false,true)] do
      let initial := {bound with within := some "caller", inMono, synthetic}
      let .ok (none,probed) := (Check.actionCallAt 46 root).run initial
        | throw <| IO.userError s!"negative action probe failed on {name}"
      let .ok (_,done) := (Check.exprAt 46 root none).run probed
        | throw <| IO.userError s!"intrinsic access failed on {name}"
      let cx := {emptyContext with st := done, key := "caller"}
      let .ok () := visit 32 cx 64 (.value root)
        | throw <| IO.userError s!"intrinsic access did not scan on {name}"
      replayRead probed root name ⟨7,8⟩
      if name == "b" then replayRead probed root "i" ⟨9,10⟩
  IO.println "Checked intrinsic field, index, tuple and unary operands through both receiver visits"

-- Infer a sequence receiver from a later then-block or a peeled else.
-- Also visit the same let sequence as a standalone block expression.
#eval show IO Unit from do
  let path := fun name off => _root_.Surface.Path.mk [⟨name,off,off+1⟩] ⟨off,off+1⟩
  let read := fun name off => Expr.mk (.path (path name off)) ⟨off,off+1⟩
  let bind := fun name off => Pattern.mk (.path (path name off)) ⟨off,off+1⟩
  let .ok (_,bound) := (Check.bind "x" .bool).run emptyContext.st
    | throw <| IO.userError "failed to bind the repeated branch input"
  let ann := TypeExpr.mk (.path ⟨[⟨"Bool",20,24⟩],⟨20,24⟩⟩ []) ⟨20,24⟩
  let outer := Stmt.let_ (bind "y" 17) (some ann) (read "x" 27) ⟨13,29⟩
  let pair := Expr.mk (.tuple [read "y" 43,read "x" 46]) ⟨42,48⟩
  let pat := Pattern.mk (.tuple [bind "x" 35,bind "z" 38]) ⟨34,40⟩
  let inner := Stmt.let_ pat none pair ⟨30,49⟩
  let first := Expr.mk (.seq []) ⟨3,5⟩
  let last := Expr.mk (.seq [read "x" 64]) ⟨63,66⟩
  let finalElse := Expr.mk (.block (.mk [] last ⟨61,68⟩)) ⟨60,69⟩
  for (branch,seedThen) in [(false,true),(true,true),(true,false)] do
    let tail := Expr.mk (.seq (if seedThen then [read "x" 51,read "z" 54] else [])) ⟨50,56⟩
    let body := Block.mk [outer,inner] tail ⟨12,58⟩
    let nested := Expr.mk (.if_ (read "x" 10) body (some finalElse)) ⟨9,69⟩
    let recv := if branch then
        Expr.mk (.if_ (read "x" 1) (.mk [] first ⟨2,6⟩) (some nested)) ⟨0,69⟩
      else Expr.mk (.block body) ⟨11,59⟩
    let root := Expr.mk (.method recv ⟨"len",70,73⟩ []) ⟨0,75⟩
    for (inMono,synthetic) in [(false,false),(true,false),(false,true)] do
      let initial := {bound with within := some "caller", inMono, synthetic}
      let .ok (none,probed) := (Check.actionCallAt 46 root).run initial
        | throw <| IO.userError "expected a negative probe through the value block"
      let .ok (_,done) := (Check.exprAt 46 root none).run probed
        | throw <| IO.userError "repeated branch check failed"
      let cx := fun st => {emptyContext with st, key := "caller"}
      let scan := fun st => visit 32 (cx st) 64 (.value root)
      let .ok () := scan done | throw <| IO.userError "repeated branch scan failed"
      for st in [probed,done] do
        unless BodyLimits.typed (cx st) pair.sp == some (.tuple [.bool,.bool]) &&
            BodyLimits.typed (cx st) tail.sp == some (.seq .bool) do
          throw <| IO.userError "scope changes lost the unpack input or inferred branch type"
        if branch then
          unless BodyLimits.typed (cx st) nested.sp == some (.seq .bool) &&
              (BodyLimits.typed (cx st) finalElse.sp).isNone &&
              BodyLimits.typed (cx st) last.sp == some (.seq .bool) do
            throw <| IO.userError "nested if stamp or peeled tail did not survive"
      for (name,off) in [("x",27),("y",43),("x",46)] ++
          (if branch then [("x",1),("x",10),("x",64)] else []) ++
          (if seedThen then [("x",51),("z",54)] else []) do
        replayRead probed root name ⟨off,off+1⟩
      let missing := {done with
        tyAt := done.tyAt.erase (0,42,48)
        monoTy := done.monoTy.erase ("caller",0,42,48)}
      let .error ⟨.missingRecord,0,"caller",⟨42,48⟩,_⟩ := scan missing
        | throw <| IO.userError "unpacking ignored a missing pair type"
      let conflict := {missing with monoClash := missing.monoClash.insert ("caller",0,42,48)}
      let .error ⟨.limit .siteConflict,0,"caller",⟨42,48⟩,_⟩ := scan conflict
        | throw <| IO.userError "unpack lookup ran before the conflicting RHS"
  IO.println "Checked repeated conditional inference, peeled tails and conflicts before unpacking"

-- A direct receiver infers from the binding arm. A map key instead
-- supplies the type before either arm. The source order stays fixed.
#eval show IO Unit from do
  let path := fun name off => _root_.Surface.Path.mk [⟨name,off,off+1⟩] ⟨off,off+1⟩
  let read := fun name off => Expr.mk (.path (path name off)) ⟨off,off+1⟩
  let .ok (_,bound) := (do
    Check.bind "x" .bool
    Check.bind "m" (.map (.seq .bool) (.seq .int))).run emptyContext.st
    | throw <| IO.userError "failed to bind the match input and map"
  let empty := Arm.mk (.mk (.bool false) ⟨12,17⟩) (.mk (.seq []) ⟨21,23⟩) ⟨12,23⟩
  let seed := Arm.mk (.mk (.path (path "y" 25)) ⟨25,26⟩)
    (.mk (.seq [read "y" 31,read "x" 34]) ⟨30,36⟩) ⟨25,36⟩
  let choice := Expr.mk (.match_ (read "x" 8) [empty,seed]) ⟨2,38⟩
  let .ok (some 1,_) := ((List.range 2).findM?
      (ValueArms.infer (ValueArms.plain [empty,seed]))).run bound
    | throw <| IO.userError "the repeated match no longer needs its second arm for inference"
  for recv in [choice,Expr.mk (.index (read "m" 0) choice) ⟨0,39⟩] do
    let root := Expr.mk (.method recv ⟨"len",40,43⟩ []) ⟨0,45⟩
    for (inMono,synthetic) in [(false,false),(true,false),(false,true)] do
      let initial := {bound with within := some "caller", inMono, synthetic}
      let .ok (none,probed) := (Check.actionCallAt 46 root).run initial
        | throw <| IO.userError "negative action probe failed on a match receiver"
      let .ok (_,done) := (Check.exprAt 46 root none).run probed
        | throw <| IO.userError "second visit to the match receiver failed"
      let cx := fun st => {emptyContext with st, key := "caller"}
      let scan := fun st => visit 32 (cx st) 64 (.value root)
      let .ok () := scan done | throw <| IO.userError "repeated match failed to scan"
      for st in [probed,done] do
        let .ok (none,_) := (Check.lookup "y").run st
          | throw <| IO.userError "match binding escaped its arm"
        unless BodyLimits.typed (cx st) ⟨8,9⟩ == some .bool &&
            BodyLimits.typed (cx st) ⟨21,23⟩ == some (.seq .bool) &&
            BodyLimits.typed (cx st) ⟨30,36⟩ == some (.seq .bool) do
          throw <| IO.userError "a match visit lost its scrutinee or an arm type"
      for (name,off) in [("x",8),("y",31),("x",34)] do
        replayRead probed root name ⟨off,off+1⟩
      let missing := {done with
        tyAt := done.tyAt.erase (0,8,9)
        monoTy := done.monoTy.erase ("caller",0,8,9)}
      let .error ⟨.missingRecord,0,"caller",⟨8,9⟩,_⟩ := scan missing
        | throw <| IO.userError "match ignored its missing scrutinee type"
      let clash := {missing with monoClash := missing.monoClash.insert ("caller",0,8,9)}
      let .error ⟨.limit .siteConflict,0,"caller",⟨8,9⟩,_⟩ := scan clash
        | throw <| IO.userError "match consulted the type before scanning the scrutinee"
  IO.println "Checked repeated match scrutinees, scoped arm seeds and conflicts before type lookup"

-- Drive both visits through a negative action probe. A map index supplies
-- an expected type, while a direct collection receiver has none.
#eval show IO Unit from do
  let read := fun name off =>
    let sp := Span.mk off (off+1)
    Expr.mk (.path ⟨[⟨name,off,off+1⟩],sp⟩) sp
  let x := read "x" 2
  let y := read "y" 6
  let z := read "z" 10
  let cx : Check.St → BodyLimits.ScanCx := fun st => {emptyContext with st, key := "caller"}
  let check := fun (t u : Check.Ty) (op : BinaryOp) (lhs : Expr) (chain : Bool)
      (dest : Option Check.Ty) => do
    let .ok (_,bound) := (do
      Check.bind "x" t
      Check.bind "y" u
      Check.bind "z" t
      Check.bind "m" (.map (dest.getD .bool) (.seq .int))).run emptyContext.st
      | throw <| IO.userError "binding the binary operands and map failed"
    let pair := Expr.mk (.binary op lhs y) ⟨2,7⟩
    let expr := if chain then Expr.mk (.binary op pair z) ⟨2,11⟩ else pair
    let recv := if dest.isSome then Expr.mk (.index (read "m" 0) expr) ⟨0,12⟩ else expr
    let root := Expr.mk (.method recv ⟨"len",13,16⟩ []) ⟨0,18⟩
    for (inMono,synthetic) in [(false,false),(true,false),(false,true)] do
      let initial := {bound with within := some "caller", inMono, synthetic}
      let .ok (none,probed) := (Check.actionCallAt 46 root).run initial
        | throw <| IO.userError s!"negative probe failed for {repr op}"
      let .ok (_,done) := (Check.exprAt 46 root none).run probed
        | throw <| IO.userError s!"receiver replay failed for {repr op}"
      for state in [probed,done] do
        unless BodyLimits.typed (cx state) lhs.sp == some t &&
            BodyLimits.typed (cx state) y.sp == some u do
          throw <| IO.userError s!"lost an operand recording for {repr op}"
        if chain then
          let middle := if op == .implies then some Check.Ty.bool else none
          unless BodyLimits.typed (cx state) pair.sp == middle &&
              BodyLimits.typed (cx state) z.sp == some t do
            throw <| IO.userError s!"wrong prefix or final operand recording for {repr op}"
        if u == .option .nat then
          unless ((cx state).toCx.wantAtRec 0 y.sp).isNone do
            throw <| IO.userError "intrinsic Option Nat was coerced during receiver checking"
      let .ok () := visit 48 (cx done) 96 (.value root)
        | throw <| IO.userError s!"scan failed after both visits for {repr op}"
      if let .path .. := lhs.k then replayRead probed root "x" x.sp
      replayRead probed root "y" y.sp
      if chain then replayRead probed root "z" z.sp
  for op in [BinaryOp.and,.or,.implies] do check .bool .bool op x true (some .bool)
  for op in [BinaryOp.add,.mul,.div,.rem,.sub] do
    check .int .int op x true (some .int)
    check (.bv false 8) (.bv false 8) op x true (some (.bv false 8))
  for (op,t) in [(.union,Check.Ty.set .bool),(.intersect,.set .bool),(.concat,.seq .bool)] do
    check t t op x true none
    check t t op x true (some t)
  check (.option .int) (.option .nat) .eq x false (some .bool)
  check (.bv false 8) (.bv false 8) .eq (.mk (.int 0) ⟨2,3⟩) false (some .bool)
  check (.seq .bool) (.seq .bool) .eq (.mk (.seq []) ⟨2,4⟩) false (some .bool)
  IO.println "Checked repeated binary inference, intrinsic operands and flattened left chains"

-- Check the same membership key twice. Even when the domain was
-- inferred first, scanning must report the element before the domain.
#eval show IO Unit from do
  let read := fun name off =>
    let sp := Span.mk off (off+1)
    Expr.mk (.path ⟨[⟨name,off,off+1⟩],sp⟩) sp
  let x := read "x" 2
  let y := read "y" 8
  let z := read "z" 12
  let cx : Check.St → BodyLimits.ScanCx := fun st => {emptyContext with st, key := "caller"}
  let check := fun (t u : Check.Ty) (domain : Expr) (items : List Expr) => do
    let .ok (_,bound) := (do
      Check.bind "m" (.map .bool (.seq .int))
      Check.bind "x" t
      Check.bind "y" u
      Check.bind "z" u).run emptyContext.st
      | throw <| IO.userError "binding the membership inputs failed"
    let key := Expr.mk (.binary .in_ x domain) ⟨2,domain.sp.hi⟩
    let recv := Expr.mk (.index (read "m" 0) key) ⟨0,15⟩
    let root := Expr.mk (.method recv ⟨"len",16,19⟩ []) ⟨0,21⟩
    for (inMono,synthetic) in [(false,false),(true,false),(false,true)] do
      let initial := {bound with within := some "caller", inMono, synthetic}
      let .ok (none,probed) := (Check.actionCallAt 46 root).run initial
        | throw <| IO.userError "membership did not take the negative probe"
      let .ok (_,done) := (Check.exprAt 46 root none).run probed
        | throw <| IO.userError "membership did not check on replay"
      for st in [probed,done] do
        unless BodyLimits.typed (cx st) x.sp == some t &&
            BodyLimits.typed (cx st) domain.sp == some (.set t) &&
            BodyLimits.typed (cx st) key.sp == some .bool do
          throw <| IO.userError "membership lost the element, domain or result recording"
        for item in items do
          unless BodyLimits.typed (cx st) item.sp == some t do
            throw <| IO.userError "membership lost a range endpoint or set entry"
      let scan := fun st => visit 32 (cx st) 64 (.value root)
      let .ok () := scan done | throw <| IO.userError "recorded membership was refused"
      replayRead probed root "x" x.sp
      for e in domain :: items do
        if let .path p := e.k then replayRead probed root (Check.pathText p) e.sp
      let mark := fun (st : Check.St) (e : Expr) =>
        {st with monoClash := st.monoClash.insert ("caller",0,e.sp.lo,e.sp.hi)}
      let expect := fun st (pos : Span) => do
        let .error ⟨.limit .siteConflict,0,"caller",actual,_⟩ := scan st
          | throw <| IO.userError s!"membership missed conflict at {pos.lo}"
        unless actual == pos do throw <| IO.userError "membership reported conflicts out of order"
      let wrapper := mark done domain
      if let .range .. := domain.k then
        let .ok () := scan wrapper | throw <| IO.userError "membership scanned the range wrapper"
      else
        expect wrapper domain.sp
      for item in items do expect (mark done item) item.sp
      let all := items.foldl mark done
      if let first :: _ := items then expect all first.sp
      expect (mark (mark all domain) x) x.sp
  for t in [Check.Ty.int,.bv false 8] do
    check t (.set t) y []
    check t t (.mk (.set []) ⟨7,9⟩) []
    let ints := [Expr.mk (.int 3) y.sp,Expr.mk (.int 7) z.sp]
    check t t (.mk (.set ints) ⟨7,14⟩) ints
    check t t (.mk (.set [y,z]) ⟨7,14⟩) [y,z]
  -- The later path supplies the empty set's type. Scanning still starts at the empty set.
  let nested := [Expr.mk (.set []) ⟨8,10⟩,z]
  check (.set .bool) (.set .bool) (.mk (.set nested) ⟨7,14⟩) nested
  for closed in [false,true] do
    check .int .int (.mk (.range y z closed) ⟨8,13⟩) [y,z]
  IO.println "Checked repeated membership probes, range endpoints and bitvector set entries"

-- Check inferred literals, expected map keys and the intrinsic RHS of
-- equality. All three must visit every key and value on both passes.
#eval show IO Unit from do
  let read := fun name off =>
    let sp := Span.mk off (off+1)
    Expr.mk (.path ⟨[⟨name,off,off+1⟩],sp⟩) sp
  let key := read "k" 3
  let value := read "v" 7
  let key' := read "k" 11
  let value' := read "v" 15
  let empty := Expr.mk (.set []) ⟨3,5⟩
  let seed := read "s" 8
  let tail := read "s" 12
  let cx : Check.St → BodyLimits.ScanCx := fun st => {emptyContext with st, key := "caller"}
  let direct := fun (lit : Expr) =>
    if let .tuple _ := lit.k then Expr.mk (.component lit 1 ⟨18,19⟩) ⟨2,19⟩ else lit
  let index := fun lit => Expr.mk (.index (read "m" 0) lit) ⟨0,18⟩
  let equal := fun lit =>
    let eq := Expr.mk (.binary .eq (read "a" 1) lit) ⟨1,17⟩
    Expr.mk (.index (read "b" 0) eq) ⟨0,18⟩
  let check := fun (kind : ExprKind) (ty : Check.Ty) (items : List (Expr × Check.Ty))
      (receiver : Expr → Expr) => do
    let .ok (_,bound) := (do
      Check.bind "k" .bool
      Check.bind "v" (.seq .int)
      Check.bind "s" (.set .bool)
      Check.bind "a" ty
      Check.bind "b" (.map .bool (.seq .int))
      Check.bind "m" (.map ty (.seq .int))).run emptyContext.st
      | throw <| IO.userError "binding the collection inputs failed"
    let lit := Expr.mk kind ⟨2,17⟩
    let root := Expr.mk (.method (receiver lit) ⟨"len",20,23⟩ []) ⟨0,25⟩
    for (inMono,synthetic) in [(false,false),(true,false),(false,true)] do
      let initial := {bound with within := some "caller", inMono, synthetic}
      let .ok (none,probed) := (Check.actionCallAt 46 root).run initial
        | throw <| IO.userError "collection did not take the negative action probe"
      let .ok (_,done) := (Check.exprAt 46 root none).run probed
        | throw <| IO.userError "collection failed on the second visit"
      let scan := fun st => visit 32 (cx st) 64 (.value root)
      let .ok () := scan done | throw <| IO.userError "recorded collection was refused"
      let mark := fun (st : Check.St) (sp : Span) =>
        {st with monoClash := st.monoClash.insert ("caller",0,sp.lo,sp.hi)}
      let mut later := done
      for (e,t) in ((lit,ty) :: items).reverse do
        for st in [probed,done] do
          unless BodyLimits.typed (cx st) e.sp == some t do
            throw <| IO.userError s!"wrong collection recording at {e.sp.lo}"
        if let .path p := e.k then replayRead probed root (Check.pathText p) e.sp
        if (e.k matches .set []) || (e.k matches .seq []) then
          let lost := {done with
            monoTy := done.monoTy.erase ("caller",0,e.sp.lo,e.sp.hi)
            tyAt := done.tyAt.erase (0,e.sp.lo,e.sp.hi)}
          let .error ⟨.missingRecord,0,"caller",pos,_⟩ := scan lost
            | throw <| IO.userError "scanner skipped a missing empty literal type"
          unless pos == e.sp do throw <| IO.userError "wrong missing empty literal span"
        -- Keep all later conflicts, so each column must precede the next.
        later := mark later e.sp
        let .error ⟨.limit .siteConflict,0,"caller",pos,_⟩ := scan later
          | throw <| IO.userError s!"missed conflicting collection slot at {e.sp.lo}"
        unless pos == e.sp do throw <| IO.userError "collection conflict order changed"
  let rows := [(key,value),(key',value')]
  let cols := [(key,Check.Ty.bool),(value,.seq .int),(key',.bool),(value',.seq .int)]
  let nested := [empty,seed,tail]
  let sites := nested.map fun e => (e,Check.Ty.set .bool)
  for wrap in [direct,index,equal] do
    check (.map rows) (.map .bool (.seq .int)) cols wrap
    check (.tuple (cols.map Prod.fst)) (.tuple (cols.map Prod.snd)) cols wrap
    check (.set nested) (.set (.set .bool)) sites wrap
    check (.seq nested) (.seq (.set .bool)) sites wrap
  for wrap in [index,equal] do
    check (.seq []) (.seq .int) [] wrap
    check (.set []) (.set .bool) [] wrap
    check (.set []) (.map .bool .int) [] wrap
  IO.println "Checked repeated collection inference, empty literals and key-before-value map order"

-- Wrap the expression in a receiver to force both checker passes.
-- For binders, erase each suffix in scanner order as a group.
private def replayInputs (bound : Check.St) (inner : Expr) (reads : List (String × Nat))
    (target : Option (Span × Check.Res) := none) (probe : Option Expr := none)
    (ordered : Bool := false) : IO Unit := do
  let hi := inner.sp.hi+1
  let recv := Expr.mk (.seq [inner]) ⟨0,hi⟩
  let root := Expr.mk (.method recv ⟨"len",hi+1,hi+4⟩ []) ⟨0,hi+6⟩
  for (inMono,synthetic) in [(false,false),(true,false),(false,true)] do
    let initial := {bound with within := some "caller", inMono, synthetic}
    let .ok (none,probed) := (Check.actionCallAt 46 root).run initial
      | throw <| IO.userError "negative action probe failed on a nested expression"
    let .ok (_,done) := (Check.exprAt 46 root none).run probed
      | throw <| IO.userError "nested expression failed on its second visit"
    let cx := fun st => {emptyContext with st, key := "caller"}
    if let some (pos,expected) := target then
      for st in [probed,done] do
        unless BodyLimits.resolved (cx st) pos == some expected do
          throw <| IO.userError s!"wrong nested expression target at {pos.lo}"
        if let some act := probe then
          unless (BodyLimits.typed (cx st) act.sp).isNone do
            throw <| IO.userError "repeated probe acquired a value slot"
          unless (boundKey (cx st) act).map Check.Res.fn == some expected do
            throw <| IO.userError "repeated probe lost its action signature"
      if probe.isNone then
        let missing := fun (st : Check.St) (atSite : Span) => do
          let .error ⟨.missingRecord,0,"caller",loc,_⟩ :=
              visit 32 {emptyContext with st, key := "caller"} 64 (.value root)
            | throw <| IO.userError "repeated call ignored a missing declaration"
          unless loc == atSite do throw <| IO.userError s!"wrong call lookup at {loc.lo}"
        match expected with
        | .fn key =>
          missing {done with fnDefs := done.fnDefs.erase key} pos
          missing {done with callables := done.callables.erase key} pos
        | .ctor (.def_ i) _ =>
          let types := done.types.modify i fun t => {t with kind := .variant []}
          missing {done with types} inner.sp
        | _ => pure ()
      if probe.isSome then
        let owner := if done.monoRes.contains ("caller",0,pos.lo,pos.hi) then some "caller" else none
        let stale := {done with resClash := done.resClash.insert (owner,0,pos.lo,pos.hi)}
        let .error ⟨.limit .siteConflict,0,"caller",conflict,_⟩ :=
            visit 32 {emptyContext with st := stale, key := "caller"} 64 (.value root)
          | throw <| IO.userError "repeated probe ignored a conflicting action resolution"
        unless conflict == pos do throw <| IO.userError "wrong repeated action conflict site"
    let retry := match target,probe with
      | some (_,.fn key),none => [["caller",key]]
      | _,_ => []
    for (name,off) in reads do
      replayRead probed root name ⟨off,off+1⟩
    for stack in [[]] ++ retry do
      let scan := fun st => visit 32 {emptyContext with st, key := "caller", stack} 64 (.value root)
      let .ok () := scan done | throw <| IO.userError "repeated expression failed to scan"
      let site := ("caller",0,inner.sp.lo,inner.sp.hi)
      let clash := {done with monoClash := done.monoClash.insert site}
      let .error ⟨.limit .siteConflict,0,"caller",pos,_⟩ := scan clash
        | throw <| IO.userError "nested expression skipped a conflict at its result"
      unless pos == inner.sp do throw <| IO.userError "wrong nested expression conflict span"
      for (_,off) in reads do
        let missing := if ordered then (reads.map Prod.snd).dropWhile (· != off) else [off]
        let erased := missing.foldl (fun st i => {st with
          resAt := st.resAt.erase (0,i,i+1)
          monoRes := st.monoRes.erase ("caller",0,i,i+1)}) done
        let .error ⟨.missingRecord,0,"caller",pos,_⟩ := scan erased
          | throw <| IO.userError s!"nested expression skipped a deleted input at {off}"
        unless pos == Span.mk off (off+1) do
          throw <| IO.userError s!"nested expression blamed the wrong input at {off}"

#eval show IO Unit from do
  let .ok (_,a) := (Check.bind "i" .int).run emptyContext.st
    | throw <| IO.userError "failed to bind range endpoint"
  let .ok (_,b) := (Check.bind "s" (.seq .int)).run a
    | throw <| IO.userError "failed to bind method receiver"
  let read := fun name off =>
    let sp := Span.mk off (off+1)
    Expr.mk (.path ⟨[⟨name,off,off+1⟩],sp⟩) sp
  let check := fun root ty offsets => do
    let .ok (v,st) := (Check.exprAt 48 root none).run b
      | throw <| IO.userError "method expression did not check"
    unless v.ty == ty do throw <| IO.userError "wrong method result type"
    let cx := { emptyContext with st, key := "caller" }
    let .ok () := visit 32 cx 64 (.value root)
      | throw <| IO.userError "recorded method expression failed"
    for off in (offsets : List Nat) do
      let broken := { cx with st := { st with resAt := st.resAt.erase (0,off,off+1) } }
      let .error ⟨.missingRecord,0,"caller",sp,_⟩ := visit 32 broken 64 (.value root)
        | throw <| IO.userError s!"method skipped deleted read at {off}"
      unless sp == Span.mk off (off+1) do throw <| IO.userError "method blamed the wrong read"
  let push := Expr.mk (.method (read "s" 0) ⟨"push",2,6⟩ [.mk none (read "i" 7)]) ⟨0,9⟩
  check push (.seq .int) [0,7]
  replayInputs b push [("s",0),("i",7)]
  for closed in [false,true] do
    let range := Expr.mk (.range (read "i" 1) (read "i" 5) closed) ⟨1,6⟩
    let len := Expr.mk (.method range ⟨"len",8,11⟩ []) ⟨0,13⟩
    check len .int [1,5]
    replayInputs b len [("i",1),("i",5)]
    let pat := Pattern.mk (.path ⟨[⟨"n",14,15⟩],⟨14,15⟩⟩) ⟨14,15⟩
    let body := Block.mk [.let_ pat none len ⟨0,15⟩] (read "n" 17) ⟨0,18⟩
    for (inMono,synthetic) in [(false,false),(true,false),(false,true)] do
      let start := { b with within := some "caller", inMono, synthetic }
      let cx : Check.St → BodyLimits.ScanCx := fun st => { emptyContext with st, key := "caller" }
      let .ok (none,probed) := (Check.actionCallAt 46 len).run start
        | throw <| IO.userError "range length did not take the negative action probe"
      let .ok ((),done) := (Check.stepBlockAt 48 body .int).run start
        | throw <| IO.userError "range length binding failed on the second pass"
      let scan := fun st => visit 32 (cx st) 64 (.block true body)
      let .ok () := scan done
        | throw <| IO.userError "range length lost its endpoint after the second check"
      for off in [1,5] do
        let sp := Span.mk off (off+1)
        unless BodyLimits.typed (cx probed) sp == some .int && BodyLimits.typed (cx done) sp == some .int do
          throw <| IO.userError "range endpoint type missing in one of the passes"
        replayRead probed len "i" sp
        let key := ("caller",0,off,off+1)
        if inMono || synthetic then
          let stale := {probed with monoTy := probed.monoTy.insert key .bool}
          let .ok (_,again) := (Check.exprAt 46 len none).run stale
            | throw <| IO.userError "conflicting range endpoint failed before the scan"
          let .error ⟨.limit .siteConflict,0,"caller",pos,_⟩ := visit 32 (cx again) 64 (.value len)
            | throw <| IO.userError "range length missed an endpoint conflict"
          unless pos == sp do throw <| IO.userError "range length blamed the wrong endpoint"
        else
          let stale := {probed with tyAt := probed.tyAt.insert (0,off,off+1) .bool}
          let .error err := (Check.exprAt 46 len none).run stale
            | throw <| IO.userError "ordinary endpoint replay accepted conflicting types"
          unless err.span == sp && err.msg == "check: two expressions at this span have different types" do
            throw <| IO.userError "ordinary endpoint replay failed away from the stale write"
      let wrapper := {done with monoClash := done.monoClash.insert ("caller",0,1,6)}
      let .ok () := scan wrapper
        | throw <| IO.userError "range length scanned its skipped wrapper"
      let both := {wrapper with monoClash := (wrapper.monoClash.insert ("caller",0,5,6)).insert ("caller",0,1,2)}
      let .error ⟨.limit .siteConflict,0,"caller",⟨1,2⟩,_⟩ := scan both
        | throw <| IO.userError "range length did not report its lower endpoint first"
  IO.println "Checked repeated range endpoints in action lets and lower-first conflicts"
  IO.println "Checked method receiver, push argument and both range length endpoints"

#eval show IO Unit from do
  let key := "R::pick"
  let ty := fun name off =>
    let sp := Span.mk off (off+name.length)
    TypeExpr.mk (.path ⟨[⟨name,sp⟩],sp⟩ []) sp
  let fn : FnItem := ⟨false,.fn,⟨"pick",30,34⟩,some ⟨.move,35,39⟩,
    [.mk ⟨"n",41,42⟩ (ty "Int" 44) ⟨41,47⟩,.mk ⟨"b",49,50⟩ (ty "Bool" 52) ⟨49,56⟩],
    ty "Bool" 61,.mk [] (.mk (.bool true) ⟨68,72⟩) ⟨66,74⟩,⟨27,74⟩,[]⟩
  let start := {emptyContext.st with units := #[default,default]}
  let st := { start with
    types := #[⟨"R",.struct [⟨"flag",.bool⟩]⟩]
    fnDefs := start.fnDefs.insert key (fn,0)
    callables := start.callables.insert key (.fn [.def_ 0,.int,.bool] .bool) }
  let .ok (_,b) := (do
    Check.bind "r" (.def_ 0)
    Check.bind "n" .int
    Check.bind "b" .bool).run st
    | throw <| IO.userError "failed to bind method inputs"
  let read := fun name off =>
    let sp := Span.mk off (off+1)
    Expr.mk (.path ⟨[⟨name,sp⟩],sp⟩) sp
  let args := [Arg.mk none (read "n" 7),.mk none (read "b" 10)]
  let root := Expr.mk (.method (read "r" 0) ⟨"pick",2,6⟩ args) ⟨0,12⟩
  let .ok (_,recorded) := (Check.exprAt 48 root none).run b
    | throw <| IO.userError "method with two actuals did not check"
  unless recorded.resAt.get? (0,2,6) == some (.fn key) do
    throw <| IO.userError "method key missing after argument visits"
  let pat := Pattern.mk (.path ⟨[⟨"x",13,14⟩],⟨13,14⟩⟩) ⟨13,14⟩
  let body := Block.mk [.let_ pat none root ⟨0,14⟩] (read "x" 16) ⟨0,17⟩
  for (mono,synthetic) in [(false,false),(true,false),(false,true)] do
    let initial := {b with within := some "caller", inMono := mono, synthetic}
    let .ok (none,probed) := (Check.actionCallAt 46 root).run initial
      | throw <| IO.userError "pure method should have a negative action probe"
    let cx : Check.St → BodyLimits.ScanCx := fun st => {emptyContext with st, key := "caller"}
    let some (.local_ "r") := BodyLimits.resolved (cx probed) ⟨0,1⟩
      | throw <| IO.userError "negative method probe did not visit its receiver"
    unless BodyLimits.typed (cx probed) ⟨0,1⟩ == some (.def_ 0) do
      throw <| IO.userError "negative method probe lost the receiver type"
    -- Parenthesized receiver, with a wider type slot than the name resolution.
    let receiver := Expr.mk (.path ⟨[⟨"r",0,1⟩],⟨0,1⟩⟩) ⟨0,2⟩
    let method := Expr.mk (.method receiver ⟨"pick",2,6⟩ args) ⟨0,12⟩
    let .ok (none,before) := (Check.actionCallAt 46 method).run initial
      | throw <| IO.userError "receiver with distinct spans did not take the negative probe"
    let .ok (_,after) := (Check.exprAt 46 method none).run before
      | throw <| IO.userError "receiver with distinct spans did not replay"
    for state in [before,after] do
      unless BodyLimits.typed (cx state) ⟨0,2⟩ == some (.def_ 0) &&
          BodyLimits.resolved (cx state) ⟨0,1⟩ == some (.local_ "r") do
        throw <| IO.userError "receiver lost the name or type at its own span"
    let .ok () := visit 32 (cx after) 64 (.value method)
      | throw <| IO.userError "scanner refused equal receiver resolutions"
    replayRead before method "r" ⟨0,1⟩
    -- Change only the first recording, then run the real second method check.
    if mono || synthetic then
      let stale := {probed with monoTy := probed.monoTy.insert ("caller",0,0,1) .int}
      let .ok (_,again) := (Check.exprAt 46 root none).run stale
        | throw <| IO.userError "instance replay rejected before recording the conflict"
      unless again.monoClash.contains ("caller",0,0,1) do
        throw <| IO.userError "instance replay missed a conflicting receiver type"
      -- Reuse the offsets in another unit after leaving the caller's scope.
      let .ok (_,later) := (Check.inDeclaration 1 []
        (Check.exprAt 46 (.mk (.bool true) ⟨0,1⟩) none)).run again
        | throw <| IO.userError "later declaration did not check"
      unless later.tyAt.get? (1,0,1) == some .bool do
        throw <| IO.userError "later declaration did not visit the same offsets in unit 1"
      let .error ⟨.limit .siteConflict,0,"caller",⟨0,1⟩,_⟩ := visit 32 (cx later) 64 (.value root)
        | throw <| IO.userError "conflicting receiver replay escaped its site after a later check"
      for other in [{(cx later).toCx with unit := 1}, {(cx later).toCx with key := "other"}] do
        let .ok () := BodyLimits.site other ⟨0,1⟩
          | throw <| IO.userError "receiver conflict leaked to another owner or unit"
    else
      let stale := {probed with tyAt := probed.tyAt.insert (0,0,1) .int}
      let .error err := (Check.exprAt 46 root none).run stale
        | throw <| IO.userError "ordinary replay accepted a conflicting receiver type"
      unless err.span == Span.mk 0 1 && err.msg == "check: two expressions at this span have different types" do
        throw <| IO.userError "ordinary replay failed away from the conflicting receiver"
    for off in [7,10] do
      unless (BodyLimits.resolved (cx probed) ⟨off,off+1⟩).isNone do
        throw <| IO.userError "negative method probe visited a value argument"
    let .ok ((),done) := (Check.stepBlockAt 48 body .bool).run initial
      | throw <| IO.userError "method let did not check after the receiver probe"
    unless BodyLimits.typed (cx done) ⟨0,1⟩ == some (.def_ 0) &&
        !done.monoClash.contains ("caller",0,0,1) do
      throw <| IO.userError "equal receiver replay did not retain the recorded type"
    let scan := fun st => visit 32 (cx st) 64 (.block true body)
    let .ok () := scan done
      | throw <| IO.userError "method let lost a recording after checking the receiver twice"
    for i in [0,7,10] do
      let erased := if mono || synthetic then
          {done with monoRes := done.monoRes.erase ("caller",0,i,i+1)}
        else {done with resAt := done.resAt.erase (0,i,i+1)}
      let .error ⟨.missingRecord,0,"caller",pos,_⟩ := scan erased
        | throw <| IO.userError "method let missed a deleted receiver or argument"
      unless pos == Span.mk i (i+1) do throw <| IO.userError "wrong method let operand"
  IO.println "Checked repeated path agreement and conflicts at distinct name and type spans"
  IO.println "Checked repeated receiver and single argument visits in action lets"
  for stack in [[],["caller",key]] do
    let cx := { emptyContext with st := recorded, key := "caller", stack }
    let .ok () := visit 32 cx 64 (.value root)
      | throw <| IO.userError "recorded method argument scan failed"
    for off in [7,10] do
      let st := { recorded with resAt := recorded.resAt.erase (0,off,off+1) }
      let .error ⟨.missingRecord,0,"caller",sp,_⟩ := visit 32 { cx with st } 64 (.value root)
        | throw <| IO.userError "method argument scan missed a deleted caller resolution"
      unless sp == Span.mk off (off+1) do throw <| IO.userError "wrong method argument blamed"
  replayInputs b root [("r",0),("n",7),("b",10)] (some (⟨2,6⟩,.fn key))
  IO.println "Checked nested method receivers, range endpoints and argument replay through dispatch and retry"
  IO.println "Checked both method arguments through ordinary dispatch and recursive retry"

#eval show IO Unit from do
  let ty := fun name off =>
    let sp := Span.mk off (off+name.length)
    TypeExpr.mk (.path ⟨[⟨name,sp⟩],sp⟩ []) sp
  let fn : FnItem := ⟨false,.fn,⟨"pick",30,34⟩,none,
    [.mk ⟨"n",41,42⟩ (ty "Int" 44) ⟨41,47⟩,.mk ⟨"b",49,50⟩ (ty "Bool" 52) ⟨49,56⟩],
    ty "Bool" 61,.mk [] (.mk (.bool true) ⟨68,72⟩) ⟨66,74⟩,⟨27,74⟩,[]⟩
  let start := emptyContext.st
  let st := { start with
    types := #[⟨"G<Int>",.struct []⟩]
    typeUnits := #[0]
    genericStructs := .ofList [("G",(⟨⟨"G",80,81⟩,[⟨"T",82,83⟩],[],[],⟨80,85⟩⟩,0))]
    monoTypes := [(("G",[.int]),.def_ 0)]
    fnDefs := .ofList [("pick",(fn,0)),("G<Int>::pick",(fn,0))]
    callables := .ofList [("pick",.fn [.int,.bool] .bool),("G<Int>::pick",.fn [.int,.bool] .bool)] }
  let .ok (_,b) := (do
    Check.bind "s" (.set .int)
    Check.bind "n" .int
    Check.bind "b" .bool).run st
    | throw <| IO.userError "failed to bind named call inputs"
  let read := fun name off =>
    let sp := Span.mk off (off+name.length)
    Expr.mk (.path ⟨[⟨name,sp⟩],sp⟩) sp
  let args := [Arg.mk none (read "n" 15),.mk none (read "b" 18)]
  let specialized := Expr.mk (.genericPath ⟨[⟨"G",0,1⟩],⟨0,1⟩⟩ [ty "Int" 4]
    (some ⟨"pick",10,14⟩)) ⟨0,14⟩
  for (key,callee,hi) in [("pick",read "pick" 0,4),("G<Int>::pick",specialized,1)] do
    let root := Expr.mk (.call callee args) ⟨0,20⟩
    let .ok (_,recorded) := (Check.exprAt 48 root none).run b
      | throw <| IO.userError "named call with two actuals did not check"
    unless recorded.resAt.get? (0,0,hi) == some (.fn key) do
      throw <| IO.userError "named call key missing after argument visits"
    replayInputs b root [("n",15),("b",18)] (some (⟨0,hi⟩,.fn key))
    let pat := Pattern.mk (.path ⟨[⟨"x",21,22⟩],⟨21,22⟩⟩) ⟨21,22⟩
    let body := Block.mk [.let_ pat none root ⟨0,22⟩] (read "x" 24) ⟨0,25⟩
    let .ok (none,probed) := (Check.actionCallAt 46 root).run b
      | throw <| IO.userError "pure named call should have a negative action probe"
    for off in [15,18] do
      unless (probed.resAt.get? (0,off,off+1)).isNone do
        throw <| IO.userError "negative probe checked a value argument too early"
    let .ok ((),done) := (Check.stepBlockAt 48 body .bool).run b
      | throw <| IO.userError "ordinary named call in an action let failed"
    let run := fun st => visit 32 {emptyContext with st, key := "caller"} 64 (.block true body)
    let .ok () := run done
      | throw <| IO.userError "negative action probe lost a named call argument"
    for off in [15,18] do
      let .error ⟨.missingRecord,0,"caller",pos,_⟩ :=
          run {done with resAt := done.resAt.erase (0,off,off+1)}
        | throw <| IO.userError "action let skipped a named argument"
      unless pos == Span.mk off (off+1) do throw <| IO.userError "wrong action let argument"
    for stack in [[],["caller",key]] do
      let cx := { emptyContext with st := recorded, key := "caller", stack }
      let .ok () := visit 32 cx 64 (.value root)
        | throw <| IO.userError "recorded named call argument scan failed"
      for off in [15,18] do
        let st := { recorded with resAt := recorded.resAt.erase (0,off,off+1) }
        let .error ⟨.missingRecord,0,"caller",sp,_⟩ := visit 32 { cx with st } 64 (.value root)
          | throw <| IO.userError "named call argument scan missed a deleted caller resolution"
        unless sp == Span.mk off (off+1) do throw <| IO.userError "wrong named call argument blamed"
  for (name,inputs) in [("Some", [("n",7)]), ("maps", [("s",7),("s",10)])] do
    let root := Expr.mk (.call (read name 0) (inputs.map fun (x,i) => .mk none (read x i))) ⟨0,12⟩
    replayInputs b root inputs
    let .ok (_,st) := (Check.exprAt 48 root none).run b
      | throw <| IO.userError s!"{name} failed to check"
    let cx := { emptyContext with st, key := "caller" }
    let .ok () := visit 32 cx 64 (.value root)
      | throw <| IO.userError s!"{name} scan failed"
    for (_,off) in inputs do
      let broken := { st with resAt := st.resAt.erase (0,off,off+1) }
      let .error ⟨.missingRecord,0,"caller",sp,_⟩ := visit 32 { cx with st := broken } 64 (.value root)
        | throw <| IO.userError s!"{name} missed a deleted argument resolution"
      unless sp == Span.mk off (off+1) do throw <| IO.userError s!"wrong {name} argument blamed"
  IO.println "Checked named call arguments through dispatch, retry, Some and maps"

#eval show IO Unit from do
  let path := fun name off =>
    let span := Span.mk off (off+name.length)
    _root_.Surface.Path.mk [⟨name,span⟩] span
  let t := TypeExpr.mk (.path (path "Int" 11) []) ⟨11,14⟩
  for name in ["enabled","steps_to"] do
    let p := path name 0
    let callee := Expr.mk (.genericPath p [t] (some ⟨"Box",17,20⟩)) ⟨0,20⟩
    let x := Expr.mk (.path (path "x" 21)) ⟨21,22⟩
    let root := Expr.mk (.call callee [.mk none x]) ⟨0,23⟩
    let st := { emptyContext.st with
      types := #[⟨name ++ "<Int>",.variant [⟨"Box",[⟨"value",.int⟩]⟩]⟩]
      typeUnits := #[0]
      genericTypes := .ofList [(name,(⟨⟨name,p.span⟩,[⟨"T",30,31⟩],.variant [],p.span⟩,0))]
      monoTypes := [((name,[.int]),.def_ 0)] }
    let .ok (_,b) := (Check.bind "x" .int).run st
      | throw <| IO.userError "could not bind specialized call input"
    let .ok (_,recorded) := (Check.exprAt 48 root none).run b
      | throw <| IO.userError s!"{name} constructor did not check"
    unless recorded.resAt.get? (0,0,p.span.hi) == some (.ctor (.def_ 0) 0) do
      throw <| IO.userError s!"{name} lost the specialized constructor"
    replayInputs b root [("x",21)] (some (p.span,.ctor (.def_ 0) 0))
    let cx := { emptyContext with st := recorded, key := "caller" }
    let .ok () := visit 32 cx 64 (.value root)
      | throw <| IO.userError s!"{name} took the action predicate path"
    let broken := { recorded with resAt := recorded.resAt.erase (0,21,22) }
    let .error ⟨.missingRecord,0,"caller",sp,_⟩ := visit 32 { cx with st := broken } 64 (.value root)
      | throw <| IO.userError s!"{name} skipped the constructor input"
    unless sp == x.sp do throw <| IO.userError "wrong specialized argument blamed"
  IO.println "Checked repeated named arguments, retries, built-ins and generic constructor dispatch"
  IO.println "Checked specialized constructor arguments under action predicate names"

#eval show IO Unit from do
  let boolTy := fun i => TypeExpr.mk (.path ⟨[⟨"Bool",i,i+4⟩],⟨i,i+4⟩⟩ []) ⟨i,i+4⟩
  let fn : FnItem := ⟨false,.action,⟨"go",32,34⟩,none,
    [.mk ⟨"x",35,36⟩ (boolTy 38) ⟨35,42⟩],
    boolTy 55,.mk [] (.mk (.bool true) ⟨62,66⟩) ⟨61,67⟩,⟨25,67⟩,[]⟩
  let start := emptyContext.st
  let st := { start with
    fnDefs := start.fnDefs.insert "go" (fn,0)
    callables := start.callables.insert "go" (.action [.bool] .bool) }
  let .ok (_,b) := (do
    Check.bind "x" .bool
    Check.bind "y" .bool).run st
    | throw <| IO.userError "could not bind action predicate inputs"
  let read := fun name off =>
    let sp := Span.mk off (off+name.length)
    Expr.mk (.path ⟨[⟨name,sp⟩],sp⟩) sp
  let act := Expr.mk (.call (read "go" 9) [.mk none (read "x" 12)]) ⟨9,14⟩
  for name in ["enabled","steps_to"] do
    let two := name == "steps_to"
    let args := [Arg.mk none act] ++ if two then [.mk none (read "y" 16)] else []
    let root := Expr.mk (.call (read name 0) args) ⟨0,18⟩
    let .ok (_,recorded) := (Check.exprAt 48 root none).run b
      | throw <| IO.userError s!"{name} failed to check"
    unless recorded.resAt.get? (0,9,11) == some (.fn "go") && !recorded.tyAt.contains (0,9,14) do
      throw <| IO.userError s!"{name} did not probe go as an action"
    let cx := { emptyContext with st := recorded, key := "caller" }
    let .ok () := visit 32 cx 64 (.value root)
      | throw <| IO.userError s!"{name} failed to scan"
    let inputs := if two then [("x",12),("y",16)] else [("x",12)]
    replayInputs b root inputs (some (⟨9,11⟩,.fn "go")) (some act)
    for off in (if two then [12,16] else [12]) do
      let broken := { recorded with resAt := recorded.resAt.erase (0,off,off+1) }
      let .error ⟨.missingRecord,0,"caller",sp,_⟩ := visit 32 { cx with st := broken } 64 (.value root)
        | throw <| IO.userError s!"{name} missed deleted resolution at {off}"
      unless sp == Span.mk off (off+1) do throw <| IO.userError s!"{name} blamed the wrong child"
  IO.println "Checked enabled and steps_to probes, action inputs and target recordings"

#eval show IO Unit from do
  let boolTy := fun i => TypeExpr.mk (.path ⟨[⟨"Bool",i,i+4⟩],⟨i,i+4⟩⟩ []) ⟨i,i+4⟩
  let fn : FnItem := ⟨false,.action,⟨"go",32,34⟩,none,
    [.mk ⟨"x",41,42⟩ (boolTy 44) ⟨41,48⟩],
    boolTy 55,.mk [] (.mk (.bool true) ⟨62,66⟩) ⟨61,67⟩,⟨25,67⟩,[]⟩
  let start := emptyContext.st
  let read := fun name off =>
    let sp := Span.mk off (off+name.length)
    Expr.mk (.path ⟨[⟨name,sp⟩],sp⟩) sp
  let t := TypeExpr.mk (.path ⟨[⟨"Int",13,16⟩],⟨13,16⟩⟩ []) ⟨13,16⟩
  let callee := Expr.mk (.genericPath ⟨[⟨"G",9,10⟩],⟨9,10⟩⟩ [t]
    (some ⟨"go",19,21⟩)) ⟨9,21⟩
  let arg := Arg.mk none (read "x" 22)
  let key := "G<Int>::go"
  for method in [false,true] do
    let action := if method then { fn with selfParam := some ⟨.move,35,39⟩ } else fn
    let params : List Check.Ty := if method then [.def_ 0,.bool] else [.bool]
    let st := { start with
      types := #[⟨"G<Int>",.struct [⟨"flag",.bool⟩]⟩]
      typeUnits := #[0]
      genericStructs := .ofList [("G",(⟨⟨"G",80,81⟩,[⟨"T",82,83⟩],[],[],⟨80,85⟩⟩,0))]
      monoTypes := [(("G",[.int]),.def_ 0)]
      fnDefs := start.fnDefs.insert key (action,0)
      callables := start.callables.insert key (.action params .bool) }
    let .ok (_,b) := (do
      Check.bind "r" (.def_ 0)
      Check.bind "x" .bool
      Check.bind "y" .bool).run st
      | throw <| IO.userError "failed to bind generic action inputs"
    let kind := if method then ExprKind.method (read "r" 9) ⟨"go",19,21⟩ [arg]
      else ExprKind.call callee [arg]
    let act := Expr.mk kind ⟨9,24⟩
    let site := if method then (0,19,21) else (0,9,10)
    let args := [Arg.mk none act,.mk none (read "y" 26)]
    let root := Expr.mk (.call (read "steps_to" 0) args) ⟨0,28⟩
    let .ok (_,recorded) := (Check.exprAt 48 root none).run b
      | throw <| IO.userError s!"steps_to failed to check (method={method})"
    unless recorded.resAt.get? site == some (.fn key) do
      throw <| IO.userError s!"wrong action key (method={method})"
    let cx := { emptyContext with st := recorded, key := "caller" }
    let .ok () := visit 32 cx 64 (.value root)
      | throw <| IO.userError s!"steps_to failed to scan (method={method})"
    let inputs := (if method then [("r",9)] else []) ++ [("x",22),("y",26)]
    replayInputs b root inputs (some (⟨site.2.1,site.2.2⟩,.fn key)) (some act)
    for off in (if method then [9,22,26] else [22,26]) do
      let broken := { recorded with resAt := recorded.resAt.erase (0,off,off+1) }
      let .error ⟨.missingRecord,0,"caller",sp,_⟩ := visit 32 { cx with st := broken } 64 (.value root)
        | throw <| IO.userError s!"missed erased resolution at {off} (method={method})"
      unless sp == Span.mk off (off+1) do throw <| IO.userError s!"wrong child for offset {off}"
  IO.println "Checked repeated enabled and steps_to probes, dispatch conflicts and target visits"
  IO.println "Checked specialized action inputs and method receiver through steps_to"

#eval show IO Unit from do
  let ty := TypeExpr.mk (.path ⟨[⟨"Bool",35,39⟩],⟨35,39⟩⟩ []) ⟨35,39⟩
  let fn : FnItem := ⟨false,.action,⟨"go",30,32⟩,none,[],ty,
    .mk [] (.mk (.bool true) ⟨42,46⟩) ⟨41,47⟩,⟨25,47⟩,[]⟩
  let start := emptyContext.st
  let read := fun name off =>
    let sp := Span.mk off (off+name.length)
    Expr.mk (.path ⟨[⟨name,sp⟩],sp⟩) sp
  let act := Expr.mk (.call (read "go" 9) []) ⟨9,13⟩
  for mono in [false,true] do
    let st := { start with
      within := some "caller", inMono := mono
      fnDefs := start.fnDefs.insert "go" (fn,0)
      callables := start.callables.insert "go" (.action [] .bool) }
    let .ok (_,b) := (Check.bind "ok" .bool).run st
      | throw <| IO.userError "could not bind steps_to target"
    for clash in [false,true] do
      let target := read "ok" (if clash then 9 else 15)
      let root := Expr.mk (.call (read "steps_to" 0) [.mk none act,.mk none target]) ⟨0,18⟩
      let .ok (_,z) := (Check.exprAt 48 root none).run b
        | throw <| IO.userError "steps_to did not check both operands"
      let cx := { emptyContext with st := z, key := "caller" }
      let scan := visit 32 cx 64 (.value root)
      if clash then
        let .error ⟨.limit .siteConflict,0,"caller",sp,_⟩ := scan
          | throw <| IO.userError s!"target overwrote probe without conflict (mono={mono})"
        unless sp == Span.mk 9 11 do throw <| IO.userError "wrong action conflict site"
      else
        unless boundKey cx act == some "go" do throw <| IO.userError "lost action key after target"
        let .ok () := scan | throw <| IO.userError "clean target prevented dispatch"
        let erased := { z with callables := z.callables.erase "go" }
        let .error ⟨.missingRecord,0,"caller",sp,_⟩ := visit 32 { cx with st := erased } 64 (.value root)
          | throw <| IO.userError "erased action signature still dispatched"
        unless sp == Span.mk 9 11 do throw <| IO.userError "wrong missing signature site"
  IO.println "Checked steps_to target collisions and erased action signatures in both resolution tables"

#eval show IO Unit from do
  let ty := TypeExpr.mk (.path ⟨[⟨"Bool",35,39⟩],⟨35,39⟩⟩ []) ⟨35,39⟩
  let fn : FnItem := ⟨false,.action,⟨"go",30,32⟩,none,[],ty,
    .mk [] (.mk (.bool true) ⟨42,46⟩) ⟨41,47⟩,⟨25,47⟩,[]⟩
  let start := emptyContext.st
  let read := fun name off =>
    let sp := Span.mk off (off+name.length)
    Expr.mk (.path ⟨[⟨name,sp⟩],sp⟩) sp
  let act := Expr.mk (.call (read "go" 9) []) ⟨9,13⟩
  let pick : FnItem := ⟨false,.fn,⟨"pick",64,68⟩,some ⟨.move,69,73⟩,[],
    .mk (.path ⟨[⟨"Bool",75,79⟩],⟨75,79⟩⟩ []) ⟨75,79⟩,
    .mk [] (.mk (.bool true) ⟨82,86⟩) ⟨81,87⟩,⟨61,87⟩,[]⟩
  let imp : ImplItem := ⟨[⟨"T",50,51⟩],[],none,[],⟨"G",53,54⟩,
    [.mk (.path ⟨[⟨"T",55,56⟩],⟨55,56⟩⟩ []) ⟨55,56⟩],[pick],⟨48,89⟩⟩
  let st := { start with
    types := #[⟨"G<Int>",.struct []⟩]
    typeUnits := #[0]
    monoOrigin := .ofList [(0,("G",[.int]))]
    genericImpls := .ofList [("G",[(0,imp)])]
    fnDefs := .ofList [("go",(fn,0))]
    callables := .ofList [("go",.action [] .bool)] }
  let .ok (_,b) := (Check.bind "r" (.def_ 0)).run st
    | throw <| IO.userError "could not bind target receiver"
  let target := Expr.mk (.method (read "r" 15) ⟨"pick",17,21⟩ []) ⟨15,23⟩
  let root := Expr.mk (.call (read "steps_to" 0) [.mk none act,.mk none target]) ⟨0,24⟩
  let .ok (_,z) := (Check.exprAt 48 root none).run b
    | throw <| IO.userError "steps_to target did not instantiate the method"
  unless z.callableOrder == ["G<Int>::pick"] && z.pending.map (·.key) == ["G<Int>::pick"] do
    throw <| IO.userError "target did not enqueue exactly its own instance"
  let some (.action [] .bool) := z.callables.get? "go" | throw <| IO.userError "action signature lost"
  let cx : BodyLimits.ScanCx := { emptyContext with st := z, key := "caller" }
  unless boundKey cx act == some "go" do throw <| IO.userError "target changed action dispatch"
  let .ok () := visit 32 cx 64 (.value root)
    | throw <| IO.userError "target with newly registered signature did not scan"
  IO.println "Checked action signature survival through lazy target method registration"

-- A shorthand between two explicit values exercises both sides of the
-- protected slot. The struct visits its spread last, the variant has none.
#eval show IO Unit from do
  let decl : List Check.Field := [⟨"a",.bool⟩,⟨"b",.bool⟩,⟨"c",.bool⟩]
  let st := { emptyContext.st with
    types := #[⟨"R",.struct (decl ++ [⟨"d",.bool⟩])⟩,⟨"V",.variant [⟨"A",decl⟩]⟩]
    typeUnits := #[0,0]
    names := .ofList [("R",.def_ 0)]
    ctors := .ofList [("A",[(1,0)])] }
  let .ok (_,bound) := (do
      Check.bind "b" .bool
      Check.bind "q" .bool
      Check.bind "r" (.def_ 0)).run st
    | throw <| IO.userError "failed to bind literal inputs"
  let read := fun name i => Expr.mk (.path ⟨[⟨name,i,i+1⟩],⟨i,i+1⟩⟩) ⟨i,i+1⟩
  let rows (clash : Bool) : List RecordVisit.Row := [(⟨"a",4,5⟩,some (read "b" 7)),(⟨"b",10,11⟩,none),
    (⟨"c",13,14⟩,some (read "q" (if clash then 10 else 16)))]
  let computed := Expr.mk (.block (.mk [] (read "r" 21) ⟨19,23⟩)) ⟨19,23⟩
  for (name,base) in [("R",some (read "r" 21)),("R",some computed),("A",none)] do
    for (mono,syn) in [(false,false),(true,false),(false,true)] do
      let start := {bound with within := some "caller", inMono := mono, synthetic := syn}
      for clash in [false,true] do
        let root := Expr.mk (.struct ⟨[⟨name,0,1⟩],⟨0,1⟩⟩ [] (rows clash) base) ⟨0,24⟩
        let .ok (_,z) := (Check.exprAt 40 root none).run start
          | throw <| IO.userError s!"failed to check {name} literal"
        let cx := { emptyContext with st := z, key := "caller" }
        let scan := visit 32 cx 64 (.value root)
        if clash then
          let .error ⟨.limit .siteConflict,0,"caller",⟨10,11⟩,_⟩ := scan
            | throw <| IO.userError s!"later {name} field silently changed shorthand resolution"
        else
          let some (.local_ "b") := BodyLimits.resolved cx ⟨10,11⟩
            | throw <| IO.userError s!"lost {name} shorthand after later visits"
          let .ok () := scan | throw <| IO.userError s!"failed to scan {name} literal"
          let erase (st : Check.St) i := {st with
            resAt := st.resAt.erase (0,i,i+1)
            monoRes := st.monoRes.erase ("caller",0,i,i+1)}
          -- Keep spans fixed and reverse the rows. The first failing
          -- field follows visitation order, even at the larger offset.
          let both := {cx with st := erase (erase z 16) 7}
          -- Keep the recorded declaration, but drop the spread and the
          -- final supplied input. The reversed pair still supplies a and b.
          let partialRows := ((rows false).take 2).reverse
          let short := Expr.mk (.struct ⟨[⟨name,0,1⟩],⟨0,1⟩⟩ [] partialRows none) ⟨0,24⟩
          let .error ⟨.limit .literalFields,0,"caller",⟨0,24⟩,"c"⟩ := visit 32 cx 64 (.value short)
            | throw <| IO.userError s!"expected c as the first omitted {name} field"
          let .error ⟨.missingRecord,0,"caller",⟨7,8⟩,_⟩ := visit 32 both 64 (.value short)
            | throw <| IO.userError s!"omission masked an earlier {name} field failure"
          let rev := Expr.mk (.struct ⟨[⟨name,0,1⟩],⟨0,1⟩⟩ [] (rows false).reverse base) ⟨0,24⟩
          for (lit,first) in [(root,7),(rev,16)] do
            let .error ⟨.missingRecord,0,"caller",sp,_⟩ := visit 32 both 64 (.value lit)
              | throw <| IO.userError s!"missed simultaneous {name} field deletions"
            unless sp == Span.mk first (first+1) do
              throw <| IO.userError s!"wrong first failing {name} field, expected offset {first}"
          for i in [7,10,16] ++ (if base.isSome then [21] else []) do
            let erased := erase z i
            let .error ⟨.missingRecord,0,"caller",sp,_⟩ := visit 32 {cx with st := erased} 64 (.value root)
              | throw <| IO.userError s!"missed erased literal input {name} at {i}"
            unless sp == Span.mk i (i+1) do
              throw <| IO.userError s!"wrong missing literal site for {name} at {i}"
          -- A negative action probe reaches the literal inside the
          -- sequence. Shorthand resolves a name but writes no type.
          let recv := Expr.mk (.seq [root]) ⟨0,25⟩
          let call := Expr.mk (.method recv ⟨"len",26,29⟩ []) ⟨0,31⟩
          let .ok (none,probed) := (Check.actionCallAt 46 call).run start
            | throw <| IO.userError s!"negative probe failed on {name} literal"
          let .ok (_,done) := (Check.exprAt 46 call none).run probed
            | throw <| IO.userError s!"second visit failed on {name} literal"
          let ctx := fun st => {cx with st}
          let check := fun st => visit 32 (ctx st) 64 (.value call)
          let .ok () := check done | throw <| IO.userError s!"repeated {name} failed to scan"
          for state in [probed,done] do
            let some (.local_ "b") := BodyLimits.resolved (ctx state) ⟨10,11⟩
              | throw <| IO.userError "repeated shorthand lost its local binding"
            unless (BodyLimits.typed (ctx state) ⟨10,11⟩).isNone do
              throw <| IO.userError "shorthand unexpectedly carried a value slot"
            if name == "A" then
              let some (.ctor (.def_ 1) 0) := BodyLimits.resolved (ctx state) ⟨0,1⟩
                | throw <| IO.userError "variant replay lost its constructor owner or index"
          for (localName,off) in [("b",7),("q",16)] ++
              (if base.isSome then [("r",21)] else []) do
            replayRead probed call localName ⟨off,off+1⟩
            let .error ⟨.missingRecord,0,"caller",pos,_⟩ := check (erase done off)
              | throw <| IO.userError s!"missed a repeated {name} child at {off}"
            unless pos == Span.mk off (off+1) do
              throw <| IO.userError s!"wrong repeated {name} child at {off}"
          -- Later missing children must not mask an earlier field.
          let last := if base.isSome then erase done 21 else done
          for (broken,off) in [(erase (erase last 16) 10,10),(erase last 16,16)] do
            let .error ⟨.missingRecord,0,"caller",pos,_⟩ := check broken
              | throw <| IO.userError "replayed field deletions escaped detection"
            unless pos == Span.mk off (off+1) do
              throw <| IO.userError s!"repeated {name} skipped the earlier input at {off}"
          replayRead probed call "b" ⟨10,11⟩
          let .error ⟨.missingRecord,0,"caller",⟨10,11⟩,_⟩ := check (erase done 10)
            | throw <| IO.userError "repeated shorthand ignored its missing resolution"
          if name == "A" then
            let .error ⟨.missingRecord,0,"caller",⟨0,1⟩,_⟩ := check (erase done 0)
              | throw <| IO.userError "repeated variant ignored its missing constructor"
          let missing := {done with
            tyAt := done.tyAt.erase (0,0,24)
            monoTy := done.monoTy.erase ("caller",0,0,24)}
          let .error ⟨.missingRecord,0,"caller",⟨0,24⟩,_⟩ := check missing
            | throw <| IO.userError "repeated literal ignored its missing type"
          let conflict := {missing with monoClash := missing.monoClash.insert ("caller",0,0,24)}
          let .error ⟨.limit .siteConflict,0,"caller",⟨0,24⟩,_⟩ := check conflict
            | throw <| IO.userError "literal lookup ran before the root conflict"
  IO.println "Checked repeated explicit fields and direct and computed spreads in source order"
  IO.println "Checked repeated struct and variant shorthand, constructor identity and root conflicts"
  IO.println "Checked omitted struct and variant fields after explicit and shorthand inputs"
  IO.println "Checked mixed literal fields and final spread recordings in checker order"
  IO.println "Checked ordinary, specialized and synthetic shorthand resolution and collisions"

-- Inference selects A through its global key. At the same type an
-- expectation can instead select the single identifier "leaf::A".
#eval show IO Unit from do
  let payload : List Check.Field := [⟨"flag",.bool⟩]
  let st := { emptyContext.st with
    units := #[⟨default,"main","",none,[("leaf",1)]⟩,⟨default,"leaf","leaf::",none,[]⟩]
    types := #[⟨"leaf::V",.variant [⟨"A",[]⟩,⟨"leaf::A",payload⟩]⟩]
    typeUnits := #[1]
    names := .ofList [("leaf::V",.def_ 0)]
    ctors := .ofList [("leaf::A",[(0,0)]),("leaf::leaf::A",[(0,1)])] }
  let single : List Ident := [⟨"leaf::A",0,7⟩]
  let qualified : List Ident := [⟨"leaf",0,4⟩,⟨"V",6,7⟩,⟨"A",9,10⟩]
  let casesToCheck := [(single,none,0),(single,some (Check.Ty.def_ 0),1),(qualified,none,0)]
  for (segments,want,index) in casesToCheck do
    let path := _root_.Surface.Path.mk segments ⟨0,10⟩
    let rows : List RecordVisit.Row := if index == 1 then
      [(⟨"flag",13,17⟩,some (.mk (.bool true) ⟨19,23⟩))] else []
    let root := Expr.mk (.struct path [] rows none) ⟨0,25⟩
    let .ok (_,z) := (Check.exprAt 40 root want).run st
      | throw <| IO.userError s!"checker failed on literal tag {index}"
    let cx : BodyLimits.ScanCx := { emptyContext with st := z }
    let some t := BodyLimits.typed cx root.sp | throw <| IO.userError "lost literal type"
    let some (i,fs) := cx.literalCtor t (BodyLimits.resolved cx path.span)
      | throw <| IO.userError "lost literal payload"
    unless t == .def_ 0 && i == index && fs.map (·.name) == rows.map (·.1.text) do
      throw <| IO.userError s!"wrong literal payload for tag {index}"
    let .ok () := visit 32 cx 64 (.value root)
      | throw <| IO.userError s!"scanner rejected literal tag {index}"
    let erased := { z with resAt := z.resAt.erase (0,0,10) }
    let .error ⟨.missingRecord,0,_,⟨0,10⟩,_⟩ := visit 32 {cx with st := erased} 64 (.value root)
      | throw <| IO.userError "erased constructor did not stop at the literal path"
    let clash := { erased with resClash := erased.resClash.insert (none,0,0,10) }
    let .error ⟨.limit .siteConflict,0,_,⟨0,10⟩,_⟩ := visit 32 {cx with st := clash} 64 (.value root)
      | throw <| IO.userError "constructor conflict did not precede missing resolution"
    if index == 1 then
      let empty := { z with types := #[⟨"leaf::V",.variant [⟨"A",[]⟩,⟨"leaf::A",[]⟩]⟩] }
      let .error ⟨.missingRecord,0,_,⟨13,17⟩,_⟩ := visit 32 {cx with st := empty} 64 (.value root)
        | throw <| IO.userError "lost payload field did not stop at its name"
  IO.println "Checked inferred, expected and qualified constructor payload selection"
  IO.println "Checked erased constructor, conflicting resolution and missing payload field"

-- The second domain reads the first binder. The checker visits the
-- filter first, but the scanner must report the projection first.
#eval show IO Unit from do
  let path := fun name off =>
    let sp := Span.mk off (off+1)
    _root_.Surface.Path.mk [⟨name,sp⟩] sp
  let read := fun name off => Expr.mk (.path (path name off)) ⟨off,off+1⟩
  let bind := fun name off dom =>
    Binder.mk (.mk (.path (path name off)) ⟨off,off+1⟩) (.in_ dom) ⟨off,off+8⟩
  let one := bind "x" 10 (.mk (.set [.mk (.bool true) ⟨13,17⟩]) ⟨12,18⟩)
  let two := bind "y" 20 (.mk (.set [read "x" 23]) ⟨22,25⟩)
  let seq := bind "x" 10 (.mk (.seq [.mk (.bool true) ⟨13,17⟩]) ⟨12,18⟩)
  let val := read "y" 2
  let guard := read "x" 30
  let body := Block.mk [] val ⟨1,4⟩
  let localBody := Block.mk [.let_ (.mk (.path (path "z" 27)) ⟨27,28⟩) none
    (read "y" 31) ⟨26,33⟩] (read "z" 35) ⟨25,37⟩
  let casesToCheck : List (ExprKind × List (String × Nat)) := [
    (.setOf val [one,two] (some guard),[("x",23),("y",2),("x",30)]),
    (.seqOf (read "x" 2) [seq] (some guard),[("x",2),("x",30)]),
    (.seqOf val [seq,bind "y" 20 (.mk (.seq [read "x" 23]) ⟨22,25⟩)] (some guard),
      [("x",23),("y",2),("x",30)]),
    (.quant .all [one,two] body,[("x",23),("y",2)]),
    (.quant .exists_ [one,two] body,[("x",23),("y",2)]),
    (.quant .all [one,two] localBody,[("x",23),("y",31),("z",35)]),
    (.quant .choose [one] (.mk [] guard ⟨29,32⟩),[("x",30)]),
    (.quant .sum [bind "i" 10 (.mk (.set [.mk (.int 1) ⟨13,14⟩]) ⟨12,15⟩)]
      (.mk [] (read "i" 2) ⟨1,4⟩),[("i",2)])]
  for (kind,reads) in casesToCheck do
    let root := Expr.mk kind ⟨0,40⟩
    replayInputs emptyContext.st root reads (ordered := true)
    let order := reads.map Prod.snd
    let .ok (_,z) := (Check.exprAt 64 root none).run emptyContext.st
      | throw <| IO.userError s!"binder fixture failed to check for {order}"
    let run := fun st => visit 48 { emptyContext with st } 80 (.value root)
    let .ok () := run z | throw <| IO.userError s!"binder fixture failed to scan for {order}"
    for i in order do
      let some _ := z.tyAt.get? (0,i,i+1) | throw <| IO.userError s!"missing binder read at {i}"
      let erased := (order.dropWhile (· != i)).foldl (fun table j => table.erase (0,j,j+1)) z.resAt
      let .error ⟨.missingRecord,0,_,sp,_⟩ := run { z with resAt := erased }
        | throw <| IO.userError s!"erased binder read at {i} escaped the scanner"
      unless sp == Span.mk i (i+1) do throw <| IO.userError s!"wrong binder read order at {i}"
  IO.println "Checked dependent domains, projection before filter and all four quantifier blocks"

#eval show IO Unit from do
  let path := fun name off =>
    let sp := Span.mk off (off+1)
    _root_.Surface.Path.mk [⟨name,sp⟩] sp
  let read := fun name off => Expr.mk (.path (path name off)) ⟨off,off+1⟩
  let bind := fun name off dom =>
    Binder.mk (.mk (.path (path name off)) ⟨off,off+1⟩) (.in_ dom) ⟨off,off+8⟩
  let one := bind "x" 10 (.mk (.set [.mk (.bool true) ⟨13,17⟩]) ⟨12,18⟩)
  let two := bind "y" 20 (.mk (.set [read "x" 23]) ⟨22,25⟩)
  for tuple in [false,true] do
    let key := if tuple then Expr.mk (.tuple [read "x" 2,read "y" 4]) ⟨1,6⟩ else read "x" 2
    let bs := if tuple then [one,two] else [one]
    let root := Expr.mk (.mapOf key (read "x" 30) bs) ⟨0,40⟩
    let .ok (_,z) := (Check.exprAt 64 root none).run emptyContext.st
      | throw <| IO.userError "map binder check failed"
    let run := fun st => visit 48 { emptyContext with st } 80 (.value root)
    let .ok () := run z | throw <| IO.userError "map binder scan failed"
    unless (z.tyAt.get? (0,key.sp.lo,key.sp.hi)).isSome == tuple do
      throw <| IO.userError "map key recorded outside its checker scope"
    let reads := if tuple then [("x",23),("x",2),("y",4),("x",30)] else [("x",30)]
    replayInputs emptyContext.st root reads (ordered := true)
    for (_,off) in reads do
      let broken := { z with resAt := z.resAt.erase (0,off,off+1) }
      let .error ⟨.missingRecord,0,_,sp,_⟩ := run broken
        | throw <| IO.userError s!"map key or value read missing at {off}"
      unless sp == Span.mk off (off+1) do throw <| IO.userError "wrong map read span"
  IO.println "Checked single binder map key omission and tuple key inner scope"
  IO.println "Checked repeated dependent domains, filters, map keys and quantified let inputs"

-- A typed binder can reuse a bound first checked under a different
-- specialization. The caller owns the domain, the writer owns the endpoint.
#eval show IO Unit from do
  let lower := Expr.mk (.int 1) ⟨11,12⟩
  let upper := Expr.mk (.block (.mk [] (.mk (.int 4) ⟨16,17⟩) ⟨15,18⟩)) ⟨15,18⟩
  let ty := TypeExpr.mk (.range lower upper true) ⟨11,18⟩
  let writer := {emptyContext.st with
    units := #[default,default], cur := 1
    within := some "writer", inMono := true, tySubst := [("T",.int)], selfTy? := some .int}
  let (.range lo hi,st) ← IO.ofExcept (((Check.tyAt 40 ty).run writer).mapError (·.msg))
    | throw <| IO.userError "writer did not record a range"
  let caller := {st with cur := 0, within := some "caller", tySubst := [("T",.bool)], selfTy? := some .bool}
  let p := Pattern.mk (.path ⟨[⟨"i",8,9⟩],⟨8,9⟩⟩) ⟨8,9⟩
  let bs := [Binder.mk p (.type ty) ⟨8,18⟩]
  let q := Expr.mk (.quant .all bs (.mk [] (.mk (.bool true) ⟨22,26⟩) ⟨21,27⟩)) ⟨2,27⟩
  let root := Expr.mk (.method (.mk (.seq [q]) ⟨1,28⟩) ⟨"len",29,32⟩ []) ⟨1,34⟩
  let (none,probed) ← IO.ofExcept (((Check.actionCallAt 46 root).run caller).mapError (·.msg))
    | throw <| IO.userError "typed receiver resolved to an action"
  let (_,done) ← IO.ofExcept (((Check.exprAt 46 root none).run probed).mapError (·.msg))
  let cx : BodyLimits.ScanCx := {emptyContext with st := done, key := "caller"}
  let scan := fun st => visit 48 {cx with st} 80 (.value root)
  let .ok () := scan done | throw <| IO.userError "repeated range binder failed to scan"
  for (key,e) in [(lo,lower),(hi,upper)] do
    let some (_,1,_) := done.boundExprs.get? key | throw <| IO.userError "lost first bound unit"
    let dest := endpoint cx key 1
    let some scope := dest.source.get | throw <| IO.userError "missing range writer scope"
    unless dest.key == "writer" && scope.tySubst == writer.tySubst && scope.selfTy? == writer.selfTy? do
      throw <| IO.userError "range endpoint inherited the caller scope"
    let erased := {done with boundExprs := done.boundExprs.erase key}
    let .error ⟨.missingRecord,0,"caller",⟨8,18⟩,_⟩ := scan erased
      | throw <| IO.userError s!"missing bound {key} did not blame the binder"
    let sized := Sizing.ofType {cx with st := erased} 20 .typeDom (.range lo hi)
    let .error .missingRecord := sized.result | throw <| IO.userError "missing range still counted"
    unless sized.targets == (if key == lo then [(lo,16)] else [(lo,16),(hi,16)]) do
      throw <| IO.userError "wrong failing endpoint or remaining budget"
    let clash := {done with monoClash := done.monoClash.insert ("writer",1,e.sp.lo,e.sp.hi)}
    let .error ⟨.limit .siteConflict,1,"writer",loc,_⟩ := scan clash
      | throw <| IO.userError "range endpoint skipped the writer's conflict"
    unless loc == e.sp do throw <| IO.userError "wrong range endpoint conflict span"
  IO.println "Checked repeated callable lookups and typed range bound ownership"

-- Both sides of the action boundary contain a let whose negative
-- method probe checks the receiver before the value pass.
#eval show IO Unit from do
  let read := fun name off =>
    let sp := Span.mk off (off+name.length)
    Expr.mk (.path ⟨[⟨name,sp⟩],sp⟩) sp
  let wrap := fun (e : Expr) =>
    let i := e.sp.hi
    let seq := Expr.mk (.seq [e]) ⟨e.sp.lo-1,i+1⟩
    Expr.mk (.method seq ⟨"len",i+2,i+5⟩ []) ⟨e.sp.lo-1,i+7⟩
  let body := fun (x tail : Expr) =>
    let i := x.sp.lo-4
    let pat := Pattern.mk (.path ⟨[⟨"n",i,i+1⟩],⟨i,i+1⟩⟩) ⟨i,i+1⟩
    Block.mk [.let_ pat none (wrap x) ⟨i-4,x.sp.hi+7⟩] tail ⟨i-5,tail.sp.hi+1⟩
  let call := Expr.mk (.call (read "go" 22) [.mk none (.mk (.bool true) ⟨25,29⟩)]) ⟨22,30⟩
  let enabled := Expr.mk (.call (read "enabled" 14) [.mk none call]) ⟨14,31⟩
  let outer := body enabled (read "n" 40)
  let inner := body (read "b" 70) (read "b" 81)
  let ty := fun i => TypeExpr.mk (.path ⟨[⟨"Bool",i,i+4⟩],⟨i,i+4⟩⟩ []) ⟨i,i+4⟩
  let fn : FnItem := ⟨false,.action,⟨"go",43,45⟩,none,
    [.mk ⟨"b",46,47⟩ (ty 49) ⟨46,53⟩],ty 55,inner,⟨42,83⟩,[]⟩
  let start := {emptyContext.st with
    units := #[default,default], fnDefs := .ofList [("go",(fn,1))]
    callables := .ofList [("go",.action [.bool] .bool)]}
  for mono in [false,true] do
    let init := {start with cur := 1, within := some "go", inMono := mono}
    let (_,ready) ← IO.ofExcept (((Check.bind "b" .bool).run init).mapError (·.msg))
    let (_,callee) ← IO.ofExcept (((Check.stepBlockAt 64 inner .bool).run ready).mapError (·.msg))
    let caller := {callee with cur := 0, within := some "caller", body := start.body}
    let (_,done) ← IO.ofExcept (((Check.stepBlockAt 64 outer .int).run caller).mapError (·.msg))
    let run := fun st => visit 64 {emptyContext with st, key := "caller"} 128 (.block true outer)
    let .ok () := run done | throw <| IO.userError "two repeated receivers failed across enabled"
    let erased := {done with
      resAt := done.resAt.erase (1,70,71)
      monoRes := done.monoRes.erase ("go",1,70,71)}
    let .error ⟨.missingRecord,1,"go",⟨70,71⟩,_⟩ := run erased
      | throw <| IO.userError "replay failed to follow the second receiver into go"
    let earlier := {erased with monoClash := erased.monoClash.insert ("caller",0,14,31)}
    let .error ⟨.limit .siteConflict,0,"caller",⟨14,31⟩,_⟩ := run earlier
      | throw <| IO.userError "later missing argument hid the caller's first conflict"
  IO.println "Checked repeated receivers across an enabled callee and caller-first failure"

end Bindings

#eval show Lean.CoreM Unit from do
  let names := [
    ``BodyLimits.Failure.BindingIssue.excludes, ``BodyLimits.Failure.bindingCases,
    ``BodyLimits.Failure.BindingIssue.rejects, ``drawBinder, ``drawScope, ``drawNat, ``inheritedMethod,
    ``BodyLimits.Failure.AnnotationIssue.excludes, ``BodyLimits.Failure.Accepted.unique,
    ``BodyLimits.Failure.operandsRun, ``BodyLimits.Failure.destinationRun, ``BodyLimits.Failure.drawRun,
    ``RhsLimit.rejects, ``rhsFailure, ``Ordinary.run, ``boundSignature, ``boundRun, ``drawValue,
    ``OperandLimit.rejects, ``operandFailure, ``OperandLimit.stops,
    ``drawOperand, ``boundPattern, ``predicateBinding, ``natBinding,
    ``BodyLimits.Failure.Maps.run, ``BodyLimits.Failure.picksRun,
    ``PickLimit.rejects, ``picksFailure, ``lastPick,
    ``bindingKnown, ``stepKnown, ``suffixKnown, ``RootAt.checkedSuffix, ``RootAt.knownLet,
    ``RecordedSuffix.interval,
    ``RecordedSuffix.statement,
    ``StatementSlot.probesAt,
    ``StatementSlot.ProbedValue.single,
    ``StatementSlot.ProbedValue.body,
    ``StatementSlot.methodPrefix,
    ``StatementSlot.genericPrefix,
    ``StatementSlot.ProbedValue.methodArgument,
    ``StatementSlot.ProbedValue.genericArgument,
    ``StatementSlot.ProbedValue.root,
    ``StatementSlot.ProbedValue.follow,
    ``StatementSlot.negativeReceiver,
    ``MethodVisit.receiverRegion,
    ``StatementSlot.ProbedValue.receiver,
    ``StatementSlot.replay,
    ``BodyHistory.Pass.ClashFrame.same,
    ``BodyHistory.Pass.ClashFrame.trans,
    ``BodyHistory.Pass.Progress.mark,
    ``StatementSlot.Clash.survives,
    ``StatementSlot.Repeated.onPath,
    ``StatementSlot.Repeated.root,
    ``BodyHistory.Slots.atExpected,
    ``StatementSlot.ReplaySlot.here,
    ``StatementSlot.ReplaySlot.join,
    ``StatementSlot.Repeated.region,
    ``StatementSlot.ReplayRegion.root,
    ``StatementSlot.ReplaySlot.wrap,
    ``StatementSlot.ReplaySlot.left,
    ``StatementSlot.ReplaySlot.right,
    ``StatementSlot.ReplayRegion.split,
    ``StatementSlot.TwiceAt.endpoints,
    ``StatementSlot.TwiceAt.onPath,
    ``PathVisit.Form.noteWith, ``PathVisit.Form.note,
    ``PathVisit.Note.selected,
    ``PathVisit.Issue.impossible,
    ``ValueRun.progressOwner,
    ``StatementSlot.ReplayRegion.atValue,
    ``StatementSlot.ReplayRegion.path,
    ``StatementSlot.Replayed.pathRemaining,
    ``StatementSlot.Replayed.pathChild,
    ``Operand.indexExpected,
    ``StatementSlot.checkedBody,
    ``Operand.Single.enclose,
    ``Operand.Single.child,
    ``StatementSlot.Replayed.single,
    ``StatementSlot.Replayed.singlePath,
    ``StatementSlot.Replayed.index,
    ``StatementSlot.Replayed.indexPath,
    ``StatementSlot.ReplaySlot.field,
    ``StatementSlot.Replayed.field,
    ``StatementSlot.Replayed.fieldPath,
    ``Operand.Direct.defaultRun,
    ``Operand.wantBool,
    ``Operand.wantScalar,
    ``Operand.Chain.peel,
    ``Operand.Chain.first,
    ``Operand.Chain.checked,
    ``StatementSlot.ReplaySlot.atValue,
    ``StatementSlot.Clash.later,
    ``StatementSlot.Slice.trans,
    ``StatementSlot.Slice.before,
    ``StatementSlot.Slice.after,
    ``StatementSlot.Slice.finish,
    ``StatementSlot.Slice.sibling,
    ``StatementSlot.Slice.reverse,
    ``StatementSlot.ReplayRegion.slice,
    ``StatementSlot.Piece.full,
    ``StatementSlot.Piece.inner,
    ``StatementSlot.Piece.under,
    ``StatementSlot.Piece.before,
    ``StatementSlot.Piece.after,
    ``StatementSlot.Pieces.before,
    ``StatementSlot.Pieces.context,
    ``StatementSlot.Pieces.reversed,
    ``StatementSlot.Pieces.sibling,
    ``StatementSlot.Pieces.pair,
    ``StatementSlot.Pieces.ordinary,
    ``StatementSlot.Position.descend,
    ``StatementSlot.Spine.visits,
    ``StatementSlot.Spine.logical,
    ``StatementSlot.Spine.arithmetic,
    ``StatementSlot.Spine.top,
    ``StatementSlot.Spine.pieces,
    ``StatementSlot.Pieces.peel,
    ``StatementSlot.Position.typed,
    ``StatementSlot.TwiceAt.replayed,
    ``StatementSlot.Replayed.onPath,
    ``StatementSlot.CheckedPiece.value,
    ``StatementSlot.Replayed.child,
    ``StatementSlot.CheckedPiece.binary,
    ``StatementSlot.Replayed.binaryPath,
    ``Operand.Elements.isolate,
    ``Operand.Same.Search.indices,
    ``Operand.Same.Search.region,
    ``Operand.Same.ordered,
    ``StatementSlot.Slice.item,
    ``StatementSlot.Piece.item,
    ``StatementSlot.searchFrame,
    ``StatementSlot.Piece.same,
    ``StatementSlot.CheckedPiece.setItem,
    ``StatementSlot.Pieces.literalMember,
    ``StatementSlot.Pieces.membership,
    ``StatementSlot.Replayed.membership,
    ``StatementSlot.Replayed.range,
    ``StatementSlot.Replayed.rangePath,
    ``StatementSlot.Replayed.memberPath,
    ``StatementSlot.Replayed.operator,
    ``Operand.Same.setRun,
    ``Operand.Same.seqRun,
    ``Operand.Tuple.order,
    ``Operand.Map.order,
    ``CollectionLiteral.Entry.position,
    ``StatementSlot.Replayed.atSite,
    ``StatementSlot.Replayed.atFrontier,
    ``StatementSlot.CheckedPiece.item,
    ``StatementSlot.Replayed.item,
    ``StatementSlot.Replayed.collectionPath,
    ``StatementSlot.Remaining.methodPath,
    ``StatementSlot.negative,
    ``StatementSlot.Checked.stepLet,
    ``StatementSlot.Checked.stepPath,
    ``Conditions.assignmentPath,
    ``BodyHistory.Slots.afterWrites,
    ``writesDuring,
    ``DispatchGap.impossible,
    ``StatementSlot.splitAt,
    ``StatementSlot.during,
    ``StatementSlot.Inside.costSuffix,
    ``StatementSlot.Inside.keep,
    ``StatementSlot.inputStart,
    ``StatementSlot.inputCost,
    ``StatementSlot.beforeInput,
    ``StatementSlot.Checked.valueLet,
    ``StatementSlot.Checked.guard,
    ``StatementSlot.Checked.matching,
    ``StatementSlot.Checked.descend,
    ``ProbeAt.later,
    ``beforeOwner,
    ``annotationOwner,
    ``probeOwner,
    ``ProbeAt.ownerAt,
    ``ProbeAt.resolved,
    ``ProbeGap.impossible,
    ``Requirements.CallTarget.noFrontier,
    ``letSlot, ``RootAt.typedOrProbe, ``predicateRhs, ``ProbeAt.signature, ``ProbeAt.gap,
    ``BodyHistory.Slots.visitKeys, ``BodyHistory.Slots.sameVisit, ``BodyHistory.Slots.ordinaryExcludes,
    ``BodyHistory.Slots.ordinaryRoot, ``BodyHistory.Slots.fromOrdinarySlot,
    ``RecordedSuffix.recordedGuard, ``RecordedSuffix.typedOrProbe, ``RecordedSuffix.guardRead,
    ``RootAt.recordedSuffix, ``Requirements.StatementPlan.localGap, ``recordedCall,
    ``actionFrontier, ``pureFrontier, ``helperRhs, ``inlineGuard,
    ``BodyHistory.Slots.letSnapshot, ``BodyHistory.Slots.fromResultStmt,
    ``BodyHistory.Index.signatureAt, ``BodyHistory.callableTables,
    ``BodyHistory.Slots.ordinarySuffixRun, ``BodyHistory.Slots.fromOrdinarySuffix,
    ``TailSlot.prefixOf, ``TailSlot.Prefix.keep, ``TailSlot.Prefix.indices, ``RecordedSuffix.returned,
    ``NoOverlap.earlier, ``NoOverlap.atWrite, ``atRecordedSite, ``constantResolutionSites,
    ``MatchSlot.cost, ``MatchSlot.actionSnapshot, ``MatchSlot.valueSnapshot,
    ``MatchSlot.insideAction, ``MatchSlot.insideValue, ``MatchSlot.read, ``expressionTables,
    ``RecordedSuffix.noMatchGap, ``MatchSlot.source, ``RootAt.matchDescent,
    ``BodyHistory.Slots.snapshot, ``NonValue.impossible, ``TailSlot.result,
    ``RecordedSuffix.checkedValue, ``CheckedValue.isValue, ``CheckedValue.noLiteral,
    ``ChildPath.directResult, ``CollectionLiteral.direct, ``CollectionLiteral.uniqueKind,
    ``CollectionLiteral.next, ``CheckedValue.literalEntry, ``RecordedSuffix.literalEntry,
    ``CollectionLiteral.Entry.notEmpty, ``RootAt.noEmptyTail,
    ``BodyHistory.Pass.ResFrame.same, ``BodyHistory.Pass.ResFrame.refl,
    ``BodyHistory.Pass.ResFrame.trans, ``BodyHistory.Pass.ResFrame.ordinary,
    ``BodyHistory.Pass.ResFrame.specialized, ``BodyHistory.Pass.ResFrame.note,
    ``BodyHistory.Pass.ResFrame.Wrote.later, ``BodyHistory.callableInterval,
    ``MatchSlot.actionAfter, ``MatchSlot.valueAfter, ``expressionInterval,
    ``BodyHistory.Slots.modelEntry, ``BodyHistory.Slots.itemRoom, ``BodyHistory.Slots.bodyRoom,
    ``ConstantRows.assignmentItem, ``ConstantRows.Assignment.room,
    ``BodyHistory.RecordingFrame.ordinaryBody, ``BodyHistory.RecordingFrame.ordinaryFrame,
    ``ConstantRows.separate, ``ConstantRows.Assignment.other, ``ConstantRows.Assignment.support,
    ``ConstantRows.Visit.initial, ``ConstantRows.Visit.apart, ``ConstantRows.Visit.otherValues,
    ``ConstantRows.Visit.throughJobs, ``ConstantRows.Visit.beforeValue, ``ConstantRows.Visit.afterValue,
    ``BodyHistory.Pass.uniqueWithConstants, ``ConstantRows.Visit.orderEq,
    ``ConstantRows.Visit.once, ``ConstantRows.Visit.sourceKey,
    ``ConstantRows.Visit.ordinaryStable, ``ConstantRows.Visit.survives,
    ``ConstantRows.Visit.finalTyped, ``ConstantRows.Visit.toDeclared,
    ``ConstantRows.declaredNames,
    ``ConstantRows.setupAway,
    ``BodyHistory.Slots.noteSiteAt,
    ``BodyHistory.Slots.ResolutionWrite.otherItem,
    ``BodyHistory.Slots.ResolutionWrite.assignment,
    ``BodyHistory.Slots.ResolutionWrite.throughAssignments,
    ``BodyHistory.Slots.ResolutionWrite.headers,
    ``BodyHistory.Slots.HeaderSites.Budget.prefix,
    ``BodyHistory.Slots.HeaderSites.Budget.many,
    ``BodyHistory.Slots.HeaderSites.Budget.item,
    ``ConstantRows.Visit.recordingOfDeclared, ``ConstantRows.Visit.recording,
    ``ConstantRows.Visit.location, ``ConstantRows.Visit.sourceRoom,
    ``ConstantRows.Visit.sourceRoomAt, ``ConstantRows.Assignment.roomAt, ``ConstantRows.separateAt,
    ``ConstantRows.Visit.resolutionApart, ``PathVisit.Form.resolutionCost, ``ConstantRows.Visit.pathApart,
    ``ConstantRows.scheduleWithRows, ``ConstantRows.scheduledRows, ``ConstantRows.declarationItem,
    ``ConstantRows.scheduleWithOrigins, ``ConstantRows.scheduledSources, ``ConstantRows.origin,
    ``ConstantRows.schedule, ``ConstantRows.install, ``ConstantRows.declared,
    ``ConstantRows.scheduled, ``ConstantRows.definition, ``ConstantRows.assignment, ``ConstantRows.checked, ``ConstantRows.value,
    ``ConstantRows.passes, ``ConstantRows.Visits.cut, ``ConstantRows.Visits.progress,
    ``ConstantRows.expression, ``ConstantRows.committed,
    ``ConstantRows.Visits.index, ``ConstantRows.Visit.prefixIndex,
    ``ConstantRows.Visit.indices, ``ConstantRows.Visit.later,
    ``ConstantRows.Visits.keepValues, ``ConstantRows.setupSlots,
    ``ConstantRows.Visits.keep, ``ConstantRows.Visit.prefixMode, ``ConstantRows.Visit.active,
    ``ConstantRows.Visit.ordinary, ``ConstantRows.Visit.saved, ``ConstantRows.Visit.typed,
    ``ConstantRows.Visit.nonhole, ``ConstantRows.Visit.noDirectBody,
    ``ConstantRows.Visit.noOrdinaryCharge, ``ConstantRows.Visit.directLookup,
    ``ConstantRows.instanceLookup, ``ConstantRows.Visit.valueLookup, ``ConstantRows.Visit.finalLookup,
    ``ConstantRows.Visit.pathWrite, ``ConstantRows.Visit.pathSelected,
    ``BodyHistory.Pass.installConstants,
    ``BodyHistory.Slots.Outside.plain, ``BodyHistory.Slots.Vacant.same,
    ``BodyHistory.Slots.Vacant.note, ``BodyHistory.Slots.preserveWhen,
    ``BodyHistory.Slots.noteSite, ``BodyHistory.Slots.transferOpen,
    ``BodyHistory.Slots.resolutionOrigin, ``BodyHistory.Slots.resolutionAt,
    ``BodyHistory.Slots.ResolutionWrite.source, ``ConstantRows.Visit.shadowOrigin,
    ``BodyHistory.Slots.Protected.note, ``BodyHistory.Slots.ResolutionWrite.occurrence,
    ``ConstantRows.Visit.resolutionAbsent,
    ``BodyHistory.Slots.Chain.vacant, ``BodyHistory.Slots.ordinaryVacant,
    ``PathVisit.resOwner, ``PathVisit.inDecl, ``PathVisit.constOwner,
    ``PathVisit.innerOwner, ``PathVisit.expectedOwner, ``PathVisit.returns,
    ``PathVisit.afterConst, ``PathVisit.Form.committed, ``PathVisit.selected,
    ``PathVisit.Form.noClash,
    ``NonValue.bodyImpossible, ``ValueRun.full, ``ValueRun.body, ``ValueRun.finish,
    ``PathVisit.Form.innerWrites,
    ``PathVisit.plainWrites, ``PathVisit.genericWrites, ``PathVisit.Form.writes,
    ``Operand.interval, ``Operand.Pair.chain, ``Operand.Pair.left, ``Operand.Pair.right,
    ``Operand.wrap, ``Operand.Region.body, ``Operand.Region.split, ``Operand.Region.checked,
    ``Operand.clear, ``Operand.edgeOf, ``Operand.twoStep, ``Operand.expected, ``Operand.binaryStep, ``Operand.intervalSpine,
    ``Operand.logicalVisits, ``Operand.arithmeticVisits, ``Operand.throughSpine,
    ``ValueRecording.logical, ``ValueRecording.arithmetic, ``ValueRecording.Paired.binary,
    ``Operand.Region.reverse, ``Operand.Region.afterContext, ``Operand.Region.before,
    ``Operand.Region.rightFirst, ``Operand.Region.sibling, ``Operand.Region.pair,
    ``Operand.Region.kept, ``Operand.Region.defaultPair, ``Operand.Region.direct,
    ``Operand.Chain.descend, ``Operand.Chain.throughChain,
    ``Operand.Direct.other, ``ValueRecording.binary,
    ``Operand.recordedPair, ``Operand.rangePair, ``Operand.indexPair,
    ``ValueRecording.membership, ``MemberVisit.source, ``MemberVisit.edgeOf, ``ValueRecording.memberChild,
    ``Operand.Single.region, ``Operand.Single.visit, ``Operand.Single.form, ``Operand.Single.step,
    ``Operand.focusItem, ``Operand.Order.progress, ``Operand.Order.indices, ``Operand.Order.safe,
    ``Operand.Order.select, ``Operand.Elements.walks, ``Operand.Elements.child, ``Operand.Elements.recorded,
    ``Operand.Same.recorded, ``Operand.setItem, ``Operand.seqItem, ``Operand.tupleItem, ``Operand.mapItem,
    ``CollectionLiteral.itemRecording, ``CollectionLiteral.fromEdge,
    ``Conditions.checked, ``Conditions.closeSafe, ``Conditions.closePass, ``Conditions.loopVisits,
    ``Conditions.Probes.valid,
    ``Conditions.Probes.region,
    ``Conditions.arrange,
    ``Conditions.Visits.inactive,
    ``Conditions.Window.trans,
    ``Conditions.Window.inside,
    ``Conditions.Window.region,
    ``Conditions.selectVisit,
    ``Conditions.blockWindow,
    ``Conditions.Entered.under,
    ``Conditions.Inputs.under,
    ``Conditions.sequenceInputs,
    ``Conditions.blockInputs,
    ``Conditions.Entered.value,
    ``Conditions.Inputs.recorded,
    ``Conditions.Form.follow,
    ``Conditions.Chain.coverage,
    ``Conditions.Probes.frame,
    ``Conditions.Window.slice,
    ``Conditions.Entered.piece,
    ``Conditions.Chain.unique,
    ``Conditions.Window.contents,
    ``Conditions.branchContents,
    ``Conditions.blockContents,
    ``StatementSlot.ReplayRegion.piece,
    ``StatementSlot.ReplayRegion.contents,
    ``StatementSlot.Replayed.conditional,
    ``StatementSlot.Replayed.block,
    ``StatementSlot.Replayed.noUnpackGap,
    ``StatementSlot.ReplayedBlock.descend,
    ``StatementSlot.Replayed.branchPath,
    ``ValueArms.Schedule.interval,
    ``ValueArms.entered,
    ``StatementSlot.conflictBeforeMissing,
    ``StatementSlot.Replayed.arm,
    ``StatementSlot.ReplaySlot.scrutinee,
    ``StatementSlot.ReplayRegion.scrutinee,
    ``StatementSlot.Replayed.scrutinee,
    ``StatementSlot.Replayed.matchPath,
    ``ValueRecording.rootSlot,
    ``ValueRun.checkedValue,
    ``RootRecording.checkedValue,
    ``StatementSlot.Replayed.rootAtFrontier,
    ``StatementSlot.Replayed.noRecordGap,
    ``Conditions.Entered.fromBody,
    ``RecordVisit.entered,
    ``RecordVisit.Edge.input,
    ``StatementSlot.CheckedPiece.recordInput,
    ``StatementSlot.Replayed.recordPath,
    ``Conditions.Window.operand,
    ``MethodVisit.receiverWindow,
    ``Arguments.window,
    ``Arguments.entered,
    ``Arguments.methodInput,
    ``Arguments.methodEntered,
    ``Arguments.namedEntered,
    ``StatementSlot.Replayed.method,
    ``StatementSlot.CheckedPiece.methodArgument,
    ``StatementSlot.Replayed.methodPath,
    ``Specialized.entered,
    ``StatementSlot.Replayed.rootOrConflict,
    ``StatementSlot.CheckedPiece.namedArgument,
    ``StatementSlot.CheckedPiece.specializedArgument,
    ``StatementSlot.Replayed.namedPath,
    ``ActionPredicate.Probed.recorded,
    ``ActionPredicate.route,
    ``ActionPredicate.dispatchOf,
    ``ActionPredicate.followInputs,
    ``StatementSlot.ReplayRegion.probe,
    ``StatementSlot.ReplayedProbe.inputs,
    ``StatementSlot.Replayed.predicate,
    ``StatementSlot.Replayed.predicatePath,
    ``Requirements.binderChild,
    ``StatementSlot.Replayed.binderPart,
    ``StatementSlot.Replayed.binderPath,
    ``Requirements.Gaps.pure,
    ``Requirements.Gaps.bind,
    ``Requirements.Gaps.loop,
    ``Requirements.Gaps.branch,
    ``Requirements.Gaps.ask,
    ``Requirements.Gaps.pay,
    ``Requirements.Gaps.limit,
    ``Requirements.Gaps.stopped,
    ``Requirements.invokeGap,
    ``Requirements.fieldGap,
    ``Requirements.methodGap,
    ``Requirements.callGap,
    ``Sizing.missingSource,
    ``Requirements.domainGap,
    ``Requirements.projectGap,
    ``Requirements.mapGap,
    ``Requirements.quantGap,
    ``ChildPath.depthLE,
    ``StatementSlot.Replayed.lookup,
    ``ChildPath.nonliteral,
    ``ChildPath.boundSource,
    ``CompoundLookup.source,
    ``StatementSlot.Replayed.binderFailure,
    ``RootRecording.resolution,
    ``Specialized.targetAfter, ``Specialized.targetEdge, ``ValueRecording.callForm,
    ``Specialized.resolvedTarget,
    ``Specialized.resolvedEdge,
    ``ValueRecording.resolvedName,
    ``ActionPredicate.routeFrom,
    ``ActionPredicate.Origin.resolution,
    ``ActionPredicate.ResolutionOrigin.written,
    ``ActionPredicate.ResolutionOrigin.committed,
    ``ActionPredicate.ResolutionOrigin.noFallback,
    ``StatementSlot.Replayed.resolution,
    ``StatementSlot.Replayed.predicateFrom,
    ``StatementSlot.ProbedValue.rootSlot,
    ``ValueRecording.afterCalls,
    ``StatementSlot.BlockTarget.follow,
    ``StatementSlot.Replayed.descend,
    ``StatementSlot.ProbedValue.descend,
    ``CallRest.afterProbes,
    ``ValueFrontier.afterProbes,
    ``StatementSlot.Inside.input,
    ``StatementSlot.Checked.draw,
    ``StatementSlot.Checked.maps,
    ``StatementSlot.Checked.pick,
    ``StatementSlot.Checked.probeInput,
    ``boundDispatch,
    ``StatementSlot.ProbedValue.boundInputs,
    ``boundChild,
    ``ResultSlot.during,
    ``ResultSlot.Checked.next,
    ``ResultSlot.Checked.returned,
    ``ResultSlot.Checked.head,
    ``ResultSlot.Checked.atStatement,
    ``ResultSlot.Checked.value,
    ``ResultSlot.Checked.child,
    ``RecordedResult.interval,
    ``ProbeScope.atVisit,
    ``ProbeScope.move,
    ``RecordedSuffix.actionSlot,
    ``ProbeScope.noFallback,
    ``ActionSlot.probed,
    ``followBound,
    ``ActionSlot.dispatch,
    ``Conditions.pastScope,
    ``StatementSlot.Checked.matchingFacts,
    ``EnteredAt.scope,
    ``ActionSlot.nested,
    ``ActionBlock.interval,
    ``ActionBlock.statement,
    ``ActionBlock.returned,
    ``StatementSlot.Checked.noIssue,
    ``StatementSlot.Checked.follow,
    ``ActionBlock.follow,
    ``ActionChain.progress,
    ``ActionChain.safe,
    ``ActionSlot.ofBranch,
    ``ActionChain.parts,
    ``ActionChain.flow,
    ``ActionSlot.flow,
    ``ActionFlow.descend,
    ``ActionArms.ordered,
    ``ActionArms.Rows.progress,
    ``ActionArms.Rows.safe,
    ``ActionArms.Rows.select,
    ``ActionSlot.scrutinee,
    ``ActionSlot.arm,
    ``BinderVisit.random,
    ``ActionSlot.random,
    ``BinderVisit.Visits.segment,
    ``BinderVisit.Segment.window,
    ``StatementSlot.mapInputs,
    ``StatementSlot.picked,
    ``BinderVisit.Segment.append,
    ``Choices.walks,
    ``Choices.Arms.segment,
    ``Choices.Body.segment,
    ``Choices.Arms.select,
    ``Choices.checked,
    ``Choices.trace,
    ``Choices.Trace.domain,
    ``Choices.Trace.outcome,
    ``Choices.Trace.arm,
    ``Choices.Trace.pick,
    ``Choices.missing,
    ``ValueFrontier.site,
    ``VisitStart.descend,
    ``Pending.localize,
    ``Conditions.schedule, ``Conditions.countCost, ``Conditions.countPositive,
    ``Conditions.countRoom, ``Conditions.Chain.cost, ``Conditions.Visits.progress,
    ``Conditions.Visits.indices, ``Conditions.Visits.safe, ``Conditions.Visits.select,
    ``Conditions.Scheduled.select, ``Conditions.Region.value, ``Conditions.Chain.covered,
    ``Conditions.covered, ``Conditions.block, ``Conditions.Covered.follow, ``Conditions.reduce,
    ``Conditions.valueSequence, ``Conditions.BlockRecording.children,
    ``Conditions.LetRecording.noIssue, ``Conditions.LetRecording.follow,
    ``Conditions.BlockRecording.descend,
    ``Requirements.Routes.pure, ``Requirements.Routes.bind, ``Requirements.Routes.loop,
    ``Requirements.Routes.ask, ``Requirements.Routes.check, ``Requirements.Routes.pay,
    ``Requirements.Routes.fault, ``Requirements.Routes.stopped, ``Requirements.Routes.branch,
    ``Requirements.invokeChildren, ``Requirements.fieldChildren,
    ``FieldVisit.check, ``FieldVisit.receiver, ``FieldVisit.edgeOf,
    ``Requirements.methodChildren, ``Requirements.rangeLength, ``Requirements.Actual.value,
    ``MethodVisit.check, ``MethodVisit.receiver, ``MethodVisit.edgeOf, ``MethodVisit.lengthPath,
    ``Arguments.FinishAt.here, ``Arguments.FinishAt.trans, ``Arguments.finishAt,
    ``Arguments.order, ``Arguments.Frame.refl, ``Arguments.Frame.trans, ``Arguments.frame,
    ``Arguments.Covers.before, ``Arguments.Covers.read, ``Arguments.Covers.after,
    ``Arguments.Covers.checked, ``Arguments.Covers.failure, ``Arguments.Covers.selfCall,
    ``Arguments.Covers.viaSelf, ``Arguments.Covers.single, ``Arguments.Covers.stopped,
    ``Arguments.Covers.positions, ``Arguments.Covers.branch, ``Arguments.method,
    ``Arguments.walks, ``Arguments.recorded, ``Arguments.methodArgument,
    ``Arguments.Covers.pair, ``Arguments.named, ``Requirements.callChildren,
    ``Arguments.namedArgument, ``Arguments.edgeOf,
    ``Arguments.generic, ``Requirements.genericChildren, ``Specialized.writes,
    ``Specialized.committed, ``Specialized.argument, ``Specialized.edgeOf,
    ``ValueRecording.Named.children,
    ``Arguments.positional, ``Arguments.region, ``Requirements.enabled,
    ``Requirements.stepsTo, ``ActionPredicate.enabled, ``ActionPredicate.steps,
    ``ActionPredicate.first, ``ActionPredicate.both, ``ActionPredicate.reduce,
    ``ActionPredicate.Probe.dispatch, ``ValueRecording.namedOrPredicate,
    ``MethodVisit.receiverOfRun, ``Arguments.fromMethod,
    ``ActionPredicate.direct, ``ActionPredicate.specialized, ``ActionPredicate.method,
    ``ActionPredicate.Probe.inputs, ``ActionPredicate.Probe.follow,
    ``ValueRun.afterBody, ``PathVisit.exprOwner,
    ``ActionPredicate.Origin.written, ``ActionPredicate.Origin.committed,
    ``BodyHistory.Growth.unchanged, ``BodyHistory.Growth.trans, ``BodyHistory.Growth.register,
    ``BodyHistory.Pass.CallFrame.same, ``BodyHistory.Pass.CallFrame.trans, ``BodyHistory.Pass.Effect.calls,
    ``BodyHistory.Pass.Progress.during, ``BodyHistory.Pass.During.refl, ``BodyHistory.Pass.During.trans,
    ``BodyStmt.Calls.Link.same, ``BodyStmt.Calls.Link.trans, ``BodyStmt.Calls.Link.ofEffect,
    ``ActionPredicate.Origin.noFallback,
    ``RecordVisit.trace, ``RecordVisit.Visits.progress, ``RecordVisit.Visits.safe, ``RecordVisit.Visits.select,
    ``RecordVisit.recorded, ``RecordVisit.edgeOf, ``RecordVisit.descend,
    ``PathVisit.inactiveOwner, ``RecordVisit.ShortRun.frame, ``RecordVisit.Visits.ownerEq,
    ``RecordVisit.Visits.shorthand, ``RecordVisit.committedShorthand, ``RecordVisit.noMissingShorthand,
    ``RecordVisit.shorthandAfter, ``RecordVisit.ShortIssue.excludes,
    ``RecordVisit.remainingWith, ``RecordVisit.remaining,
    ``ValueRun.typedBody, ``RecordVisit.tag, ``RecordVisit.Tag.payload, ``RecordVisit.payload,
    ``RecordVisit.fieldsRun, ``RecordVisit.declaration, ``RecordVisit.committedDeclaration,
    ``RecordVisit.declaredFields, ``RecordVisit.noDeclarationGap,
    ``BinderVisit.Visits.append, ``BinderVisit.Visits.finish, ``BinderVisit.valueDomain, ``BinderVisit.domainWant,
    ``BinderVisit.binders, ``BinderVisit.inScope, ``BinderVisit.withBinders, ``BinderVisit.comprehension,
    ``BinderVisit.quantifier, ``BinderVisit.Step.progress, ``BinderVisit.Step.safe, ``BinderVisit.Visits.progress,
    ``BinderVisit.Visits.safe, ``BinderVisit.Visits.select, ``BinderVisit.Step.extract, ``BinderVisit.Uses.cost,
    ``BinderVisit.Uses.room, ``BinderVisit.Schedule.select, ``BinderVisit.CheckedPart.recorded,
    ``BinderVisit.Schedule.domains, ``BinderVisit.collection, ``BinderVisit.quantified,
    ``BinderVisit.mapOrder, ``BinderVisit.map,
    ``Requirements.domainChildren, ``Requirements.domainRecorded,
    ``Requirements.projectChildren, ``Requirements.mapChildren, ``Requirements.quantChildren,
    ``ValueRecording.paired, ``ValueRecording.lookup, ``ValueRecording.descend,
    ``PathVisit.Edge.constantChild, ``ValueRecording.constantDescent,
    ``Requirements.CallTarget.trace, ``Requirements.CallTarget.descend,
    ``StatementSlot.Replayed.throughConstants,
    ``ValueRecording.throughReturns,
    ``BodyHistory.Slots.atIntrinsic, ``BodyHistory.Slots.Write.active,
    ``BodyHistory.Slots.Committed.read, ``InsideValue.intrinsic, ``Operand.intrinsicInterval,
    ``Operand.Region.intrinsic, ``Operand.probe, ``ValueRecording.literalMember,
    ``PathVisit.Form.recorded, ``PathVisit.Form.remaining,
    ``MatchSlot.costOf, ``MatchSlot.separate, ``MatchSlot.wrapInner,
    ``InsideValue.here, ``InsideValue.scrutinee, ``InsideValue.actionScrutinee,
    ``InsideValue.returned, ``RecordedSuffix.valueRecording, ``RecordedSuffix.actionScrutinee,
    ``ValueRecording.checkedValue, ``ValueRecording.scrutinee, ``ValueRecording.arm,
    ``ValueRecording.localGap, ``ValueRecording.progress, ``nestedLiteral,
    ``ValueArms.Schedule.valid, ``ValueArms.Schedule.seeded, ``ValueArms.checked,
    ``ValueArms.ordered, ``ValueArms.Schedule.keeps, ``ValueArms.Steps.progress,
    ``ValueArms.Steps.safe, ``ValueArms.Steps.select, ``ValueArms.separate, ``ValueArms.recorded,
    ``ValueArms.scrutineeGap, ``ValueArms.selected, ``laterSeed,
    ``ActionArms.checked, ``ActionArms.scrutineeGap, ``ActionArms.selected,
    ``PatternReplay.alternatives, ``MatchGap.checked, ``laterConstructor,
    ``PatternReplay.erase, ``PatternReplay.known, ``replayPayload,
    ``ArmPlan.Alternative.trans, ``ArmPlan.traced, ``ArmPlan.Reaches.source, ``ArmPlan.Issue.source,
    ``ArmPlan.AlternativesKnown.or, ``Frontier.actionMatch, ``Frontier.valueMatch,
    ``MatchGap.excludes, ``BranchChild.armSource, ``ControlChild.armSource, ``nestedOrRead,
    ``Requirements.Targets.bind, ``Requirements.Targets.loop, ``Requirements.invokeTargets,
    ``Requirements.callsTargets, ``Requirements.CallForm.targets, ``ChildEdge.callTarget,
    ``ChildPath.state, ``Requirements.StatementPlan.outside, ``ChildPath.last,
    ``Requirements.CallTarget.pure, ``Requirements.CallTarget.probe, ``ChildPath.blockEnd,
    ``VisitStart.origin, ``VisitStart.pending, ``OpenVisit.pending, ``pureCallLeaf, ``nestedActionGuard,
    ``Requirements.unpackMissing, ``resultRead, ``noPureFrontier, ``resultTuple,
    ``predicateTry, ``guardBoundary, ``endpointTry, ``endpointBlock,
    ``BodyLimits.Failure.CallForm.dispatch, ``BodyLimits.Failure.inlineAction,
    ``InlineIssue.rejects, ``inlineFailure, ``DispatchIssue.rejects, ``dispatchFailure,
    ``InlineRest.child, ``InlineChild.passes, ``DispatchRest.child, ``DispatchChild.passes, ``DispatchChild.state,
    ``depthZero, ``blockZero, ``blockSucc, ``ChildEdge.passes, ``ChildEdge.state,
    ``ChildFault.rejects, ``ChildPath.passes, ``ChildLimit.rejects, ``childFailure,
    ``BodyLimits.Failure.choiceRun, ``ControlChild.passes, ``EmptyChoice.rejects,
    ``BodyLimits.Failure.choiceInputsRun, ``BodyLimits.Failure.ChoiceMap.run,
    ``BodyLimits.Failure.choiceOrdinary, ``PickChild.passes, ``PickFault.rejects,
    ``pickCases, ``inputPass, ``inputFailure, ``ControlFault.rejects,
    ``BodyLimits.Failure.singletonRun, ``setRun, ``SetIssue.kinds, ``setPassed, ``setFailed,
    ``typeFailure, ``TypeConflict.excluded, ``wildcardBudget,
    ``Sizing.accounts, ``typedBudget, ``typedEndpoint,
    ``ArmPlan.replayIssue, ``ArmPlan.replaySource,
    ``ArmPlan.orderedRun, ``ArmPlan.matchRun, ``ArmPlan.Issue.kinds, ``ArmPlan.Issue.rejects,
    ``ArmPlan.Reaches.passes, ``ArmPlan.failure, ``ArmPlan.passed, ``orderedLimit,
    ``ValueBranch.run, ``BranchIssue.kinds, ``BranchIssue.rejects,
    ``BranchChild.passes, ``branchFailure, ``valueMatchLimit,
    ``CollectionLiteral.valueRun, ``CollectionLiteral.failure, ``CollectionLiteral.Issue.kinds,
    ``CollectionLiteral.Issue.rejects, ``CollectionLiteral.Entry.passes, ``CollectionLiteral.Entry.state,
    ``secondLiteralEntry,
    ``ValueOperands.Form.run, ``ValueOperands.Edge.passes, ``ValueOperands.Edge.state,
    ``ImmediateLimit.rejects, ``immediateFailure, ``ValueOperands.Fault.rejects, ``ValueOperands.failure, ``bitLeftLimit,
    ``CollectionLiteral.Issue.excludes, ``CollectionLiteral.Entry.checked,
    ``MemberVisit.valueRun, ``MemberVisit.Edge.state, ``MemberVisit.Edge.passes,
    ``MemberVisit.Fault.rejects, ``MemberVisit.failure, ``memberItemLimit,
    ``PathVisit.Form.run, ``PathVisit.resolutionRun, ``PathVisit.Edge.state, ``PathVisit.Edge.passes,
    ``PathVisit.Issue.kinds, ``PathVisit.Issue.rejects, ``PathVisit.failure, ``constantValueLimit,
    ``RecordVisit.ShortIssue.kinds, ``RecordVisit.ShortIssue.rejects, ``RecordVisit.shortFailure,
    ``RecordVisit.RowIssue.kinds, ``RecordVisit.RowIssue.rejects, ``RecordVisit.RowEdge.passes,
    ``RecordVisit.rowFailure, ``RecordVisit.fieldCoverage, ``RecordVisit.LookupIssue.rejects, ``RecordVisit.lookupFailure,
    ``RecordVisit.valueRun, ``RecordVisit.Issue.kinds, ``RecordVisit.Issue.rejects,
    ``RecordVisit.Edge.state, ``RecordVisit.Edge.passes, ``RecordVisit.failure,
    ``spreadLimit,
    ``NonValue.missing, ``remainingValue,
    ``Requirements.Accounts.bind, ``Requirements.Accounts.loop, ``Requirements.Accounts.child,
    ``Requirements.Accounts.layout, ``Requirements.Accounts.budget,
    ``Requirements.invokeRun, ``Requirements.invokeAccounts, ``Requirements.fieldClash,
    ``Requirements.invokeArity, ``Requirements.localCallArity, ``Requirements.fieldArity,
    ``Requirements.getterParams, ``extraGetterParameter,
    ``Requirements.invokeReturn, ``inlineReturnRecorded,
    ``Requirements.Accounts.afterPure, ``Requirements.ReturnFailure.map,
    ``Requirements.callsRun, ``Requirements.callsAccounts,
    ``Requirements.slotAccounts, ``Requirements.sizeAccounts, ``Requirements.testAccounts,
    ``Requirements.domainsRun, ``Requirements.domainsAccounts,
    ``Requirements.projectAccounts, ``Requirements.mapAccounts, ``Requirements.quantAccounts,
    ``Requirements.planAccounts, ``Requirements.valueAccounts, ``Requirements.passed,
    ``emptySetOfLimit, ``fieldConflict, ``quantifiedBody,
    ``Stops.failed, ``Requirements.patternAccounts, ``Requirements.guardAccounts,
    ``Requirements.picksAccounts, ``Requirements.inputAccounts, ``Requirements.assignAccounts,
    ``Requirements.operandPlan, ``Requirements.OperandPlan.accounts,
    ``Requirements.StatementPlan.passed, ``Requirements.stopAccounts,
    ``Frontier.missingRecord, ``ChildRest.missingRecord, ``secondGuardLimit,
    ``ControlRest.missingRecord, ``controlFailure, ``secondArmLimit,
    ``Requirements.inputRun, ``GuardRest.follow, ``OpenVisit.missingRecord, ``nestedCallLimit,
    ``initialGuardTry, ``predicateLetTry, ``nextMapPick,
    ``guardFailure, ``RequestLimit.rejects, ``visitFailure, ``guardReads]
  unless names.eraseDups.length == names.length do
    throwError "duplicate theorem in body visit axiom audit"
  for name in names do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
  IO.println s!"Verified {names.length} body visit axiom reports"

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
