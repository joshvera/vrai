import Pipeline.Surface.Tr.Whole.Records.BodyRecordValueSlot

/-! F0019, #440. Follow a value path to the committed block that
recorded its scrutinee. The actual head and suffix determine the
states on both sides of the selected expression. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyHistory (bindRun scopeRun checkBlock)
open BodyHistory.Slots
open BodyLimits.Occurrence
open BodyStmt (Suffixes StmtReached)

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {x e tail : SExpr} {u b a st : St} {d n : Nat} {s : Span}
  {ss : List SStmt} {act : Bool} {ret : Check.Ty} {w : Option Check.Ty}
  {rs : BodyLimits.RequestRoots st} {Γ : TyEnv} {c : Cx}

private structure SuffixSlot (x : SExpr) (u : St) (ret : Check.Ty) (tail : SExpr)
    (act : Bool) (d : Nat) (b : St) (ss : List SStmt) : Prop where
  cost : ∀ n, Cost x.sp (suffixSites n ss tail) 1
  protect : ∀ {mode n z out}, let k := focus mode x.sp
    State k b → b.record = true → Room x.sp (suffixSites n ss tail) 1 →
    Suffixes d ret tail z act out b ss → State (save k u) z ∧ Recorded k x u

private theorem SuffixSlot.next {stmt : SStmt}
    (slot : SuffixSlot x u ret tail act d a ss)
    (head : (if act then Check.stepStmtAt d stmt else BodyStmt.binding d stmt).run b =
      .ok ((),a)) : SuffixSlot x u ret tail act d b (stmt :: ss) := by
  constructor
  · intro n
    rw [suffixCons]
    exact Cost.seq growsStmt (slot.cost n)
  intro mode n z out k initial active room trace
  rw [suffixCons] at room
  obtain ⟨first,later⟩ := room.split growsStmt (slot.cost n)
  have good := child.stmt (k := k) (fun _ => first.none growsStmt)
  have prior : State k a := by
    cases act with
    | true => exact ((step d).stepStmtAt _ good initial head).1
    | false =>
      cases stmt with
      | require | requireLet => contradiction
      | let_ _ _ _ sp =>
        obtain ⟨_,_,⟨_,_,_,ann,expr,_,pat⟩⟩ := BodyStmt.rhsRun (sp := sp) head
        have h := (optMap good.1 (fun t ok => (step d).tyAt t ok) initial ann).1
        have r := ((step d).exprAt _ _ good.2 h expr).1
        exact ((step d).letPatternAt _ _ _ r pat).1
  cases trace with
  | cons run _ more =>
    rw [head] at run
    cases run
    exact slot.protect prior ((BodyStmt.headEffect head).record.trans active) later more

private theorem SuffixSlot.predicate (slot : ValueSlot x u d b e (some ret)) :
    SuffixSlot x u ret e false d b [] := by
  constructor
  · intro n; rw [suffixNil]; exact slot.cost n
  intro mode n z out k initial active room trace
  rw [suffixNil] at room
  cases trace with
  | value run => exact slot.protect initial active room run

private theorem SuffixSlot.guard (slot : ValueSlot x u d b e (some .bool)) :
    SuffixSlot x u ret tail true (d+1) b (.require e s :: ss) := by
  constructor
  · intro n; rw [suffixCons,statements]; exact Cost.seq (slot.cost n) growsSuffix
  intro mode n z out k initial active room trace
  rw [suffixCons,statements] at room
  obtain ⟨one,rest⟩ := room.split (slot.cost n) growsSuffix
  cases trace with
  | cons _ head later =>
    cases head with
    | guard expr =>
      obtain ⟨h,saved⟩ := slot.protect initial active one expr
      exact ⟨afterSuffix later (rest.none growsSuffix) h,saved⟩

private theorem SuffixSlot.rhs {p : Pattern} {ann : BodyStmt.Ann}
    (slot : ValueSlot x u d a e w)
    (annotation : (ann.mapM (Check.tyAt d)).run b = .ok (w,a)) :
    SuffixSlot x u ret tail false d b (.let_ p ann e s :: ss) := by
  constructor
  · intro n
    rw [suffixCons,statements]
    exact Cost.seq (Cost.seq growsVisit
      (Cost.seq (growsOpt fun _ => growsVisit) (slot.cost n))) growsSuffix
  intro mode n z out k initial active room trace
  rw [suffixCons,statements] at room
  have types := growsOpt (sp := x.sp) (o := ann) (f := fun t => visit n (.ty t))
    fun _ => growsVisit
  obtain ⟨first,rest⟩ := room.split
    (Cost.seq growsVisit (Cost.seq types (slot.cost n))) growsSuffix
  have pair := (first.split growsVisit (Cost.seq types (slot.cost n))).2
  obtain ⟨before,one⟩ := pair.split types (slot.cost n)
  have good : Good k ann := fun _ mem => child.ty (fun _ => (before.none types).opt _ mem)
  have start := (optMap good (fun t ok => (step d).tyAt t ok) initial annotation).1
  have record : a.record = true := by
    cases ann with
    | none => cases annotation; exact active
    | some te =>
      rw [Option.mapM_some,← bind_pure_comp] at annotation
      obtain ⟨_,_,ty,last⟩ := bindRun annotation
      cases last
      exact (((BodyHistory.Pass.step d).tyAt te).run (b := true) ty).record.trans active
  cases trace with
  | cons _ head later =>
    cases head with
    | value read expr pat _ _ =>
      rw [annotation] at read
      cases read
      obtain ⟨h,saved⟩ := slot.protect start record one expr
      have last := ((step d).letPatternAt _ _ _ h pat).1
      exact ⟨afterSuffix later (rest.none growsSuffix) last,saved⟩

-- These are exactly the enclosing forms of a value match on ValuePath.
-- An action may return one through a value check. None is a call probe.
private def Enclosing : ExprKind → Prop
  | .match_ .. | .field .. | .component .. | .tuple .. | .struct .. => True
  | _ => False

private theorem SuffixSlot.returned (slot : ValueSlot x u d a e (some ret))
    (kind : Enclosing e.k)
    (ordinary : match e.k with
      | .any .. | .block .. | .if_ .. | .match_ .. | .random .. => False
      | _ => True)
    (probe : (Check.actionCallAt d e).run b = .ok (none,a)) :
    SuffixSlot x u ret e true (d+1) b [] := by
  have facts : BodyExpr.Ordinary e ∧ b = a := by
    rw [Check.actionCallAt.eq_def] at probe
    cases d with
    | zero => contradiction
    | succ d =>
      unfold BodyExpr.Ordinary
      cases eq : e.k <;> rw [eq] at kind ordinary probe <;> try contradiction
      all_goals exact ⟨trivial,by cases probe; rfl⟩
  obtain ⟨ok,rfl⟩ := facts
  constructor
  · intro n; rw [suffixNil]; exact slot.cost n
  intro mode n z out k initial active room trace
  rw [suffixNil] at room
  cases trace with
  | action run =>
    rcases BodyExpr.stepValue run ok with ⟨_,_,other⟩ | ⟨_,_,first,_,_,_,rfl,traced⟩
    · rw [probe] at other; cases other
    rw [probe] at first
    cases first
    obtain ⟨_,_,_,expr⟩ := traced.continuation
    exact slot.protect initial active room expr

private theorem SuffixSlot.block {q : BodyHistory.Block}
    (slot : SuffixSlot x u q.sig.result tail q.sig.action (checkDepth-1) b ss)
    (body : q.item.body = .mk ss tail s)
    (entered : Check.enter.run q.start = .ok ((),b))
    (plain : q.start.structLets = false)
    (ordinary : q.sig.action = true ∨ q.sig.result = .bool) :
    Cost x.sp (bodySites q.item) 1 ∧ Local q x u := by
  constructor
  · rw [bodySites,body,show checkDepth = (checkDepth-1)+1 from rfl,blockSites]
    exact slot.cost _
  intro mode k initial active room z run
  rw [bodySites,body,show checkDepth = (checkDepth-1)+1 from rfl,blockSites] at room
  have start := (Safe.enter initial entered).1
  have record : b.record = true := by cases entered; exact active
  have off : b.structLets = false := by cases entered; exact plain
  unfold checkBlock at run
  rw [body] at run
  split at run
  · rename_i action
    rw [Check.stepBlock,show checkDepth = (checkDepth-1)+1 from rfl,BodyStmt.stepBlockRun] at run
    obtain ⟨_,_,entry,loop,leave⟩ := scopeRun run
    rw [entered] at entry
    cases entry
    rw [action] at slot
    obtain ⟨last,saved⟩ := slot.protect start record room (BodyStmt.actionSuffixes off loop)
    exact ⟨(Safe.leave last leave).1,saved⟩
  · rename_i value
    obtain ⟨_,_,block,last⟩ := bindRun run
    cases last
    have bool := ordinary.resolve_left value
    rw [bool] at block
    change (Check.block (.mk ss tail s) (some .bool)).run q.start = _ at block
    rw [Check.block,show checkDepth = (checkDepth-1)+1 from rfl,BodyStmt.blockRun] at block
    obtain ⟨_,_,entry,inside,leave⟩ := scopeRun block
    rw [entered] at entry
    cases entry
    obtain ⟨_,_,loop,last⟩ := bindRun inside
    cases last
    rw [Bool.eq_false_iff.mpr value,bool] at slot
    obtain ⟨last,saved⟩ := slot.protect start record room (BodyStmt.valueSuffixes off loop)
    exact ⟨(Safe.leave last leave).1,saved⟩

private theorem SuffixSlot.survives {g model}
    (selected : BodyLimits.roots st = .ok rs)
    (hc : Check.checkModel g model true = .ok st)
    (path : BodyStmt.StmtPath rs tail act d b ss n Γ c)
    (slot : SuffixSlot x u (if act then rs.state else .bool) tail act d b ss) :
    BodyStmt.TypeWrite.Survives c u x.sp := by
  induction path with
  | root entry body =>
    obtain ⟨sig,hit,_⟩ := BodySound.requestedArity entry.requested
    obtain ⟨w,i,q,atQ,key,item,home,same,_,_,entered⟩ := committedVisit hc selected entry hit
    rw [← item] at body
    have signature : q.sig.action = act ∧
        q.sig.result = (if act then rs.state else .bool) := by
      rw [same]
      have req := entry.requested
      cases act with
      | true =>
        rcases req with ⟨_,init,_⟩ | ⟨_,next,_⟩
        · rw [init] at hit; cases hit; exact ⟨rfl,rfl⟩
        · rw [next] at hit; cases hit; exact ⟨rfl,rfl⟩
      | false =>
        obtain ⟨⟨_,test,_,rfl⟩,_⟩ := req
        have call := test.property
        unfold BodyLimits.BooleanAt at call
        rw [call] at hit
        cases hit
        exact ⟨rfl,rfl⟩
    have ordinary : q.sig.action = true ∨ q.sig.result = .bool := by
      rw [signature.1,signature.2]
      cases act <;> simp
    rw [← signature.2,← signature.1] at slot
    obtain ⟨cost,protect⟩ := slot.block body entered (BodyStmt.plainAt atQ) ordinary
    have saved := committed selected atQ cost protect
    obtain ⟨state,unit,owner,_⟩ := BodySound.requestedContext entry.requested
    exact saved.survives state (unit.trans (saved.unit.trans home).symm) (owner.trans key.symm)
  | suffix _ head move ih =>
    change BodyStmt.TypeWrite.Survives (BodyStmt.caller _) u x.sp
    rw [BodyStmt.moveCaller move]
    exact ih (slot.next head)

private theorem fromSite (selected : BodyLimits.roots st = .ok rs)
    (site : StmtReached rs act d b ss tail n Γ c)
    (slot : SuffixSlot x u (if act then rs.state else .bool) tail act d b ss) :
    BodyStmt.TypeWrite.Survives c u x.sp := by
  obtain ⟨_,_,hc⟩ := site.checked
  exact slot.survives selected hc site.path

private theorem throughPath (selected : BodyLimits.roots st = .ok rs)
    (path : ValuePath rs Γ c d b e w n) (kind : Enclosing e.k)
    (slot : ValueSlot x u d b e w) : BodyStmt.TypeWrite.Survives c u x.sp := by
  induction path with
  | predicate site => exact fromSite selected site (.predicate slot)
  | returned site ordinary probe => exact fromSite selected site (.returned slot kind ordinary probe)
  | rhs site annotation => exact fromSite selected site (.rhs slot annotation)
  | guard site => exact fromSite selected site (.guard slot)
  | scrutinee _ _ ih => exact ih trivial slot.scrutinee
  | field _ _ _ ih => exact ih trivial slot.field
  | component _ _ ih => exact ih trivial slot.component
  | firstField _ _ record resolved lookup ih =>
    exact ih trivial (slot.firstField record resolved lookup)
  | element _ _ position earlier ih => exact ih trivial (slot.element position earlier)

/-- The checker checked this scrutinee without an expected type.
The same type is still stored at the caller's key in the final model. -/
theorem valueScrutineeRead {xs : Arms} {v raw result : V} {mid after : St} {τ : Ty}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.match_ e xs) s) w raw mid result after n Γ c τ)
    (expr : (Check.exprAt d e none).run b = .ok (v,u)) :
    c.checkTy e.sp = .ok v.ty := by
  have keep := throughPath selected here.path trivial (ValueSlot.here expr).scrutinee
  obtain ⟨_,read,_,same⟩ := BodyStmt.TypeWrite.agreement expr here.frame.recording keep
  rw [Cx.checkTy,read,same rfl]
  rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
