import Pipeline.Surface.Tr.Whole.Records.BodyExprNested
import Pipeline.Surface.Tr.Whole.Records.BodyStmtOccurrence

/-! F0019, #440. Keep a type slot from an action suffix through the rest
of the block and the remaining visits of the selected recording. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots BodyLimits.Occurrence
open BodyStmt (Suffixes)

variable {b u : St} {d n : Nat} {xs : List SStmt} {x tail : SExpr} {sp : Span}

/-- The selected expression costs one occurrence. Its recorded type
survives the remaining statements and the tail in the same action. -/
private def SavedSuffix (n d : Nat) (ret : Check.Ty) (x : SExpr) (u b : St)
    (xs : List SStmt) (tail : SExpr) : Prop :=
  Cost x.sp (suffixSites n xs tail) 1 ∧
  ∀ {mode : Mode} {z},
    Suffixes d ret tail z true none b xs →
    State (focus mode x.sp) b → b.record = true →
    Room x.sp (suffixSites n xs tail) 1 →
    State (save (focus mode x.sp) u) z ∧ Recorded (focus mode x.sp) x u

private theorem saveGuard {ret e} (p : Nested d b e (some .bool) x u) :
    SavedSuffix n (d+1) ret x u b (.require e sp :: xs) tail := by
  constructor
  · rw [suffixCons,statements]
    exact Cost.seq (p.cost n) growsSuffix
  intro mode z trace h active room
  rw [suffixCons,statements] at room
  obtain ⟨node,rest⟩ := room.split (p.cost n) growsSuffix
  cases trace with
  | cons _ head more =>
    cases head with
    | guard test =>
      obtain ⟨after,saved⟩ := p.keep h active node test
      exact ⟨afterSuffix more (rest.none growsSuffix) after,saved⟩

/-- A missed action call resumes ordinary value checking at the probe output. -/
theorem returnedValue {a ret z} (ordinary : Ordinary x)
    (miss : (Check.actionCallAt d x).run b = .ok (none,a))
    (finish : (Check.stepAt (d+1) x ret).run b = .ok ((),z)) :
    ∃ y, (Check.exprAt d x (some ret)).run a = .ok (y,z) := by
  rcases stepValue finish ordinary with ⟨_,_,hit⟩ | ⟨_,_,test,_,_,_,rfl,checked⟩
  · rw [miss] at hit; cases hit
  rw [miss] at test
  cases test
  obtain ⟨_,_,_,rhs⟩ := checked.continuation
  exact ⟨_,rhs⟩

/-- The selected occurrence can be below the returned expression.
A receiver probe may change the state before the actual value check. -/
private theorem saveReturn {a ret e} (ordinary : Ordinary e)
    (miss : (Check.actionCallAt d e).run b = .ok (none,a))
    (p : Nested d a e (some ret) x u) :
    SavedSuffix n (d+1) ret x u b [] e := by
  constructor
  · rw [suffixNil]; exact p.cost n
  intro mode z trace h active room
  rw [suffixNil] at room
  have prior := p.probe room h miss
  have flag := (((Pass.step d).actionCallAt e).run (b := true) miss).record.trans active
  cases trace with
  | action finish =>
    obtain ⟨_,rhs⟩ := returnedValue ordinary miss finish
    exact p.keep prior flag room rhs

/-- Each earlier statement is disjoint from the selected occurrence.
Transport its empty slot to the start of the selected suffix. -/
private theorem savePrefix {start ss ret} (prefixRun : Before d start ss b xs)
    (later : SavedSuffix n d ret x u b xs tail) : SavedSuffix n d ret x u start ss tail := by
  induction prefixRun with
  | here => exact later
  | next _ head ih =>
    apply ih
    constructor
    · rw [suffixCons]
      exact Cost.seq growsStmt later.1
    intro mode z trace h active room
    rw [suffixCons] at room
    obtain ⟨first,rest⟩ := room.split growsStmt later.1
    have prior := ((Slots.step d).stepStmtAt _ (child.stmt fun _ => first.none growsStmt) h head).1
    have flag := (((Pass.step d).stepStmtAt _).run (b := true) head).record.trans active
    cases trace with
    | cons run _ more =>
      simp only [↓reduceIte,head] at run
      cases run
      exact later.2 more prior flag rest

variable {st : St} {rs : BodyLimits.RequestRoots st} {g : Graph} {model : String}
  {c : Cx} {Γ : TyEnv} {fuel : Nat}

private theorem saveAction {q : BodyHistory.Block} {ss start site}
    (action : q.sig.action = true) (plain : q.start.structLets = false)
    (body : q.item.body = .mk ss tail site)
    (entered : Check.enter.run q.start = .ok ((),start))
    (saved : SavedSuffix (checkDepth-1) (checkDepth-1) q.sig.result x u start ss tail) :
    Cost x.sp (bodySites q.item) 1 ∧ Local q x u := by
  constructor
  · rw [bodySites,body,show checkDepth = (checkDepth-1)+1 from rfl,blockSites]
    exact saved.1
  intro mode k h active room z run
  rw [bodySites,body,show checkDepth = (checkDepth-1)+1 from rfl,blockSites] at room
  have initial := (Safe.enter h entered).1
  have flag : start.record = true := by cases entered; exact active
  have off : start.structLets = false := by cases entered; exact plain
  unfold checkBlock at run
  rw [body,ite_eq_left action,Check.stepBlock,show checkDepth = (checkDepth-1)+1 from rfl,
    BodyStmt.stepBlockRun] at run
  obtain ⟨_,_,enter,loop,left⟩ := scopeRun run
  rw [entered] at enter
  cases enter
  obtain ⟨final,recorded⟩ := saved.2 (BodyStmt.actionSuffixes off loop) initial flag room
  exact ⟨(Safe.leave final left).1,recorded⟩

/-- For a returned value the expected type matters. Identify it from
the declaration at the committed key, for both init and next. -/
private theorem actionOrigin (w : History g model st) (selected : BodyLimits.roots st = .ok rs)
    {act} (path : BodyStmt.StmtPath rs tail act d b xs fuel Γ c) (action : act = true) :
    d = checkDepth-1 ∧ ∃ i q ss sp start, At w i q ∧ q.sig.action = true ∧
      q.sig.result = rs.state ∧ q.item.body = .mk ss tail sp ∧
      Check.enter.run q.start = .ok ((),start) ∧ Before (checkDepth-1) start ss b xs := by
  revert action
  induction path with
  | root entry body =>
    rintro rfl
    obtain ⟨i,q,visit,act,item,enter⟩ := BodyStmt.actionEntry w selected entry
    rw [← item] at body
    refine ⟨rfl,i,q,_,_,_,visit,act,?_,body,enter,.here⟩
    obtain ⟨_,_,_,_,owner,_,_,entered,_⟩ := entry.block
    have within {a b : St} (run : Check.enter.run a = .ok ((),b)) :
        b.within = a.within := by cases run; rfl
    have key := Option.some.inj (visit.owner.symm.trans
      ((within enter).symm.trans ((within entered).trans owner)))
    have call := (declarationPreservation selected visit).callable
    rw [key] at call
    rcases entry.requested with ⟨_,init,_⟩ | ⟨_,next,_⟩
    · rw [init] at call
      exact congrArg Signature.result (Option.some.inj call).symm
    · rw [next] at call
      exact congrArg Signature.result (Option.some.inj call).symm
  | suffix _ head _ ih =>
    intro action
    obtain ⟨depth,i,q,ss,sp,start,visit,act,result,body,enter,prev⟩ := ih action
    rw [action,depth] at head
    exact ⟨depth,i,q,ss,sp,start,visit,act,result,body,enter,.next prev head⟩

private theorem committedAction (w : History g model st) (selected : BodyLimits.roots st = .ok rs)
    (path : BodyStmt.StmtPath rs tail true d b xs fuel Γ c)
    (saved : SavedSuffix (checkDepth-1) d rs.state x u b xs tail) :
    ∃ i q, At w i q ∧ Committed q x u st := by
  obtain ⟨rfl,i,q,ss,site,start,visit,act,result,body,entered,prev⟩ := actionOrigin w selected path rfl
  rw [← result] at saved
  obtain ⟨cost,localRun⟩ := saveAction act (BodyStmt.plainAt visit) body entered (savePrefix prev saved)
  exact ⟨i,q,visit,committed selected visit cost localRun⟩

/-- The guard is checked as a Boolean in the action selected by
the actual statement path, including after a binding prefix. -/
theorem committedGuard {e} (w : History g model st) (selected : BodyLimits.roots st = .ok rs)
    (path : BodyStmt.StmtPath rs tail true (d+1) b (.require e sp :: xs) fuel Γ c)
    (p : Nested d b e (some .bool) x u) :
    ∃ i q, At w i q ∧ Committed q x u st :=
  committedAction w selected path (saveGuard p)

theorem committedReturn {a e} (w : History g model st) (selected : BodyLimits.roots st = .ok rs)
    (path : BodyStmt.StmtPath rs e true (d+1) b [] fuel Γ c)
    (ordinary : Ordinary e) (miss : (Check.actionCallAt d e).run b = .ok (none,a))
    (p : Nested d a e (some rs.state) x u) :
    ∃ i q, At w i q ∧ Committed q x u st :=
  committedAction w selected path (saveReturn ordinary miss p)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
