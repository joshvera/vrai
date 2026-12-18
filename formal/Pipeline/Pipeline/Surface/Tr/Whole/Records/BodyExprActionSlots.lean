import Pipeline.Surface.Tr.Whole.Records.BodySlotCommitted
import Pipeline.Surface.Tr.Whole.Records.BodyStmtOccurrence

/-! F0019, #440. Keep a type slot from an action suffix through the rest
of the block and the remaining visits of the selected recording. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots BodyLimits.Occurrence
open BodyStmt (Suffixes)

variable {b u : St} {d n : Nat} {xs : List SStmt} {x tail : SExpr} {sp : Span} {v : V}

/-- The selected expression costs one occurrence. Its recorded type
survives the remaining statements and the tail in the same action. -/
private def SavedSuffix (n d : Nat) (x : SExpr) (u b : St) (xs : List SStmt) (tail : SExpr) : Prop :=
  Cost x.sp (suffixSites n xs tail) 1 ∧
  ∀ {mode : Mode} {z ret},
    Suffixes d ret tail z true none b xs →
    State (focus mode x.sp) b → b.record = true →
    Room x.sp (suffixSites n xs tail) 1 →
    State (save (focus mode x.sp) u) z ∧ Recorded (focus mode x.sp) x u

private theorem saveGuard (run : (Check.exprAt d x (some .bool)).run b = .ok (v,u)) :
    SavedSuffix n (d+1) x u b (.require x sp :: xs) tail := by
  constructor
  · rw [suffixCons,statements]
    exact Cost.seq (costRoot n x) growsSuffix
  intro mode z ret trace h active room
  rw [suffixCons,statements] at room
  obtain ⟨node,rest⟩ := room.split (costRoot n x) growsSuffix
  have saved : Recorded (focus mode x.sp) x u :=
    ⟨atExpression h ⟨rfl,rfl⟩ rfl rfl node
      (fun r => (expectedResult r).1) run, d,_,b,v,active,run⟩
  cases trace with
  | cons _ head more =>
    cases head with
    | guard test =>
      rw [run] at test
      cases test
      exact ⟨afterSuffix more (rest.none growsSuffix) saved.atNode,saved⟩

/-- Each earlier statement is disjoint from the selected occurrence.
Transport its empty slot to the start of the selected suffix. -/
private theorem savePrefix {start ss} (prefixRun : Before d start ss b xs)
    (later : SavedSuffix n d x u b xs tail) : SavedSuffix n d x u start ss tail := by
  induction prefixRun with
  | here => exact later
  | next _ head ih =>
    apply ih
    constructor
    · rw [suffixCons]
      exact Cost.seq growsStmt later.1
    intro mode z ret trace h active room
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
    (saved : SavedSuffix (checkDepth-1) (checkDepth-1) x u start ss tail) :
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

private theorem committedAction (w : History g model st) (selected : BodyLimits.roots st = .ok rs)
    (path : BodyStmt.StmtPath rs tail true d b xs fuel Γ c)
    (saved : SavedSuffix (checkDepth-1) d x u b xs tail) :
    ∃ i q, At w i q ∧ Committed q x u st := by
  obtain ⟨rfl,i,q,ss,site,start,visit,act,body,entered,prev⟩ := path.actionOccurrence w selected rfl
  obtain ⟨cost,localRun⟩ := saveAction act (BodyStmt.plainAt visit) body entered (savePrefix prev saved)
  exact ⟨i,q,visit,committed selected visit cost localRun⟩

/-- The guard is checked as a Boolean in the action selected by
the actual statement path, including after a binding prefix. -/
theorem committedGuard (w : History g model st) (selected : BodyLimits.roots st = .ok rs)
    (path : BodyStmt.StmtPath rs tail true (d+1) b (.require x sp :: xs) fuel Γ c)
    (run : (Check.exprAt d x (some .bool)).run b = .ok (v,u)) :
    ∃ i q, At w i q ∧ Committed q x u st :=
  committedAction w selected path (saveGuard run)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
