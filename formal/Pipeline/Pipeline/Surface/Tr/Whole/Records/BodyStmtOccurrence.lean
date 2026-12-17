import Pipeline.Surface.Tr.Whole.Records.BodyDispatch
import Pipeline.Surface.Tr.Whole.Records.BodyStmtInterval

/-! F0019, #440. Recover the committed action, its entry state and the
ordered checks up to a reached statement. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA
open _root_.Surface.Check (St)
open BodyHistory (History At Before)
open BodyLimits (RequestRoots)

variable {g : Graph} {m : String} {st : St} {rs : RequestRoots st}
  {step : Bool} {d n : Nat} {b : St} {xs : List SStmt} {tail : SExpr} {Γ : TyEnv} {c : Cx}

/-- Use the dispatched occurrence selected by the recording replay.
Coverage alone would only give some visit with the requested key. -/
private theorem actionEntry (w : History g m st) (selected : BodyLimits.roots st = .ok rs)
    {r} (entry : BodyEntry.Entry rs true r b c) :
    ∃ i q, At w i q ∧ q.sig.action = true ∧ q.item = r.fn ∧
      Check.enter.run q.start = .ok ((),b) := by
  obtain ⟨start,_,committed,_,_,_,_,entered,_⟩ := entry.block
  obtain ⟨sig,hit,_⟩ := BodySound.requestedArity entry.requested
  obtain ⟨_,_,pos,key⟩ := BodyHistory.callableCoverage w selected hit
  have found := (BodySound.dispatch pos).1
  rw [key] at found
  have replay := BodyHistory.recordingStartOfStable (w := w) (BodyHistory.resolvedInputStability w)
  obtain ⟨i,q,visit,eq,atStart⟩ := BodyEntry.committedOfSource w replay found
  have keep := BodyHistory.declarationPreservation selected visit
  rw [eq] at keep
  have item := (Prod.mk.inj (Option.some.inj (keep.item.symm.trans entry.installed))).1
  rw [BodyEntry.entryUnique committed atStart] at entered
  refine ⟨i,q,visit,?_,item,entered⟩
  have call := keep.callable
  rcases entry.requested with ⟨_,init,_⟩ | ⟨_,next,_⟩
  · rw [init] at call; exact congrArg BodyHistory.Signature.action (Option.some.inj call).symm
  · rw [next] at call; exact congrArg BodyHistory.Signature.action (Option.some.inj call).symm

theorem StmtPath.actionOccurrence (w : History g m st) (selected : BodyLimits.roots st = .ok rs)
    (path : StmtPath rs tail step d b xs n Γ c) (action : step = true) :
    d = checkDepth-1 ∧ ∃ i q ss sp start, At w i q ∧ q.sig.action = true ∧
      q.item.body = .mk ss tail sp ∧ Check.enter.run q.start = .ok ((),start) ∧
      Before (checkDepth-1) start ss b xs := by
  revert action
  induction path with
  | root entry body =>
    rintro rfl
    obtain ⟨i,q,visit,act,item,entered⟩ := actionEntry w selected entry
    rw [← item] at body
    exact ⟨rfl,i,q,_,_,_,visit,act,body,entered,.here⟩
  | suffix _ head _ ih =>
    intro action
    obtain ⟨depth,i,q,ss,sp,start,visit,act,body,entered,before⟩ := ih action
    rw [action,depth] at head
    exact ⟨depth,i,q,ss,sp,start,visit,act,body,entered,.next before head⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
