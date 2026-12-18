import Pipeline.Surface.Tr.Whole.Records.BodyRecordGuardLocals
import Pipeline.Surface.Tr.Whole.Records.BodyReceiverReplay

/-! F0019, #440. Action classification before a free shorthand.
Recover the input to a negative probe without assuming the translator
also took the value branch. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyStmt (StmtPath scanCx)
open BodyLimits (ScanCx)
open BodyLayout BodyLayout.StatementSlot
open BodyHistory (At History)

variable {st b z : St} {rs : BodyLimits.RequestRoots st} {g : Graph} {model : String}
  {c : Cx} {sc : ScanCx} {tail e : SExpr} {ss : List SStmt} {d n : Nat} {Γ : TyEnv}

/-- The prefix ends at precisely the state indexed by StmtPath. -/
private theorem appendHead {start u stmt prior}
    (pre : TailSlot.Prefix d true b start prior)
    (head : (Check.stepStmtAt d stmt).run b = .ok ((),u)) :
    TailSlot.Prefix d true u start (prior ++ [stmt]) := by
  induction pre with
  | here => exact .next head .here
  | next first _ ih => exact .next first ih

theorem actionPrefix
    (hc : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs)
    (path : StmtPath rs tail true d b ss n Γ c) :
    d = checkDepth-1 ∧ c.st = st ∧ ∃ w : History g model st, ∃ j q start prior sp,
      At w j q ∧ q.key = c.key ∧ q.start.cur = c.unit ∧ q.sig.action = true ∧
      q.item.body = .mk (prior ++ ss) tail sp ∧
      Check.enter.run q.start = .ok ((),start) ∧ TailSlot.Prefix d true b start prior := by
  induction path with
  | root entry body =>
    obtain ⟨sig,hit,_⟩ := BodySound.requestedArity entry.requested
    obtain ⟨_,_,_,atQ,key,item,home,same,_,_,enter⟩ := committedVisit hc selected entry hit
    obtain ⟨state,unit,owner,_⟩ := BodySound.requestedContext entry.requested
    refine ⟨rfl,state,_,_,_,_,[],_,atQ,key.trans owner.symm,home.trans unit.symm,?_,
      by rw [item,body]; rfl,enter,.here⟩
    rw [same]
    rcases entry.requested with ⟨_,init,_⟩ | ⟨_,next,_⟩
    · rw [init] at hit; cases hit; rfl
    · rw [next] at hit; cases hit; rfl
  | suffix _ head move ih =>
    obtain ⟨depth,state,_,_,_,_,prior,sp,atQ,key,home,act,body,enter,pre⟩ := ih
    have same := BodyStmt.moveCaller move
    refine ⟨depth,(congrArg Cx.st same).trans state,_,_,_,_,prior ++ [_],sp,atQ,
      key.trans (congrArg Cx.key same).symm,home.trans (congrArg Cx.unit same).symm,
      act,?_,enter,appendHead pre head⟩
    simpa only [List.append_assoc,List.singleton_append] using body

open BodyHistory BodyHistory.Slots

/-- Protect a child of the actual statement even when the target classified
the statement differently. No action-dispatch equation is needed. -/
theorem actionSaved {stmt x u}
    (hc : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs)
    (path : StmtPath rs tail true d b (stmt :: ss) n Γ c)
    (ctx : sc.toCx = scanCx c) (site : Inside d true b stmt x u) :
    Saved sc u x.sp := by
  obtain ⟨depth,state,_,_,_,_,prior,_,visit,key,home,act,body,enter,pre⟩ :=
    actionPrefix hc selected path
  subst d
  obtain ⟨cost,localRun⟩ := fromOrdinarySuffix (u := u) (e := x) (BodyStmt.plainAt visit)
    (ordinaryRoot (.inl act)) body enter
    (site.costSuffix (before := prior) (after := ss) (tail := tail)) (by
      intro mode k h active room a v trace
      rw [act] at trace
      exact site.keep pre h active room trace)
  have keep := committed selected visit cost localRun
  have state' : sc.st = st := (congrArg Cx.st ctx).trans state
  have unit := home.trans (congrArg Cx.unit ctx).symm
  have owner := key.trans (congrArg Cx.key ctx).symm
  refine ⟨keep.typed.active,keep.survives state' (keep.unit.trans unit).symm owner.symm,?_⟩
  intro off p _
  rw [← owner,state']
  exact keep.noShadow off p

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
