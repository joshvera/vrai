import Pipeline.Surface.Tr.Whole.Records.BodyDispatch
import Pipeline.Surface.Tr.Whole.Records.BodyStmtTypes

/-! F0019, #440, ICR 6. Select the checker state immediately after the
expected-value check. A later type lookup is not an occurrence witness. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyHistory (History At pick)
open BodyLimits (RequestRoots)

/-- Follow the same ordered heads as Suffixes. A successful action probe
and a draw check no RHS expression at the span of the enclosing call. -/
inductive SlotInSuffix (e : SExpr) (u : St) (ret : Check.Ty) (tail : SExpr) :
    Bool → Nat → St → List SStmt → Prop where
  | value {d b p ann sp xs w a v}
      (annotation : (ann.mapM (Check.tyAt d)).run b = .ok (w,a))
      (rhs : (Check.exprAt d e w).run a = .ok (v,u)) :
      SlotInSuffix e u ret tail false d b (.let_ p ann e sp :: xs)
  | step {d b p ann sp xs w a z v}
      (ordinary : ∀ path fn name arg, e.k = .call (.mk (.path path) fn) [.mk name arg] →
        Check.pathText path ≠ "one_of")
      (annotation : (ann.mapM (Check.tyAt d)).run b = .ok (w,a))
      (probe : (Check.actionCallAt d e).run a = .ok (none,z))
      (rhs : (Check.exprAt d e w).run z = .ok (v,u)) :
      SlotInSuffix e u ret tail true (d+1) b (.let_ p ann e sp :: xs)
  | matching {d b p sp xs v}
      (rhs : (Check.exprAt d e none).run b = .ok (v,u)) :
      SlotInSuffix e u ret tail true (d+1) b (.requireLet p e sp :: xs)
  | result {d b v} (same : tail = e)
      (run : (Check.exprAt d tail (some ret)).run b = .ok (v,u)) :
      SlotInSuffix e u ret tail false d b []
  | next {step d b a stmt xs}
      (head : (if step then Check.stepStmtAt d stmt else binding d stmt).run b = .ok ((),a))
      (rest : SlotInSuffix e u ret tail step d a xs) :
      SlotInSuffix e u ret tail step d b (stmt :: xs)

/-- The suffix belongs to this visit, with the actual return type and
scope entry. The state u precedes the pattern, suffix and scope exit. -/
def SlotInBlock (q : BodyHistory.Block) (e : SExpr) (u : St) : Prop :=
  ∃ xs tail sp b a v t, q.item.body = .mk xs tail sp ∧
    Check.enter.run q.start = .ok ((),b) ∧
    Suffixes (checkDepth-1) q.sig.result tail a q.sig.action v b xs ∧
    SlotInSuffix e u q.sig.result tail q.sig.action (checkDepth-1) b xs ∧
    Check.leave.run a = .ok ((),t)

variable {g : Graph} {model : String} {st b u z : St} {rs : RequestRoots st}
  {step : Bool} {d n : Nat} {xs : List SStmt} {e tail : SExpr} {Γ : TyEnv} {c : Cx}
  {q : BodyHistory.Block} {i : Nat}

theorem slotInBlock (w : History g model st) (visit : At w i q)
    (mode : q.sig.action = true ∨ q.sig.result = .bool)
    {sp} (body : q.item.body = .mk xs tail sp) (enter : Check.enter.run q.start = .ok ((),b))
    (slot : SlotInSuffix e u q.sig.result tail q.sig.action (checkDepth-1) b xs) :
    SlotInBlock q e u := by
  obtain ⟨ys,f,s,y,a,v,t,eq,h,run,exit⟩ := (traceBlock visit).ordinary mode
  rw [body] at eq
  cases eq
  rw [enter] at h
  cases h
  exact ⟨_,_,_,_,_,_,_,body,enter,run,slot,exit⟩

private theorem chosen (w : History g model st) (selected : BodyLimits.roots st = .ok rs)
    {r} (entry : BodyEntry.Entry rs step r b c) :
    ∃ i q, pick w.source r.key = .ok q ∧ At w i q ∧ q.item = r.fn ∧
      q.sig.action = step ∧ q.sig.result = (if step then rs.state else .bool) ∧
      Check.enter.run q.start = .ok ((),b) := by
  obtain ⟨start,_,committed,_,_,_,_,entered,_⟩ := entry.block
  obtain ⟨sig,hit,_⟩ := BodySound.requestedArity entry.requested
  obtain ⟨_,_,pos,key⟩ := BodyHistory.callableCoverage w selected hit
  have found := (BodySound.dispatch pos).1
  rw [key] at found
  obtain ⟨i,q,picked,visit,eq⟩ := BodyHistory.pickRun w found
  have keep := BodyHistory.declarationPreservation selected visit
  rw [eq] at keep
  have item := (Prod.mk.inj (Option.some.inj (keep.item.symm.trans entry.installed))).1
  have replay := committed.atEntry
  rw [BodyEntry.entryAt,BodyEntry.Recording.input,BodyHistory.okBind,
    ← BodyHistory.recordingStartOfStable (w := w) (BodyHistory.resolvedInputStability w),
    picked,BodyHistory.okBind] at replay
  cases replay
  refine ⟨i,q,picked,visit,item,?_,?_,entered⟩
  all_goals
    have call := keep.callable
    have req := entry.requested
    cases step with
    | true =>
      rcases req with ⟨_,init,_⟩ | ⟨_,next,_⟩
      · rw [init] at call
        rw [← Option.some.inj call] <;> rfl
      · rw [next] at call
        rw [← Option.some.inj call] <;> rfl
    | false =>
      obtain ⟨⟨_,test,_,rfl⟩,_⟩ := req
      have sig := test.property
      unfold BodyLimits.BooleanAt at sig
      rw [sig] at call
      rw [← Option.some.inj call] <;> rfl

/-- Recording starts with struct lets disabled. Both sorts of head
preserve that mode even when they instantiate a callable. -/
theorem StmtReached.plain (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs step d b xs tail n Γ c) : b.structLets = false := by
  obtain ⟨_,_,hc⟩ := here.checked
  obtain ⟨w⟩ := BodyHistory.checkedHistory hc
  have path := here.path
  clear here
  induction path with
  | root entry _ =>
    obtain ⟨_,_,_,visit,_,_,_,entered⟩ := chosen w selected entry
    cases entered
    exact plainAt visit
  | suffix _ head _ ih => exact (headEffect head).structLets.trans ih

/-- Every target move preserves the original recording context. The
checker prefix itself is recovered from the ordered head equations. -/
theorem StmtPath.slot (w : History g model st) (selected : BodyLimits.roots st = .ok rs)
    (path : StmtPath rs tail step d b xs n Γ c)
    (slot : SlotInSuffix e u (if step then rs.state else .bool) tail step d b xs) :
    ∃ r a i q, BodyEntry.Requested rs q.sig.action r a ∧ pick w.source r.key = .ok q ∧
      At w i q ∧ SlotInBlock q e u ∧ caller c = caller a := by
  induction path with
  | @root r b c xs sp Γ entry body =>
    obtain ⟨i,q,found,visit,item,act,ret,enter⟩ := chosen w selected entry
    rw [← item] at body
    refine ⟨r,c,i,q,act.symm ▸ entry.requested,found,visit,slotInBlock w visit (by rw [act,ret]; cases step <;> simp) body enter ?_,rfl⟩
    rwa [act,ret]
  | suffix _ head move ih =>
    obtain ⟨r,a,i,q,req,found,visit,hit,eq⟩ := ih (.next head slot)
    exact ⟨r,a,i,q,req,found,visit,hit,(moveCaller move).trans eq⟩

theorem SlotInSuffix.returned {v}
    (run : (values d (some .bool) xs tail).run b = .ok (v,u)) :
    SlotInSuffix tail u .bool tail false d b xs := by
  induction xs generalizing b with
  | nil => exact .result rfl run
  | cons stmt xs ih =>
    obtain ⟨_,head,rest⟩ := valuesCons run
    exact .next head (ih rest)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
