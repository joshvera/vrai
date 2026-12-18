import Pipeline.Surface.Tr.Whole.Records.BodyVisitFailure
import Pipeline.Surface.Tr.Whole.Records.BodyStmtCommitted
import Pipeline.Surface.Tr.Whole.Records.BodySlotCommitted

/-! F0019, #440. Recover guard scrutinees from the actual checker
visit. This proof also applies on the error side of the body scan. -/

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyLimits (Root RequestRoots roots)
open BodyLimits.Failure (rootCx draw?)
open BodyHistory (Before)
open BodyStmt (Suffixes SlotInSuffix SlotInBlock)

variable {g : Graph} {m : String} {st : Check.St} {rs : RequestRoots st}
  {r : Root} {i : Nat} {step : Bool} {before after : List SStmt}
  {tail e : SExpr} {pat : _root_.Surface.Pattern} {s sp : Span}

private theorem prepend {d b mid a stmt xs rest}
    (head : (Check.stepStmtAt d stmt).run b = .ok ((),mid))
    (prev : Before d mid xs a rest) : Before d b (stmt :: xs) a rest := by
  induction prev with
  | here => exact .next .here head
  | next _ h ih => exact .next ih h

/-- Keep both the slot used by ICR 6 and the checker prefix used by ICR 5.
Neither depends on scanning this suffix successfully. -/
theorem matchingSlot {d z v b ret}
    (run : Suffixes (d+1) ret tail z step v b (before ++ .requireLet pat e s :: after)) :
    step = true ∧ ∃ a u y ip z',
      SlotInSuffix e u ret tail step (d+1) b (before ++ .requireLet pat e s :: after) ∧
      BodyHistory.Before (d+1) b (before ++ .requireLet pat e s :: after)
        a (.requireLet pat e s :: after) ∧
      (Check.exprAt d e none).run a = .ok (y,u) ∧
      (Check.patternAt d pat y.ty none).run u = .ok (ip,z') := by
  induction before generalizing b with
  | nil =>
    cases run with
    | cons _ head _ =>
      cases head with
      | matching expr checked _ => exact ⟨rfl,_,_,_,_,_,.matching expr,.here,expr,checked⟩
  | cons stmt xs ih =>
    cases run with
    | cons head _ rest =>
      obtain ⟨rfl,a,u,y,ip,z',slot,prev,expr,checked⟩ := ih rest
      refine ⟨rfl,a,u,y,ip,z',.next head slot,?_,expr,checked⟩
      exact prepend head prev

/-- Keep the exact negative probe state when the checker reads a value.
A positive probe instead identifies the original action suffix. -/
theorem letSlot {d z v b ret}
    (run : Suffixes (d+1) ret tail z step v b (before ++ .let_ pat ann e s :: after))
    (plain : step = true → draw? e = none) :
    (∃ u, SlotInSuffix e u ret tail step (d+1) b (before ++ .let_ pat ann e s :: after)) ∨
    (step = true ∧ ∃ a u w call last,
      Before (d+1) b (before ++ .let_ pat ann e s :: after) a (.let_ pat ann e s :: after) ∧
      (ann.mapM (Check.tyAt d)).run a = .ok (w,u) ∧
      (Check.actionCallAt d e).run u = .ok (some call,last)) := by
  induction before generalizing b with
  | nil =>
    cases run with
    | cons _ head _ =>
      cases head with
      | value read rhs _ _ _ => exact .inl ⟨_,.value read rhs⟩
      | step read intro _ =>
        have noDraw : ∀ path fn name arg, e.k = .call (.mk (.path path) fn) [.mk name arg] →
            Check.pathText path ≠ "one_of" := by
          intro path fn name arg shape key
          have miss := plain rfl
          simp [draw?,shape,key] at miss
        cases intro with
        | value neg rhs _ => exact .inl ⟨_,.step noDraw read neg rhs⟩
        | choice draw one _ _ _ =>
          obtain ⟨_,shape⟩ := draw
          exact False.elim (noDraw _ _ _ _ shape one)
        | action probe _ _ | destruct probe _ _ _ _ =>
          exact .inr ⟨rfl,_,_,_,_,_,.here,read,probe⟩
  | cons _ _ ih =>
    cases run with
    | cons head _ rest =>
      rcases ih rest with ⟨_,slot⟩ | ⟨rfl,_,_,_,_,_,prev,read,probe⟩
      · exact .inl ⟨_,.next head slot⟩
      exact .inr ⟨rfl,_,_,_,_,_,prepend head prev,read,probe⟩

variable
  (init : st.callables.get? rs.initial.key = some (.action [] rs.state))
  (next : st.callables.get? rs.next.key = some (.action [rs.state] rs.state))

include init next in
theorem RootAt.request (member : RootAt rs i step r) :
    ∃ c args, BodyEntry.Requested rs step r c ∧
      BodyHistory.signature (st.callables.get? r.key) =
        some ⟨args,step,if step then rs.state else .bool⟩ := by
  cases member with
  | initial => exact ⟨_,[],.inl ⟨rfl,init,rfl⟩,by rw [init]; rfl⟩
  | next => exact ⟨_,[rs.state],.inr ⟨rfl,next,rfl⟩,by rw [next]; rfl⟩
  | @predicate j q hit =>
    have sig := q.property
    unfold BodyLimits.BooleanAt at sig
    exact ⟨_,[rs.state],⟨⟨j,q,hit,rfl⟩,rfl⟩,by rw [sig]; rfl⟩

/-- The same suffix evidence serves a selected root and a callee.
It depends only on the committed declaration and its recording scope. -/
def RecordedSuffix (g : Graph) (m : String) (c : BodyLimits.ScanCx) (f : FnItem)
    (step : Bool) (ss : List SStmt) (tail : SExpr) : Prop :=
    ∃ w : BodyHistory.History g m c.st, ∃ j q b a v z, BodyHistory.At w j q ∧
      q.key = c.key ∧ q.item = f ∧ q.start.cur = c.unit ∧ q.sig.action = step ∧
      BodyHistory.Slots.OrdinaryLoop q ∧
      Check.enter.run q.start = .ok ((),b) ∧
      Suffixes (checkDepth-1) q.sig.result tail a q.sig.action v b ss ∧
      Check.leave.run a = .ok ((),z)

include init next in
theorem RootAt.checkedSuffix {ss}
    (member : RootAt rs i step r) (hc : Check.checkModel g m true = .ok st)
    (selected : roots st = .ok rs) (body : r.fn.body = .mk ss tail sp) :
    ∃ w : BodyHistory.History g m st, ∃ j q b a v z, BodyHistory.At w j q ∧
      q.key = r.key ∧ q.item = r.fn ∧ q.start.cur = r.unit ∧ q.sig.action = step ∧
      (q.sig.action = true ∨ q.sig.result = .bool) ∧
      Check.enter.run q.start = .ok ((),b) ∧
      Suffixes (checkDepth-1) q.sig.result tail a q.sig.action v b ss ∧
      Check.leave.run a = .ok ((),z) := by
  obtain ⟨w⟩ := BodyHistory.checkedHistory hc
  obtain ⟨c,args,req,sig⟩ := member.request init next
  have link := BodySound.rootLookup w selected (BodySound.selectedTables selected) selected req sig
  obtain ⟨j,q,_,visit,key⟩ := BodyHistory.pickRun w link.hit
  obtain ⟨item,unit,_,act,out,_⟩ := link.agree j q visit key
  dsimp only at act out
  have mode : q.sig.action = true ∨ q.sig.result = .bool := by
    rw [act,out]
    cases step <;> simp
  obtain ⟨xs,y,site,b,a,v,z,eq,enter,run,leave⟩ := (BodyStmt.traceBlock visit).ordinary mode
  rw [item,body] at eq
  cases eq
  exact ⟨w,j,q,b,a,v,z,visit,key,item,unit,act,mode,enter,run,leave⟩

include init next in
theorem RootAt.recordedSuffix {ss}
    (member : RootAt rs i step r) (hc : Check.checkModel g m true = .ok st)
    (selected : roots st = .ok rs) (body : r.fn.body = .mk ss tail sp) :
    RecordedSuffix g m (rootCx st r) r.fn step ss tail := by
  obtain ⟨w,j,q,b,a,v,z,visit,key,item,unit,act,mode,enter,run,leave⟩ :=
    member.checkedSuffix init next hc selected body
  exact ⟨w,j,q,b,a,v,z,visit,key,item,unit,act,BodyHistory.Slots.ordinaryRoot mode,enter,run,leave⟩

theorem RecordedSuffix.recordedGuard {c : BodyLimits.ScanCx} {f : FnItem} {rs : RequestRoots c.st}
    (evidence : RecordedSuffix g m c f step (before ++ .requireLet pat e s :: after) tail)
    (selected : roots c.st = .ok rs)
    (body : f.body = .mk (before ++ .requireLet pat e s :: after) tail sp) :
    step = true ∧ ∃ u, ∃ v : Check.V, ∃ ip z,
      BodyLimits.typed c e.sp = some v.ty ∧
      (Check.patternAt (checkDepth-2) pat v.ty none).run u = .ok (ip,z) ∧
      c.unit < c.st.units.size ∧ c.st.opaqueTys = [] ∧
      BodyStmt.Guard.Prefixes c (checkDepth-2) u pat v.ty ∧
      PatternKnown c pat v.ty := by
  obtain ⟨w,j,q,b,a,v,z,visit,key,item,unit,act,mode,enter,run,leave⟩ := evidence
  obtain ⟨action,cur,u,val,ip,last,slot,prev,rhs,checked⟩ := matchingSlot (d := checkDepth-2) run
  have occ : SlotInBlock q e u := ⟨_,_,_,_,_,_,_,(congrArg (·.body) item).trans body,enter,run,slot,leave⟩
  obtain ⟨cost,localRun⟩ := BodyHistory.Slots.fromOrdinarySlot (BodyStmt.plainAt visit) mode occ
  have keep := BodyHistory.Slots.committed selected visit cost localRun
  have stable := keep.survives (c := c.toCx) rfl (keep.unit.trans unit).symm key.symm
  obtain ⟨depth,_,_,_,record,expr⟩ := keep.typed
  have recorded := (((BodyHistory.Pass.step depth).exprAt _ _).run (b := true) expr).record.trans record
  have active := (((BodyHistory.Pass.step _).exprAt _ _).run (b := true) rhs).record.symm.trans recorded
  obtain ⟨t,read,_,same⟩ := BodyStmt.TypeWrite.agreement rhs active stable
  rw [same rfl] at read
  refine ⟨act.symm.trans action,u,val,ip,last,read,checked,?_⟩
  exact BodyHistory.committedPattern w selected visit action
    ((congrArg (·.body) item).trans body) enter prev rhs checked
    (a := c.toCx) rfl unit.symm

include init next in
theorem RootAt.recordedGuard
    (member : RootAt rs i step r) (hc : Check.checkModel g m true = .ok st)
    (selected : roots st = .ok rs)
    (body : r.fn.body = .mk (before ++ .requireLet pat e s :: after) tail sp) :
    step = true ∧ ∃ u, ∃ v : Check.V, ∃ ip z,
      BodyLimits.typed (rootCx st r) e.sp = some v.ty ∧
      (Check.patternAt (checkDepth-2) pat v.ty none).run u = .ok (ip,z) ∧
      r.unit < st.units.size ∧ st.opaqueTys = [] ∧
      BodyStmt.Guard.Prefixes (rootCx st r) (checkDepth-2) u pat v.ty ∧
      PatternKnown (rootCx st r) pat v.ty :=
  RecordedSuffix.recordedGuard (g := g) (m := m) (c := rootCx st r)
    (member.recordedSuffix init next hc selected body) selected body

include init next in
theorem RootAt.knownLet {ann}
    (member : RootAt rs i step r) (hc : Check.checkModel g m true = .ok st)
    (selected : roots st = .ok rs)
    (body : r.fn.body = .mk (before ++ .let_ pat ann e s :: after) tail sp) :
    BindingKnown pat := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,run,_⟩ :=
    member.checkedSuffix init next hc selected body
  exact suffixKnown (d := checkDepth-2) run

theorem RecordedSuffix.typedOrProbe {c : BodyLimits.ScanCx} {f : FnItem} {rs : RequestRoots c.st}
    (evidence : RecordedSuffix g m c f step (before ++ .let_ pat ann e s :: after) tail)
    (selected : roots c.st = .ok rs)
    (body : f.body = .mk (before ++ .let_ pat ann e s :: after) tail sp)
    (plain : step = true → draw? e = none) :
    (∃ t, BodyLimits.typed c e.sp = some t) ∨
      (step = true ∧ ∃ call last, ProbeAt c e call last) := by
  obtain ⟨w,j,q,b,a,v,z,visit,key,item,unit,act,mode,enter,run,leave⟩ := evidence
  have eq := (congrArg (·.body) item).trans body
  rcases letSlot (d := checkDepth-2) run (fun h => plain (act.symm.trans h)) with
    ⟨u,slot⟩ | ⟨action,_,_,_,_,_,prev,annRun,probe⟩
  · have occ : SlotInBlock q e u := ⟨_,_,_,_,_,_,_,eq,enter,run,slot,leave⟩
    obtain ⟨cost,localRun⟩ := BodyHistory.Slots.fromOrdinarySlot (BodyStmt.plainAt visit) mode occ
    have keep := BodyHistory.Slots.committed selected visit cost localRun
    have stable := keep.survives (c := c.toCx) rfl (keep.unit.trans unit).symm key.symm
    obtain ⟨_,_,_,_,record,expr⟩ := keep.typed
    obtain ⟨_,read,_⟩ := BodyStmt.TypeWrite.agreement expr record stable
    exact .inl ⟨_,read⟩
  exact .inr ⟨act.symm.trans action,_,_,g,m,w,j,q,b,_,_,_,_,_,_,_,_,_,_,
    visit,key,unit,action,eq,enter,prev,annRun,probe⟩

include init next in
theorem RootAt.typedOrProbe
    (member : RootAt rs i step r) (hc : Check.checkModel g m true = .ok st)
    (selected : roots st = .ok rs)
    (body : r.fn.body = .mk (before ++ .let_ pat ann e s :: after) tail sp)
    (plain : step = true → draw? e = none) :
    (∃ t, BodyLimits.typed (rootCx st r) e.sp = some t) ∨
      (step = true ∧ ∃ call last, ProbeAt (rootCx st r) e call last) :=
  RecordedSuffix.typedOrProbe (g := g) (m := m) (c := rootCx st r)
    (member.recordedSuffix init next hc selected body) selected body plain


theorem RecordedSuffix.guardRead {c : BodyLimits.ScanCx} {f : FnItem} {rs : RequestRoots c.st}
    {x : SStmt} (evidence : RecordedSuffix g m c f step (before ++ x :: after) tail)
    (selected : roots c.st = .ok rs)
    (body : f.body = .mk (before ++ x :: after) tail sp) : GuardRead c step x := by
  cases x with
  | require => trivial
  | let_ =>
    refine ⟨?_,evidence.typedOrProbe selected body⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,run,_⟩ := evidence
    exact suffixKnown (d := checkDepth-2) run
  | requireLet =>
    obtain ⟨_,_,v,_,_,hit,_,_,_,_,known⟩ := evidence.recordedGuard selected body
    exact ⟨v.ty,hit,known⟩

include init next in
theorem guardReads (hc : Check.checkModel g m true = .ok st)
    (selected : roots st = .ok rs) : GuardReads rs := by
  intro j b root prior stmt rest y site member body
  exact RecordedSuffix.guardRead (g := g) (m := m) (c := rootCx st root)
    (member.recordedSuffix init next hc selected body) selected body

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
