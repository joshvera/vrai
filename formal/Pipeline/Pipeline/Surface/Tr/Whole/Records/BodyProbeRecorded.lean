import Pipeline.Surface.Tr.Whole.Records.BodyStmtInterval
import Pipeline.Surface.Tr.Whole.Records.BodyStmtCalls
import Pipeline.Surface.Tr.Whole.Records.BodyProvenance

/-! F0019, #440. Preserve a positive action probe in a committed block,
including when the scan of that very statement fails. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St)
open BodyLimits.Failure (boundKey keySite draw?)
open BodyHistory (Before History At)
open BodyStmt (steps stepsCons stepBlockRun)
open BodyStmt.Calls

/-- The checker probes a call without checking its enclosing expression
as a value. Keep the exact post-state of the resolution write. -/
def ProbeAt (c : Cx) (e : Expr) (call : Check.ActionCall) (last : St) : Prop :=
  ∃ g m, ∃ w : History g m c.st, ∃ j q b a u want ss xs y sp p ann s,
    At w j q ∧ q.key = c.key ∧ q.start.cur = c.unit ∧ q.sig.action = true ∧
    q.item.body = .mk ss y sp ∧ Check.enter.run q.start = .ok ((),b) ∧
    Before (checkDepth-1) b ss a (.let_ p ann e s :: xs) ∧
    (ann.mapM (Check.tyAt (checkDepth-2))).run a = .ok (want,u) ∧
    (Check.actionCallAt (checkDepth-2) e).run u = .ok (some call,last)

variable {c : Cx} {e : Expr} {call : Check.ActionCall} {last : St}

open BodyHistory in
private theorem restDuring {d state xs tail b z}
    (run : (steps d state xs tail).run b = .ok ((),z)) : Pass.During b z := by
  induction xs generalizing b with
  | nil =>
    simp only [steps,List.forIn_nil,pure_bind] at run
    exact (((Pass.step d).stepAt _ _).progress (b := true) run).during
  | cons _ _ ih =>
    obtain ⟨_,head,more⟩ := stepsCons run
    exact (((Pass.step d).stepStmtAt _).progress (b := true) head).during.trans (ih more)

/-- After a successful action probe only the step edge and the
ordered pattern writes remain. The latter change local scopes only. -/
private theorem probeExit {d p ann s z want u} {b : St}
    (plain : b.structLets = false) (ordinary : draw? e = none)
    (head : (Check.stepStmtAt (d+1) (.let_ p ann e s)).run b = .ok ((),z))
    (read : (ann.mapM (Check.tyAt d)).run b = .ok (want,u))
    (probe : (Check.actionCallAt d e).run u = .ok (some call,last)) :
    ∃ a, ∃ ws : List BodyBindings.Write, (Check.addStep call.key).run last = .ok ((),a) ∧
      z = ws.foldl BodyBindings.push a := by
  obtain ⟨_,_,_,_,_,check,intro,post⟩ := BodyBindings.stepRun plain head
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj (check.symm.trans read))
  cases intro with
  | value neg _ _ => rw [probe] at neg; cases neg
  | choice draw one _ _ _ =>
    obtain ⟨_,shape⟩ := draw
    simp [draw?,shape,one] at ordinary
  | action found edge _ | destruct found edge _ _ _ =>
    rw [probe] at found
    cases found
    exact ⟨_,_,edge,post⟩

theorem writesDuring (ws : List BodyBindings.Write) (b : St) :
    BodyHistory.Pass.During b (ws.foldl BodyBindings.push b) := by
  induction ws generalizing b with
  | nil => exact .refl _
  | cons w _ ih =>
    refine BodyHistory.Pass.During.trans ?_ (ih (BodyBindings.push b w))
    exact ⟨.same rfl rfl rfl rfl rfl rfl rfl,rfl,.same rfl rfl,.same rfl rfl rfl,rfl,.same rfl rfl,.same rfl,.same rfl rfl,.same rfl rfl rfl⟩

open BodyHistory in
/-- The probe ends before the step edge. Follow the remaining writes,
the suffix and all later visits in this same recording run. -/
theorem ProbeAt.later (checked : ProbeAt c e call last) (ordinary : draw? e = none) :
    Pass.During last c.st := by
  obtain ⟨_,_,w,_,q,_,_,_,_,_,_,_,_,_,_,_,atBlock,_,_,act,body,entered,prev,read,probe⟩ := checked
  obtain ⟨v,pos,hit⟩ := Option.bind_eq_some_iff.mp atBlock.position
  have mem := List.mem_of_getElem? pos
  obtain ⟨ph⟩ := phases w
  have after := ((Pass.intervals ph).cut _ mem).2
  obtain ⟨_,_,block,finish⟩ := callableInterval (w.completed _ mem) hit
  simp only [checkBlock,act,↓reduceIte] at block
  rw [body,Check.stepBlock,show checkDepth = (checkDepth-1)+1 from rfl,stepBlockRun] at block
  obtain ⟨_,_,entry,run,leave⟩ := scopeRun block
  rw [entered] at entry; cases entry
  obtain ⟨_,head,rest⟩ := stepsCons (prev.rest run)
  have start := (Pass.Safe.enter.run entered).trans prev.progress.toEffect
  have plain := start.structLets.trans (BodyStmt.plainAt atBlock)
  obtain ⟨_,ws,edge,post⟩ := probeExit (d := checkDepth-2) plain ordinary head read probe
  have step := ((Pass.Safe.addStep _).progress (b := true) edge).during.trans (writesDuring ws _)
  rw [← post] at step
  have exit := (step.trans (restDuring rest)).trans (Pass.Safe.leave.progress (b := true) leave).during
  exact exit.trans (finish.trans after)

open BodyHistory in
theorem ProbeAt.signature {rs} (selected : BodyLimits.roots c.st = .ok rs)
    (checked : ProbeAt c e call last) (ordinary : draw? e = none) :
    c.st.callables.get? call.key = some (.action call.params call.state) ∧
    last.record = true ∧ last.cur = c.unit ∧
    ∃ sp recv args m, CallSite e sp recv args ∧ keySite e = some sp ∧
      (Check.noteRes sp (.fn call.key)).run m = .ok ((),last) := by
  have later := checked.later ordinary
  obtain ⟨_,_,w,_,q,_,_,_,_,_,_,_,_,_,_,_,atBlock,_,unit,_,_,entered,prev,read,probe⟩ := checked
  obtain ⟨sp,recv,args,_,m,site,_,right,hit,note⟩ := probeWrite probe
  have start := (Pass.Safe.enter.run entered).trans prev.progress.toEffect
  have pre := start.trans (BodyBindings.annotationPass read)
  have effect := pre.trans (((Pass.step _).actionCallAt _).run probe)
  have record := Pass.recordAt atBlock (by
    rw [recordingStartOfStable (w := w) (resolvedInputStability w)]; rfl)
  have unique := Pass.unique (BodyLimits.roots_distinctDeclarations selected)
  exact ⟨(right.toCallFrame.trans later.calls).read unique.order hit,
    effect.record.trans record,effect.cur.trans unit,sp,recv,args,m,site,
    by cases site <;> rfl,note⟩

/-- A missing dispatch can only disagree at the actual method or
path span. The callable and the recording mode are already fixed. -/
def DispatchGap (c : Cx) (e : Expr) : Prop :=
  ∃ call last sp recv args m, ProbeAt c e call last ∧
    c.st.callables.get? call.key = some (.action call.params call.state) ∧
    last.record = true ∧ last.cur = c.unit ∧
    CallSite e sp recv args ∧ keySite e = some sp ∧
    (Check.noteRes sp (.fn call.key)).run m = .ok ((),last) ∧
    Clear c sp ∧ BodyLimits.resolved c sp ≠ some (.fn call.key)

theorem ProbeAt.gap {rs step p} (selected : BodyLimits.roots c.st = .ok rs)
    (checked : ProbeAt c e call last) (act : step = true)
    (ok : BodyLimits.Failure.Eligible c step p e)
    (ordinary : draw? e = none) (miss : boundKey c e = none) :
    DispatchGap c e := by
  obtain ⟨sig,record,unit,sp,recv,args,m,site,eq,note⟩ := checked.signature selected ordinary
  refine ⟨call,last,sp,recv,args,m,checked,sig,record,unit,site,eq,note,?_,?_⟩
  · exact Bool.eq_false_iff.mpr fun clash => ok.key act ordinary sp ⟨eq,.inl clash⟩
  · intro read
    simp only [boundKey,eq,Option.bind_eq_bind,Option.bind,read,sig] at miss
    contradiction

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
