import Pipeline.Surface.Tr.Whole.Records.BodyBoundSlot

/-! F0019, #440. Action tails use stepAt, so a successful call probe
does not have a value recording. Keep the owner's mode separately
from the protected receiver and argument visits. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory BodyHistory.Slots
open BodyLimits (ScanCx roots Problem)
open BodyLimits.Failure (CallForm boundKey keySite Collision)
open StatementSlot

variable {g : Graph} {m : String} {c : ScanCx} {rs : BodyLimits.RequestRoots c.st}
  {f : FnItem} {xs : List Stmt} {e : Expr} {sp : Span} {b a z : St} {d : Nat}
  {r : Check.Ty} {call : Check.ActionCall}

def ActionSlot (c : ScanCx) (e : Expr) : Prop :=
  ∃ d b r z, (Check.stepAt (d+1) e r).run b = .ok ((),z) ∧
    ProbeScope c b ∧ Index.Good (Index.extent b) r ∧ Operand.Region c b z e true

theorem RecordedSuffix.actionSlot (seen : RecordedSuffix g m c f true xs e)
    (selected : roots c.st = .ok rs) (body : f.body = .mk xs e sp) : ActionSlot c e := by
  obtain ⟨b,r,z,_,loop,entry,result,loc,tables,reg,ready,base,_,save⟩ := seen.interval selected body
  obtain ⟨a,pre,returned⟩ := TailSlot.prefixOf loop
  obtain ⟨valid,ret,home⟩ := pre.indices entry result
  obtain ⟨w,j,q,visit,key,enter⟩ := base
  have prior : Before (checkDepth-1) b xs a [] := by
    apply StatementSlot.probesAt pre
    rw [List.append_nil]
    exact .here
  have scope : ProbeScope c a := by
    refine (ProbeScope.atVisit visit key selected).move ?_ ?_
    · exact prior.progress.record.trans ((Pass.Safe.enter.run (b := true) enter).record)
    cases enter
    exact (beforeOwner prior).trans rfl
  cases returned with
  | action run =>
    refine ⟨checkDepth-2,a,r,z,run,scope,ret,reg,ready,valid,home.trans loc,tables,?_⟩
    intro x u site _
    have inside : TailSlot.Inside (checkDepth-1) r true a e x u := by
      refine ⟨site.cost,?_⟩
      intro mode n last out k h active room trace
      cases trace with
      | action other =>
        rw [run] at other
        cases other
        exact site.protect h active room
    exact save (x := x) inside.costSuffix fun _ h active room {_ _} trace =>
      pre.keep inside h active room trace

theorem ProbeScope.noFallback (scope : ProbeScope c b) (selected : roots c.st = .ok rs)
    (run : (Check.actionCallAt d e).run b = .ok (some call,a))
    (unit : b.cur = c.unit) (later : Pass.During a c.st)
    (clean : ∀ s, ¬ Collision c e s) : boundKey c e ≠ none := by
  obtain ⟨pos,recv,args,t,u,site,_,link,sig,note⟩ := BodyStmt.Calls.probeWrite run
  have name : keySite e = some pos := by cases site <;> rfl
  have final := (link.toCallFrame.trans later.calls).read
    (Pass.unique (BodyLimits.roots_distinctDeclarations selected)).order sig
  have effect := ((Pass.step d).actionCallAt _).progress (b := true) run
  have wrote := (Pass.Safe.noteRes _ _).progress (b := true) note
  have last := scope.move effect.record (probeOwner run)
  have active := wrote.record.symm.trans last.active
  have home := wrote.cur.symm.trans (effect.cur.trans unit)
  obtain ⟨within,flags⟩ := Prod.mk.inj (PathVisit.resOwner note)
  have read : BodyLimits.resolved c pos = some (.fn call.key) := by
    refine PathVisit.selected (c := c) (a := u) ?_ (fun off => last.free (flags.trans off) _)
      (Bool.eq_false_iff.mpr fun clash => clean pos ⟨name,.inl clash⟩)
    rw [← home]
    split
    · exact (Pass.ResFrame.specialized note active (by assumption)
        (within.symm.trans last.within)).later later.resolutions
    exact (Pass.ResFrame.ordinary note active (Bool.eq_false_iff.mpr (by assumption))).later later.resolutions
  simp only [boundKey,name,Option.bind_eq_bind,Option.bind,read,final]
  intro miss
  contradiction

/-- The positive branch checks the state and records the step
after the probe. The negative branch checks a value in its post-state. -/
theorem ActionSlot.probed {pos recv args} (ok : ActionSlot c e) (selected : roots c.st = .ok rs)
    (form : CallForm e pos recv args) :
    (ActionPredicate.Probe c e ∧ ((∀ s, ¬ Collision c e s) → boundKey c e ≠ none)) ∨
      ProbedValue c e := by
  obtain ⟨d,b,r,z,run,scope,good,reg⟩ := ok
  rw [Check.stepAt.eq_def] at run
  dsimp only at run
  split at run <;> try contradiction
  all_goals try (rename_i eq; cases form <;> contradiction)
  obtain ⟨call,a,probe,post⟩ := bindRun run
  cases call with
  | none =>
    obtain ⟨v,_,expr,last⟩ := bindRun post
    cases last
    exact .inr ⟨_,_,_,_,_,_,probe,expr,Index.Good.some good,reg⟩
  | some call =>
    obtain ⟨_,_,expect,post⟩ := bindRun post
    obtain ⟨_,_,edge,last⟩ := bindRun post
    cases last
    have suffix := ((Pass.Safe.expectTy _ _ _).progress (b := true) expect).trans
      ((Pass.Safe.addStep _).progress edge)
    have later := suffix.during.trans reg.tables
    refine .inl ⟨⟨_,_,_,_,probe,reg.registry,reg.ready,reg.valid,reg.home,later,?_⟩,
      scope.noFallback selected probe reg.home later⟩
    intro y u site _
    refine reg.keep ⟨site.later.trans suffix.during,site.cost,?_⟩ (by simp)
    intro mode n k h active room
    obtain ⟨held,snap⟩ := site.protect h active room
    have next := (Safe.expectTy _ _ _ held expect).1
    exact ⟨(Safe.addStep _ next edge).1,snap⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
