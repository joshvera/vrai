import Pipeline.Surface.Tr.Whole.Records.BodyRecordReplay
import Pipeline.Surface.Tr.Whole.Records.BodyRecordStorage

/-! F0019, #440. Locate each source arm in the selected action. Earlier
branches can allocate types, and later branches can extend the tables
against which translation resolves constructors. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V IPat)
open BodyHistory
open BodyHistory.Index (Good Bound Extent extent)
open Front (CTy)

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

variable {st b u z : St} {rs : BodyLimits.RequestRoots st}
  {Φ : FnTyEnv} {Γ : TyEnv} {c : Cx} {σ : Ty}
  {F : TyEnv → Type} {alg : Alg Φ F} {out : Out Φ F}
  {d n : Nat} {state t : CTy} {tail e : SExpr} {sp : Span}

private theorem growth (h : Pass.Progress true b u) : extent b ≤ extent u :=
  ⟨(h.tables rfl).size,fun _ prev => Pass.BoundFrame.trans prev h.bounds⟩

private theorem resultBound {k : Extent} {v : Option Check.Callable} {sig : Signature}
    (valid : Good k v) (h : signature v = some sig) : Good k sig.result := by
  unfold signature at h
  split at h <;> try contradiction
  · cases h; exact (Good.fn (Good.unsome valid)).2
  · cases h; exact (Good.action (Good.unsome valid)).2

/-- Read the result at dispatch, before the owner and parameters run.
The final model's bound would be too late for a sibling branch. -/
private theorem resultAt {g model} {w : History g model st} {i q}
    (atBlock : At w i q) : Good (extent q.start) q.sig.result := by
  obtain ⟨v,hit,pos⟩ := Option.bind_eq_some_iff.mp atBlock.position
  obtain ⟨start,job⟩ := Index.snapshots w v (List.mem_of_getElem? hit)
  have localOk : Index.State (extent v.before) (v.job.localState v.before) := by
    cases eq : v.job with
    | ordinary =>
      simp only [Job.localState]
      checker_index
    | instanceOf mb =>
      rw [eq] at job
      change Good (extent v.before) mb at job
      simp only [Job.localState]
      checker_index
  have same : extent v.before = extent (v.job.localState v.before) := by
    cases v.job <;> rfl
  have keyOk : Index.Safe (extent v.before) v.job.key := by
    cases v.job <;> simp only [Job.key] <;> checker_index
  unfold blockAt lookup at pos
  cases key : v.job.key.run (v.job.localState v.before) with
  | error => rw [key] at pos; contradiction
  | ok pair =>
    obtain ⟨name,a⟩ := pair
    obtain ⟨_,hs,_⟩ := keyOk (by rw [← same]; exact Extent.refl _) (same ▸ localOk) key
    simp only [key,okBind] at pos
    cases sig : signature (a.callables.get? name) with
    | none => rw [sig] at pos; contradiction
    | some s =>
      rw [sig] at pos
      change (enter v.job name s a).toOption = some q at pos
      cases run : enter v.job name s a with
      | error => rw [run] at pos; contradiction
      | ok block =>
        rw [run] at pos; cases pos
        unfold enter at run
        obtain ⟨⟨o,y⟩,owner,rest⟩ := bindResult run
        obtain ⟨⟨body,m⟩,args,last⟩ := bindResult rest
        have one := (show Pass.Safe v.job.owner by
          cases v.job <;> unfold Job.owner <;> checker_effect).progress (b := true) owner
        have two := (show Pass.Safe (parameters v.job.item s o) by
          unfold parameters; checker_effect).progress (b := true) args
        have valid := Bound.more (growth (one.trans two)) (resultBound (hs.callables name) sig)
        cases last
        cases v.job <;> exact valid

/-- Retain the selected action's result type as well as its occurrence. -/
private theorem source {g model step xs}
    (hc : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs)
    (path : BodyStmt.StmtPath rs tail step d b xs n Γ c) (action : step = true) :
    d = checkDepth-1 ∧ ∃ w : History g model st, ∃ i q ss s start, At w i q ∧
      c.key = q.key ∧ q.sig.action = true ∧ q.sig.result = rs.state ∧ q.item.body = .mk ss tail s ∧
      Check.enter.run q.start = .ok ((),start) ∧ Before (checkDepth-1) start ss b xs := by
  revert action
  induction path with
  | root entry body =>
    rintro rfl
    obtain ⟨sig,hit,_⟩ := BodySound.requestedArity entry.requested
    obtain ⟨w,i,q,atQ,key,item,_,same,_,_,entered⟩ := committedVisit hc selected entry hit
    rw [← item] at body
    have owner := (BodySound.requestedContext entry.requested).2.2.1.trans key.symm
    refine ⟨rfl,w,i,q,_,_,_,atQ,owner,?_,?_,body,entered,.here⟩
    all_goals
      rw [same]
      rcases entry.requested with ⟨_,init,_⟩ | ⟨_,next,_⟩
      · rw [init] at hit; cases hit; rfl
      · rw [next] at hit; cases hit; rfl
  | suffix _ head move ih =>
    intro action
    obtain ⟨depth,w,i,q,ss,s,start,visit,owner,act,result,body,entered,before⟩ := ih action
    rw [action,depth] at head
    have key := congrArg Cx.key (BodyStmt.moveCaller move)
    exact ⟨depth,w,i,q,ss,s,start,visit,key.trans owner,act,result,body,entered,.next before head⟩

private theorem suffix {start ss xs}
    (prev : Before d start ss b xs) (valid : Index.State (extent start) start)
    (run : (BodyStmt.steps d state ss tail).run start = .ok ((),z)) :
    Index.State (extent b) b ∧ (BodyStmt.steps d state xs tail).run b = .ok ((),z) := by
  induction prev with
  | here => exact ⟨valid,run⟩
  | next _ head ih =>
    obtain ⟨_,hit,rest⟩ := BodyStmt.stepsCons ih.2
    rw [head] at hit; cases hit
    exact ⟨((Index.step d).stepStmtAt _ (Extent.refl _) ih.1 head).2.1,rest⟩

private theorem interval (selected : BodyLimits.roots st = .ok rs)
    (reached : BodyStmt.ActionReached rs (d+1) rs.state b [] tail z n Γ c alg out) :
    BodyStmt.Guard.Registry c.st ∧ c.unit < c.st.units.size ∧ c.st.opaqueTys = [] ∧
    Index.State (extent b) b ∧ Good (extent b) rs.state ∧ Pass.Tables z c.st := by
  have here := reached.site
  obtain ⟨g,model,hc⟩ := here.checked
  obtain ⟨depth,w,i,q,ss,s,start,atQ,_,act,result,body,entered,prev⟩ :=
    source hc selected here.path rfl
  have eq : d = checkDepth-2 := Nat.succ.inj depth
  subst d
  obtain ⟨visit,hit,pos⟩ := Option.bind_eq_some_iff.mp atQ.position
  have mem := List.mem_of_getElem? hit
  obtain ⟨ph⟩ := phases w
  have after := ((Pass.intervals ph).cut _ mem).2.toTables
  obtain ⟨_,finish,block,last⟩ := blockTables (w.completed _ mem) pos act
  rw [body,result,Check.stepBlock,show checkDepth = (checkDepth-1)+1 from rfl,
    BodyStmt.stepBlockRun] at block
  obtain ⟨_,endState,entry,run,exit⟩ := scopeRun block
  rw [entered] at entry; cases entry
  obtain ⟨le,ok,_⟩ := Index.Safe.enter (Extent.refl _) (Index.stateAt atQ) entered
  obtain ⟨valid,rest⟩ := suffix prev ok run
  have post : Pass.Tables z finish := by
    have same : (BodyStmt.steps (checkDepth-1) rs.state [] tail).run b = .ok ((),z) := reached.run
    rw [same] at rest; cases rest
    cases exit
    exact .same rfl rfl rfl rfl rfl rfl rfl
  have good := resultAt atQ
  rw [result] at good
  have caller : c.unit = q.start.cur := by
    have unit := prev.progress.cur
    cases entered
    exact here.frame.unit.symm.trans unit
  rw [here.finalState]
  exact ⟨BodyStmt.Guard.registered w selected,caller.symm ▸ Pass.unitAt atQ,Pass.noOpaque w,
    valid,Bound.more (Extent.trans le (growth prev.progress)) good,
    post.trans (last.trans after)⟩

variable {arms pre rest : Arms} {p : Pattern} {body : SExpr} {s : Span} {seen : List IPat}

/-- The scrutinee has no expected type. Its recorded slot therefore
gives exactly the type used by the checker for the entire arm loop. -/
theorem stepScrutineeRead {v : V}
    (selected : BodyLimits.roots st = .ok rs)
    (reached : BodyStmt.ActionReached rs (d+1) rs.state b []
      (.mk (.match_ e arms) sp) z n Γ c alg out)
    (expr : (Check.exprAt d e none).run b = .ok (v,u)) :
    c.checkTy e.sp = .ok v.ty := by
  obtain ⟨_,_,check,runs⟩ := stepMatch selected reached
  rw [expr] at check
  cases check
  obtain ⟨g,model,hc⟩ := reached.site.checked
  obtain ⟨depth,w,i,q,ss,pos,start,atQ,owner,act,result,item,entered,prev⟩ :=
    source hc selected reached.site.path rfl
  have eq : d = checkDepth-2 := Nat.succ.inj depth
  subst d
  rw [← result] at runs
  obtain ⟨cost,protect⟩ := stepSlot act item entered prev expr runs (by rw [result]; exact reached.run)
  have saved := Slots.committed selected atQ cost protect
  have unit := (((Pass.step _).exprAt _ _).run (b := true) expr).cur.trans reached.site.frame.unit
  have keep := saved.survives reached.site.finalState unit.symm owner
  obtain ⟨_,read,_,same⟩ := BodyStmt.TypeWrite.agreement expr reached.site.frame.recording keep
  rw [Cx.checkTy,read,same rfl]
  rfl

private theorem armTables (runs : ArmRuns d t state sp b seen arms z) : Pass.Tables b z := by
  induction runs with
  | done covers => exact (Pass.Safe.exhaustive _ _ _).tables covers
  | cons enter pattern child leave later ih =>
    exact (Pass.Safe.enter.tables enter).trans ((((Pass.step d).patternAt _ _ _).tables pattern).trans
      ((((Pass.step d).stepBranchAt _ _).tables child).trans ((Pass.Safe.leave.tables leave).trans ih)))

private theorem scopeSuccess {f : Check.M Unit} {a y next : St}
    (enter : Check.enter.run b = .ok ((),a))
    (run : f.run a = .ok ((),y))
    (leave : Check.leave.run y = .ok ((),next)) :
    (Check.scope f).run b = .ok ((),next) := by
  have success : (tryCatch f (fun d => do Check.leave; throw d)).run a = .ok ((),y) := by
    change tryCatch (f.run a) (fun d => (do Check.leave; throw d : Check.M Unit).run a) = _
    rw [run]; rfl
  simp only [Check.scope,StateT.run_bind,enter,okBind,success,leave,StateT.run_pure]
  <;> rfl

private theorem prepend {a m y next : St} {pat : IPat}
    (enter : Check.enter.run b = .ok ((),a))
    (pattern : (Check.patternAt d p t none).run a = .ok (pat,m))
    (child : (Check.stepBranchAt d body state).run m = .ok ((),y))
    (leave : Check.leave.run y = .ok ((),next))
    (later : (stepPrefix d t state pre).run next = .ok ((),u)) :
    (stepPrefix d t state (.mk p body s :: pre)).run b = .ok ((),u) := by
  have one : (Check.scope (do
      let _ ← Check.patternAt d p t none
      Check.stepBranchAt d body state)).run b = .ok ((),next) := by
    refine scopeSuccess enter ?_ leave
    simp only [StateT.run_bind,pattern,okBind,child]
  simp only [stepPrefix,List.forIn_cons,bind_assoc,StateT.run_bind,one,okBind,StateT.run_pure]
  exact later

/-- Split at the specified occurrence, even if two source arms coincide.
Keep both the checked prefix and the state delivered to the branch. -/
private theorem atArm (reg : BodyStmt.Guard.Registry c.st)
    (home : c.unit < c.st.units.size) (clear : c.st.opaqueTys = [])
    (runs : ArmRuns d t state sp b seen (pre ++ .mk p body s :: rest) z)
    (valid : Index.State (extent b) b) (arg : Good (extent b) t)
    (result : Good (extent b) state) (unit : b.cur = c.unit) (after : Pass.Tables z c.st) :
    ∃ q a pat m y, (stepPrefix d t state pre).run b = .ok ((),q) ∧
      Check.enter.run q = .ok ((),a) ∧ (Check.patternAt d p t none).run a = .ok (pat,m) ∧
      (Check.stepBranchAt d body state).run m = .ok ((),y) ∧
      ArmContext c a m t := by
  induction pre generalizing b seen with
  | nil =>
    cases runs with
    | cons enter pattern child leave later =>
      have post := (((Pass.step d).stepBranchAt _ _).tables child).trans
        ((Pass.Safe.leave.tables leave).trans ((armTables later).trans after))
      obtain ⟨le,ok,_⟩ := Index.Safe.enter (Extent.refl _) valid enter
      have cur := (Pass.Safe.enter.progress (b := true) enter).cur.trans unit
      exact ⟨_,_,_,_,_,rfl,enter,pattern,child,reg,home,clear,ok,Bound.more le arg,cur,post⟩
  | cons arm pre ih =>
    obtain ⟨p',body',s'⟩ := arm
    cases runs with
    | cons enter pattern child leave later =>
      obtain ⟨l₁,start,_⟩ := Index.Safe.enter (Extent.refl _) valid enter
      obtain ⟨l₂,mid,_⟩ := (Index.step d).patternAt _ _ _ (Bound.more l₁ arg)
        Good.none (Extent.refl _) start pattern
      obtain ⟨l₃,finish,_⟩ := (Index.step d).stepBranchAt _ _
        (Bound.more (Extent.trans l₁ l₂) result) (Extent.refl _) mid child
      obtain ⟨l₄,ok,_⟩ := Index.Safe.leave (Extent.refl _) finish leave
      have le := Extent.trans (Extent.trans l₁ l₂) (Extent.trans l₃ l₄)
      have progress := (Pass.Safe.enter.progress (b := true) enter).trans
        ((((Pass.step d).patternAt _ _ _).progress pattern).trans
          ((((Pass.step d).stepBranchAt _ _).progress child).trans (Pass.Safe.leave.progress leave)))
      obtain ⟨q,a,pat,m,y,prior,entry,check,branch,facts⟩ :=
        ih later ok (Bound.more le arg) (Bound.more le result) (progress.cur.trans unit)
      exact ⟨q,a,pat,m,y,prepend enter pattern child leave prior,entry,check,branch,facts⟩

private theorem stepArmSite {v : V}
    (selected : BodyLimits.roots st = .ok rs)
    (reached : BodyStmt.ActionReached rs (d+1) rs.state b []
      (.mk (.match_ e (pre ++ .mk p body s :: rest)) sp) z n Γ c alg out)
    (expr : (Check.exprAt d e none).run b = .ok (v,u)) :
    ∃ a pat m y, PatternPath rs d a p v.ty ∧
      (Check.patternAt d p v.ty none).run a = .ok (pat,m) ∧
      (Check.stepBranchAt d body rs.state).run m = .ok ((),y) ∧
      top a = [] ∧ ArmContext c a m v.ty := by
  obtain ⟨_,_,check,runs⟩ := stepMatch selected reached
  rw [expr] at check; cases check
  obtain ⟨reg,home,clear,valid,result,after⟩ := interval selected reached
  obtain ⟨le,start,val⟩ := (Index.step d).exprAt _ none Good.none (Extent.refl _) valid expr
  have cur := (((Pass.step d).exprAt _ _).progress (b := true) expr).cur.trans reached.site.frame.unit
  obtain ⟨q,a,pat,m,y,prior,entry,pattern,child,facts⟩ :=
    atArm reg home clear runs start (Good.val val) (Bound.more le result) cur after
  exact ⟨a,pat,m,y,.step reached.site expr prior entry,pattern,child,by cases entry; rfl,facts⟩

/-- The selected step gives constructor agreement at any scanned source
arm. No assumption about the tables at an arbitrary sibling is needed. -/
theorem stepArmLookups {v : V}
    (selected : BodyLimits.roots st = .ok rs)
    (reached : BodyStmt.ActionReached rs (d+1) rs.state b []
      (.mk (.match_ e (pre ++ .mk p body s :: rest)) sp) z n Γ c alg out)
    (expr : (Check.exprAt d e none).run b = .ok (v,u)) :
    ∃ a pat m y, PatternPath rs d a p v.ty ∧
      (Check.patternAt d p v.ty none).run a = .ok (pat,m) ∧
      (Check.stepBranchAt d body rs.state).run m = .ok ((),y) ∧
      ArmScan c d a p v.ty n := by
  obtain ⟨a,pat,m,y,path,pattern,child,_,site⟩ := stepArmSite selected reached expr
  have depth := reached.site.path.guardDepth
  exact ⟨a,pat,m,y,path,pattern,child,site.scan pattern (by omega)⟩

theorem stepArmPlan {v : V} {k : Nat}
    (selected : BodyLimits.roots st = .ok rs)
    (reached : BodyStmt.ActionReached rs (d+1) rs.state b []
      (.mk (.match_ e (pre ++ .mk p body s :: rest)) sp) z n Γ c alg out)
    (expr : (Check.exprAt d e none).run b = .ok (v,u))
    (lay : Front.lay c.st Front.layDepth v.ty = some σ)
    (fuel : k ≤ n) (scan : BodyLimits.pattern c false k v.ty p = .ok ()) :
    Matched (Γ.extend c.matchVar σ) c k p v.ty (fun _ => varAt (Φ := Φ) c.matchVar σ) := by
  obtain ⟨_,_,_,_,_,pattern,_,sites⟩ := stepArmLookups selected reached expr
  exact armPattern pattern (sites.lookups fuel scan) lay scan

/-- Each reachable step alternative was checked inside the source
arm. Its own input scope and export constraint determine the reads. -/
theorem QueueAt.stepLookups {v : V} {k : Nat} {queue : Arms}
    (selected : BodyLimits.roots st = .ok rs)
    (reached : BodyStmt.ActionReached rs (d+1) rs.state b []
      (.mk (.match_ e arms) sp) z (n+2) Γ c alg out)
    (expr : (Check.exprAt d e none).run b = .ok (v,u))
    (path : QueueAt c v.ty (fun _ => varAt (Φ := Φ) c.matchVar σ) n arms k queue) :
    ∀ {p body pos}, _root_.Surface.Arm.mk p body pos ∈ queue →
      ∃ j a pat m bd, k < j ∧ j ≤ d ∧ top a = [] ∧
        (Check.patternAt j p v.ty bd).run a = .ok (pat,m) ∧ ArmContext c a m v.ty := by
  have depth := reached.site.path.guardDepth
  intro _ _ _ member
  refine path.sites (d := d) (by omega) ?_ member
  intro p body pos mem
  obtain ⟨pre,rest,rfl⟩ := List.append_of_mem mem
  obtain ⟨a,pat,m,_,_,check,_,fresh,site⟩ := stepArmSite selected reached expr
  exact ⟨a,pat,m,fresh,check,site⟩

theorem stepQueuePlan {v : V} {k : Nat}
    (selected : BodyLimits.roots st = .ok rs)
    (reached : BodyStmt.ActionReached rs (d+1) rs.state b []
      (.mk (.match_ e arms) sp) z (n+2) Γ c alg out)
    (expr : (Check.exprAt d e none).run b = .ok (v,u))
    (lay : Front.lay c.st Front.layDepth v.ty = some σ)
    (path : QueueAt c v.ty (fun _ => varAt (Φ := Φ) c.matchVar σ)
      n arms (k+1) (.mk p body s :: rest))
    (scan : BodyLimits.pattern c false k v.ty p = .ok ()) :
    Matched (Γ.extend c.matchVar σ) c k p v.ty (fun _ => varAt (Φ := Φ) c.matchVar σ) := by
  obtain ⟨j,a,pat,m,bd,room,_,_,run,ctx⟩ := path.stepLookups selected reached expr (.head _)
  exact armPattern (replayPattern run) ((ctx.scan run room).lookups (Nat.le_succ k) scan) lay scan

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
