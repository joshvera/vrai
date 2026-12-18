import Pipeline.Surface.Tr.Whole.Records.BodyStmtOrdinaryStart

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Ordinary
open _root_.Surface
open BodyHistory
open BodyHistory.Slots (Mode home localMode)

open _root_.Surface.Check (St M)
variable {s t : St} {v : Visit}

variable {r : Address} {j : Job} {k : Focus}

theorem State.instance_ (h : State k s) : s.inMono = k.mode.instance_ :=
  congrArg Mode.instance_ h.mode
theorem State.synthetic (h : State k s) : s.synthetic = k.mode.synthetic :=
  congrArg Mode.synthetic h.mode
theorem State.within (h : State k s) : s.within = k.mode.within := congrArg Mode.within h.mode

def quiet (r : Address) (u := 0) : Focus := ⟨r,⟨u,none,false,false⟩,true⟩
abbrev Rest (r : Address) := State (quiet r)

private theorem localInput (h : Rest r s) (j : Job) :
    State (quiet r (home j)) (j.localState s) := by
  cases j
  · exact h.atUnit _
  · exact h.restore (by
      simp [Mode.ofState,Job.localState,home,h.within,h.instance_,h.synthetic,quiet]) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

private theorem localOutput (h : Rest r v.before) (run : Completed v) :
    ∃ z, v.job.definition.run (v.job.localState v.before) = .ok ((),z) ∧
      (State (quiet r (home v.job)) z → Rest r v.after) := by
  obtain ⟨j,b,t⟩ := v
  cases j with
  | ordinary u hdr =>
    obtain ⟨o,i,f⟩ := hdr
    obtain ⟨z,ok,rfl⟩ := BodyHistory.Pass.inUnitEffect (i := u) (f := Check.defineCallable o i f)
      (s := b) (t := t) (a := ()) run
    refine ⟨z,ok,?_⟩
    intro keep
    exact keep.restore (by
      change { Mode.ofState z with cur := b.cur } = _
      rw [keep.mode,h.cur]; rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  | instanceOf mb =>
    obtain ⟨z,eq,rfl⟩ := BodyHistory.Pass.inUnitEffect (i := mb.unit)
      (f := Check.withSubst mb.subst (Check.defineMono mb)) (s := b) (t := t) (a := ()) run
    simp only [Check.withSubst,StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind,
      StateT.run_pure] at eq
    obtain ⟨⟨_,y⟩,good,last⟩ := bindResult eq
    cases last
    refine ⟨y,BodyHistory.Pass.uncatch good (fun _ => ⟨_,rfl⟩),?_⟩
    intro keep
    exact keep.restore (by
      change { Mode.ofState y with cur := b.cur } = _
      rw [keep.mode,h.cur]; rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

private theorem marked {b o key} (h : State (quiet r (home j)) s) :
    State ⟨r,localMode j key,false⟩ {j.mark key s with selfTy? := o,body := b} := by
  cases j
  · exact h.restore (by
      simp [Mode.ofState,Job.mark,localMode,h.cur,h.instance_,quiet,home]) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · exact h.restore (by
      simp [Mode.ofState,Job.mark,localMode,h.cur,quiet,home]) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

private theorem unmark {key} (h : State ⟨r,localMode j key,false⟩ s)
    (clear : j.clear.run s = .ok ((),t)) : State (quiet r (home j)) t := by
  cases j <;> cases clear
  · exact h.restore (by simp [Mode.ofState,h.cur,h.instance_,localMode,home])
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · exact h.restore (by simp [Mode.ofState,h.cur])
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- Follow the committed lookup and owner check before handing the
body to the selected or disjoint visit argument. -/
theorem transfer (h : Rest r v.before) (run : Completed v)
    (body : ∀ q, blockAt v = some q → State ⟨r,localMode v.job q.key,false⟩ q.start →
      ∀ z, (checkBlock q.sig q.item).run q.start = .ok ((),z) →
        State ⟨r,localMode v.job q.key,false⟩ z) : Rest r v.after := by
  obtain ⟨z,run,outside⟩ := localOutput h run
  rw [dispatch_eq,dispatch] at run
  obtain ⟨key,b,read,callRun⟩ := bindRun run
  have ks : Safe (quiet r (home v.job)) v.job.key := by
    cases v.job <;> unfold Job.key <;> ordinary_writes
  have entered := (ks (localInput h _) read).1
  rw [StateT.run_bind,StateT.run_get,pure_bind] at callRun
  dsimp only at callRun
  have lookupAt : lookup v = .ok (key,signature (b.callables.get? key),b) := by
    rw [lookup,read,okBind]; rfl
  cases hs : signature (b.callables.get? key) with
  | none =>
    rw [hs] at callRun lookupAt
    cases callRun
    exact outside entered
  | some sig =>
    rw [hs] at callRun lookupAt
    unfold call at callRun
    obtain ⟨o,y,owner,h₁⟩ := bindRun callRun
    obtain ⟨args,u,pars,h₂⟩ := bindRun h₁
    cases parametersUnchanged pars
    have getOwner : Safe (quiet r (home v.job)) v.job.owner := by
      cases v.job <;> unfold Job.owner <;> ordinary_writes
    have before := (getOwner entered owner).1
    let q : BodyHistory.Block := ⟨key,v.job.item,sig,{v.job.mark key y with selfTy? := o,body := args}⟩
    have hit : blockAt v = some q := by
      rw [blockAt,lookupAt]
      change (enter v.job key sig b).toOption = _
      simp only [enter,owner,okBind,pars]; rfl
    rw [StateT.run_bind,StateT.run_modify,pure_bind] at h₂
    obtain ⟨⟨⟩,a,inside,clear⟩ := bindRun h₂
    simp only [Check.withSelfTy,StateT.run_bind,StateT.run_get,StateT.run_modify,
      pure_bind,StateT.run_pure] at inside
    obtain ⟨⟨_,b'⟩,called,reset⟩ := bindResult inside
    cases reset
    have nested := BodyHistory.Pass.uncatch called (fun _ => ⟨_,rfl⟩)
    simp only [Check.withBody,StateT.run_bind,StateT.run_get,StateT.run_modify,
      pure_bind,StateT.run_pure] at nested
    obtain ⟨⟨_,d⟩,done,reset⟩ := bindResult nested
    cases reset
    have actual := BodyHistory.Pass.uncatch done (fun _ => ⟨_,rfl⟩)
    have kept := body q hit (marked before) d actual
    refine outside (unmark (key := q.key) ?_ clear)
    exact kept.restore kept.mode rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem Safe.checkedBlock {q : BodyHistory.Block} (good : Good k q.item.body) :
    Safe k (checkBlock q.sig q.item) := by
  unfold checkBlock
  split
  · exact Safe.stepBlock _ _ good
  · exact seq (Safe.fnBlock _ _ good) (fun _ _ => ret trivial)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Ordinary
