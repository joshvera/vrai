import Pipeline.Surface.Tr.Whole.Records.BodyStmtLogModel
import Pipeline.Surface.Tr.Whole.Records.BodySlotCharge

/-! F0019, #440. Cut the committed visit immediately after its block.
Outside the block a visit can resolve names, but cannot write an
instance resolution of its own. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Log
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory

variable {s t u : St} {v : Visit} {k : String}

def Unchanged (k : String) (s t : St) :=
  ∀ i, t.monoRes.get? (k,i) = s.monoRes.get? (k,i)

theorem Unchanged.trans (a : Unchanged k s t) (b : Unchanged k t u) :
    Unchanged k s u := fun i => (b i).trans (a i)

structure Between (s t : St) : Prop extends History true s t where
  idle : owner s = none → owner t = none
  quiet : owner s = none → ∀ k, Unchanged k s t

theorem Progress.between (h : Progress true s t) : Between s t :=
  ⟨h.toHistory,h.mode.trans,fun off k => h.other k (by rw [off]; simp)⟩

theorem Between.trans (a : Between s t) (b : Between t u) : Between s u :=
  ⟨a.toHistory.trans b.toHistory,b.idle ∘ a.idle,
    fun off k => (a.quiet off k).trans (b.quiet (a.idle off) k)⟩

/-- The final inUnit and optional withSubst restoration. -/
def restoreVisit (v : Visit) (s : St) : St :=
  match v.job with
  | .ordinary .. => {s with cur := v.before.cur}
  | .instanceOf .. => {s with cur := v.before.cur, tySubst := v.before.tySubst}

/-- Keep the actual receiver and scope changes for observers that
cannot treat arbitrary writes outside the dispatch tables as passive. -/
inductive VisitRoute (v : Visit) : Prop where
  | skip (miss : blockAt v = none) (same : v.after = restoreVisit v (v.job.localState v.before))
  | body {q : BodyHistory.Block} {o y args d z}
      (hit : blockAt v = some q)
      (own : v.job.owner.run (v.job.localState v.before) = .ok (o,y))
      (mark : q.start = {v.job.mark q.key y with selfTy? := o,body := args})
      (run : (checkBlock q.sig q.item).run q.start = .ok ((),d))
      (reset : v.job.clear.run
        {d with body := (v.job.mark q.key y).body,selfTy? := (v.job.mark q.key y).selfTy?} =
        .ok ((),z))
      (exit : v.after = restoreVisit v z)

structure VisitLog (v : Visit) : Prop extends History true v.before v.after where
  route : VisitRoute v
  origins : Registry.Keep v.before v.after
  dispatchTables : v.after.resAt = v.before.resAt ∨
    ∃ q o y z, blockAt v = some q ∧
      v.job.owner.run (v.job.localState v.before) = .ok (o,y) ∧
      q.start.resAt = y.resAt ∧
      (checkBlock q.sig q.item).run q.start = .ok ((),z) ∧ v.after.resAt = z.resAt
  idle : owner v.before = none → owner v.after = none
  quiet : owner v.before = none → ∀ k, (∀ q, blockAt v = some q → owner q.start ≠ some k) →
    Unchanged k v.before v.after
  block : ∀ q, blockAt v = some q →
    q.start.cur = Slots.home v.job ∧ (Slots.generated v.job = true → owner q.start = some q.key) ∧
    ∃ z, (checkBlock q.sig q.item).run q.start = .ok ((),z) ∧ History true z v.after ∧ Pass.Tables z v.after ∧
      (owner v.before = none → ∀ j, Unchanged j v.before q.start) ∧
      ∀ j, Unchanged j z v.after

private theorem localEnd (h : Completed v) :
    ∃ z, v.job.definition.run (v.job.localState v.before) = .ok ((),z) ∧ Between z v.after ∧
      (∀ k, Unchanged k z v.after) ∧ Pass.Tables z v.after ∧ Registry.Keep z v.after ∧
      v.after.resAt = z.resAt ∧ v.after = restoreVisit v z := by
  obtain ⟨j,b,a⟩ := v
  cases j with
  | ordinary unit hdr =>
    obtain ⟨o,i,f⟩ := hdr
    obtain ⟨z,run,rfl⟩ := Pass.inUnitEffect (i := unit) (f := Check.defineCallable o i f)
      (s := b) (t := a) (a := ()) h
    exact ⟨z,run,Progress.between (by apply sameFields <;> rfl),fun _ _ => rfl,.same rfl rfl rfl rfl rfl rfl rfl,.same rfl rfl rfl,rfl,rfl⟩
  | instanceOf mb =>
    obtain ⟨z,run,rfl⟩ := Pass.inUnitEffect (i := mb.unit)
      (f := Check.withSubst mb.subst (Check.defineMono mb)) (s := b) (t := a) (a := ()) h
    simp only [Check.withSubst,StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind,
      StateT.run_pure] at run
    obtain ⟨⟨_,y⟩,good,last⟩ := bindResult run
    cases last
    exact ⟨y,Pass.uncatch good (fun _ => ⟨_,rfl⟩),
      ⟨⟨rfl,rfl,fun _ => id,fun _ _ => id,fun _ _ => id,fun _ _ => id,fun _ _ h _ => ⟨_,h,rfl⟩⟩,id,fun _ _ _ => rfl⟩,fun _ _ => rfl,
      .same rfl rfl rfl rfl rfl rfl rfl,.same rfl rfl rfl,rfl,rfl⟩

private theorem clear {j : Job} {o b} (h : j.clear.run {s with selfTy? := o,body := b} = .ok ((),t)) :
    History true s t ∧ owner t = none ∧ (∀ k, Unchanged k s t) ∧ Pass.Tables s t ∧ Registry.Keep s t ∧
      t.resAt = s.resAt := by
  cases j <;> cases h <;>
    exact ⟨⟨rfl,rfl,fun _ => id,fun _ _ => id,fun _ _ => id,fun _ _ => id,fun _ _ h _ => ⟨_,h,rfl⟩⟩,
      by simp [owner],fun _ _ => rfl,.same rfl rfl rfl rfl rfl rfl rfl,.same rfl rfl rfl,rfl⟩

private theorem keyState {j : Job} (run : j.key.run s = .ok (k,t)) : t = s := by
  cases j with
  | instanceOf => cases run; rfl
  | ordinary u h =>
    change (Check.callableKey h.1 h.2.2 h.2.1).run s = _ at run
    rw [Pass.keyRun s h] at run
    cases run; rfl

theorem visitLog (h : Completed v) : VisitLog v := by
  obtain ⟨z,run,out,same,exitTables,exitOrigins,exitRes,restore⟩ := localEnd h
  rw [dispatch_eq,dispatch] at run
  obtain ⟨k,b,key,body⟩ := bindRun run
  rw [StateT.run_bind,StateT.run_get,pure_bind] at body
  dsimp only at body
  have read : lookup v = .ok (k,signature (b.callables.get? k),b) := by
    rw [lookup,key,okBind]; rfl
  have first : Between v.before (v.job.localState v.before) := by
    cases v.job <;> exact ⟨⟨rfl,rfl,fun _ => id,fun _ _ => id,fun _ _ => id,fun _ _ => id,fun _ _ h _ => ⟨_,h,rfl⟩⟩,id,fun _ _ _ => rfl⟩
  have enterOrigins : Registry.Keep v.before (v.job.localState v.before) := by
    cases v.job <;> exact .same rfl rfl rfl
  have one := (show Safe v.job.key by cases v.job <;> unfold Job.key <;> check_log).run key
  have home : b.cur = Slots.home v.job := by
    have e : Pass.Effect true (v.job.localState v.before) b :=
      (show Pass.Safe v.job.key by cases v.job <;> unfold Job.key <;> checker_effect).run key
    rw [e.cur]; cases v.job <;> rfl
  have unchanged := keyState key
  cases hs : signature (b.callables.get? k) with
  | none =>
    rw [hs] at body read
    have empty : blockAt v = none := by rw [blockAt,read]; rfl
    cases body
    have keep := (first.trans one.between).trans out
    exact ⟨keep.toHistory,.skip empty (by rw [restore,unchanged]),
      (enterOrigins.trans (one.origins rfl)).trans exitOrigins,
      .inl (exitRes.trans ((congrArg St.resAt unchanged).trans (by cases v.job <;> rfl))),
      keep.idle,fun off k _ => keep.quiet off k,by simp [empty]⟩
  | some sig =>
    rw [hs] at body read
    unfold call at body
    obtain ⟨o,y,own,h₁⟩ := bindRun body
    obtain ⟨args,u,pars,h₂⟩ := bindRun h₁
    cases parametersUnchanged pars
    have two := (show Safe v.job.owner by cases v.job <;> unfold Job.owner <;> check_log).run own
    have before := (first.trans one.between).trans two.between
    let q : BodyHistory.Block := ⟨k,v.job.item,sig,{v.job.mark k y with selfTy? := o,body := args}⟩
    have hit : blockAt v = some q := by
      rw [blockAt,read]
      change (enter v.job k sig b).toOption = _
      simp only [enter,own,okBind,pars]; rfl
    have mark : History true y q.start ∧ ∀ k, Unchanged k y q.start := by
      unfold q
      cases v.job <;> exact ⟨⟨rfl,rfl,fun _ => id,fun _ _ => id,fun _ _ => id,fun _ _ => id,fun _ _ h _ => ⟨_,h,rfl⟩⟩,fun _ _ => rfl⟩
    rw [StateT.run_bind,StateT.run_modify,pure_bind] at h₂
    obtain ⟨⟨⟩,a,inside,reset⟩ := bindRun h₂
    simp only [Check.withSelfTy,StateT.run_bind,StateT.run_get,StateT.run_modify,
      pure_bind,StateT.run_pure] at inside
    obtain ⟨⟨_,b'⟩,called,last⟩ := bindResult inside
    cases last
    have nested := Pass.uncatch called (fun _ => ⟨_,rfl⟩)
    simp only [Check.withBody,StateT.run_bind,StateT.run_get,StateT.run_modify,
      pure_bind,StateT.run_pure] at nested
    obtain ⟨⟨_,d⟩,done,last⟩ := bindResult nested
    cases last
    have actual : (checkBlock q.sig q.item).run q.start = .ok ((),d) :=
      Pass.uncatch done (fun _ => ⟨_,rfl⟩)
    have keep := (show Safe (checkBlock q.sig q.item) by unfold checkBlock; check_log).run actual
    obtain ⟨endLog,idle,last,cleanup,clearOrigins,clearRes⟩ := clear (s := d) reset
    have after := endLog.trans out.toHistory
    have entry : Registry.Keep y q.start := by
      unfold q
      cases v.job <;> exact .same rfl rfl rfl
    have origins := enterOrigins.trans ((one.origins rfl).trans ((two.origins rfl).trans
      (entry.trans ((keep.origins rfl).trans (clearOrigins.trans exitOrigins)))))
    refine ⟨before.toHistory.trans (mark.1.trans (keep.toHistory.trans after)),
      .body hit (by rw [← unchanged]; exact own) rfl actual reset restore,origins,?_,
      fun _ => out.idle idle,?_,?_⟩
    · exact .inr ⟨q,o,y,d,hit,by rw [← unchanged]; exact own,
        by unfold q; cases v.job <;> rfl,actual,exitRes.trans clearRes⟩
    · intro off j ok
      exact (before.quiet off j).trans ((mark.2 j).trans
        (Unchanged.trans (keep.other j (ok q hit)) ((last j).trans (same j))))
    · intro p hp
      cases Option.some.inj (hp.symm.trans hit)
      refine ⟨(Pass.entered (j := v.job) (k := k) (a := sig) (s := b) (p := q)
        (by simp only [enter,own,okBind,pars]; rfl)).2.2.1.trans home,?_,d,actual,after,
        cleanup.trans exitTables,fun off j => (before.quiet off j).trans (mark.2 j),
        fun j => (last j).trans (same j)⟩
      unfold q
      cases v.job <;> simp [Slots.generated,Job.mark,owner]

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Log
