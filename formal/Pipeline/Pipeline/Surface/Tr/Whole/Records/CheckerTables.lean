import Pipeline.Surface.Tr.Whole.Records.CheckerLemmas

/-! F0019, #440. Cut the successful schedule on either side of an
actual visit. A queue pop and the restoration of locals change no
type declaration. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory
open _root_.Surface
open _root_.Surface.Check (St M Diag)
open Pass

variable {g : Graph} {m : String} {s t u st : St} {w : History g m st}
  {xs ys : List Visit}

namespace Pass

/-- Unlike Progress, this projection survives a queue pop. -/
structure During (s t : St) : Prop extends Tables s t where
  clear : t.opaqueTys = s.opaqueTys

theorem Progress.during (e : Progress true s t) : During s t := ⟨e.tables rfl,e.clear⟩

theorem During.refl (s : St) : During s s := ⟨.refl _,rfl⟩

theorem During.trans (a : During s t) (b : During t u) : During s u :=
  ⟨a.toTables.trans b.toTables,b.clear.trans a.clear⟩

structure Interval (s t : St) (xs : List Visit) : Prop where
  total : During s t
  cut : ∀ v ∈ xs, During s v.before ∧ During v.after t

theorem Interval.append (a : Interval s t xs) (b : Interval t u ys) :
    Interval s u (xs ++ ys) := by
  refine ⟨a.total.trans b.total,?_⟩
  intro v h
  rcases List.mem_append.mp h with l | r
  · exact ⟨(a.cut v l).1,(a.cut v l).2.trans b.total⟩
  · exact ⟨a.total.trans (b.cut v r).1,(b.cut v r).2⟩

private theorem queueInterval {n} (run : (queue n).run s = .ok (xs,t))
    (visits : ∀ v ∈ xs, Completed v) : Interval s t xs := by
  suffices Interval s t ([] ++ xs) from this
  refine (drain (xs := []) (P := Interval s) (Q := Completed) ?_
    run ⟨.refl _,by simp⟩ visits).2
  intro b prev mb ms z _ before job
  have pop : During b {b with pending := ms} :=
    ⟨.same rfl rfl rfl rfl rfl rfl rfl,rfl⟩
  have check : Progress true {b with pending := ms} z :=
    (Safe.job (.instanceOf mb)).progress job
  exact before.append ⟨pop.trans check.during,by
    intro v h; cases List.mem_singleton.mp h; exact ⟨pop,.refl _⟩⟩

theorem intervals (p : Phases w) : Interval p.declared st w.visits := by
  have all := w.completed
  rw [p.visits] at all ⊢
  obtain ⟨pre,late⟩ := List.forall_mem_append.mp all
  have first := queueInterval p.first (List.forall_mem_append.mp pre).2
  have last := queueInterval p.second late
  have jobs := direct p.calls
  have ordinary : Interval p.declared p.beforeEarly p.direct :=
    ⟨jobs.effect.during,fun v h => ⟨(jobs.steps v h).1.during,(jobs.steps v h).2.during⟩⟩
  have middle : Progress true p.defined p.lowered :=
    (show Pass.Safe (Check.inUnit 0 (Check.lowerModel false)) by checker_effect).progress p.model
  have finish : Progress true p.drained w.final :=
    (show Pass.Safe Check.markRecursion by unfold Check.markRecursion; checker_effect).progress p.finish
  have out : During w.final st := by
    apply (show ∀ z : St, z = {w.final with effects := st.effects} → During w.final z from ?_) _ w.output
    rintro z rfl; exact ⟨.same rfl rfl rfl rfl rfl rfl rfl,rfl⟩
  have post := finish.during.trans out
  have endPart : Interval p.defined st p.late :=
    ⟨middle.during.trans (last.total.trans post),
      fun v h => ⟨middle.during.trans (last.cut v h).1,(last.cut v h).2.trans post⟩⟩
  exact (ordinary.append first).append endPart

theorem noOpaque (w : History g m st) : st.opaqueTys = [] := by
  obtain ⟨p⟩ := phases w
  rw [(intervals p).total.clear,(setupRun p.setup).2.2.1,
    recordingStartOfStable (w := w) (resolvedInputStability w)]
  rfl

end Pass

private theorem localEnd {v : Visit} (h : Completed v) :
    ∃ z, v.job.definition.run (v.job.localState v.before) = .ok ((),z) ∧ Tables z v.after := by
  obtain ⟨j,b,a⟩ := v
  cases j with
  | ordinary unit hdr =>
    obtain ⟨o,i,f⟩ := hdr
    obtain ⟨z,run,rfl⟩ := inUnitEffect (i := unit) (f := Check.defineCallable o i f)
      (s := b) (t := a) (a := ()) h
    exact ⟨z,run,.same rfl rfl rfl rfl rfl rfl rfl⟩
  | instanceOf mb =>
    obtain ⟨z,run,rfl⟩ := inUnitEffect (i := mb.unit)
      (f := Check.withSubst mb.subst (Check.defineMono mb)) (s := b) (t := a) (a := ()) h
    simp only [Check.withSubst,StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind,
      StateT.run_pure] at run
    obtain ⟨⟨_,y⟩,good,last⟩ := bindResult run
    cases last
    exact ⟨y,uncatch good (fun _ => ⟨_,rfl⟩),.same rfl rfl rfl rfl rfl rfl rfl⟩

/-- Both the state before the block and its actual result lie between
the visit endpoints. The checker restores body, Self and substitution. -/
theorem blockTables {v : Visit} {p : Block} (h : Completed v) (pos : blockAt v = some p)
    (action : p.sig.action = true) :
    Tables v.before p.start ∧ ∃ z, (Check.stepBlock p.item.body p.sig.result).run p.start =
      .ok ((),z) ∧ Tables z v.after := by
  obtain ⟨z,run,out⟩ := localEnd h
  rw [dispatch_eq,dispatch] at run
  obtain ⟨k,b,key,body⟩ := bindRun run
  rw [StateT.run_bind,StateT.run_get,pure_bind] at body
  simp only [blockAt,lookup,key,okBind] at pos
  cases hs : signature (b.callables.get? k) with
  | none => rw [hs] at pos; contradiction
  | some sig =>
    rw [hs] at pos
    dsimp only at body
    rw [hs] at body
    unfold call at body
    obtain ⟨o,y,owner,h₁⟩ := bindRun body
    obtain ⟨args,u,pars,h₂⟩ := bindRun h₁
    change (enter v.job k sig b).toOption = some p at pos
    simp only [enter,owner,okBind,pars] at pos
    cases pos
    have before : Tables v.before (v.job.localState v.before) := by
      cases v.job <;> exact .same rfl rfl rfl rfl rfl rfl rfl
    have one := (show Pass.Safe v.job.key by cases v.job <;> unfold Job.key <;> checker_effect).tables key
    have two := (show Pass.Safe v.job.owner by cases v.job <;> unfold Job.owner <;> checker_effect).tables owner
    have three := (show Pass.Safe (parameters v.job.item sig o) by unfold parameters; checker_effect).tables pars
    constructor
    · apply (before.trans (one.trans (two.trans three))).trans
      cases v.job <;> exact .same rfl rfl rfl rfl rfl rfl rfl
    rw [StateT.run_bind,StateT.run_modify,pure_bind] at h₂
    obtain ⟨⟨⟩,q,inside,clear⟩ := bindRun h₂
    have cleanup := (show Pass.Safe (Job.clear v.job) by cases v.job <;> unfold Job.clear <;>
      checker_effect).tables clear
    simp only [Check.withSelfTy,StateT.run_bind,StateT.run_get,StateT.run_modify,
      pure_bind,StateT.run_pure] at inside
    obtain ⟨⟨_,a⟩,called,reset⟩ := bindResult inside
    cases reset
    have nested := uncatch called (fun _ => ⟨_,rfl⟩)
    simp only [Check.withBody,StateT.run_bind,StateT.run_get,StateT.run_modify,
      pure_bind,StateT.run_pure] at nested
    obtain ⟨⟨_,d⟩,done,reset⟩ := bindResult nested
    cases reset
    have actual := uncatch done (fun _ => ⟨_,rfl⟩)
    change sig.action = true at action
    rw [checkBlock,ite_eq_left action] at actual
    refine ⟨d,actual,?_⟩
    apply Tables.trans _ (cleanup.trans out)
    exact .same rfl rfl rfl rfl rfl rfl rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory
