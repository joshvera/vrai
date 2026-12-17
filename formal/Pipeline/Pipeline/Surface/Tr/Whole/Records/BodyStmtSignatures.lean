import Pipeline.Surface.Tr.Whole.Records.CheckerTables

/-! F0019, #440. Follow a signature read in the middle of a checked
action to the final table. A caller can see a signature before the
corresponding definition runs, or even before its job is dequeued. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Calls
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory
open BodyHistory.Pass

variable {s t u st : St} {xs ys : List Visit} {g : Graph} {m : String} {w : History g m st}

/-- Every function or action already has its paired declaration. -/
def Paired (s : St) : Prop :=
  ∀ {k a}, signature (s.callables.get? k) = some a → ∃ f home, Declaration s k f home a

theorem pairedSetup (p : Phases w) (unique : Unique p.declared) : Paired p.declared := by
  have empty : Account w.source [] := by
    rw [recordingStartOfStable (w := w) (resolvedInputStability w)]
    constructor
    · intro k a hit
      simp [BodyEntry.recordingStart,signature] at hit
    · simp
    · simp [BodyEntry.recordingStart]
  have book := (setupRun p.setup).2.2.2.2 empty unique
  intro k a hit
  rcases book.coverage k a hit with ⟨j,mem,rfl⟩ | ⟨mb,mem,rfl⟩
  · exact ⟨_,_,(book.listed j mem).2.2 a hit⟩
  · obtain ⟨b,decl⟩ := book.pending mb mem
    cases Option.some.inj (decl.callable.symm.trans hit)
    exact ⟨_,_,decl⟩

/-- Keep only the callable consequences of growth. Unlike the pending
list, these also survive queue pops and restoration of local state. -/
structure Link (s t : St) : Prop where
  order : s.callableOrder <:+ t.callableOrder
  next : t.callableOrder.Nodup → Paired s → Paired t
  keep : t.callableOrder.Nodup → ∀ {k f home a},
    Declaration s k f home a → Declaration t k f home a

theorem Link.same (order : t.callableOrder = s.callableOrder) (calls : t.callables = s.callables)
    (items : t.fnDefs = s.fnDefs) : Link s t := by
  have keep {k f home a} (d : Declaration s k f home a) : Declaration t k f home a :=
    ⟨by rw [items,d.item],by rw [calls,d.callable],d.kind,d.arity⟩
  refine ⟨by rw [order]; exact List.suffix_refl _,?_,fun _ _ _ _ _ d => keep d⟩
  intro _ prior k a hit
  rw [calls] at hit
  obtain ⟨_,_,decl⟩ := prior hit
  exact ⟨_,_,keep decl⟩

theorem Link.trans (x : Link s t) (y : Link t u) : Link s u :=
  ⟨x.order.trans y.order,
    fun nd h => y.next nd (x.next (y.order.sublist.nodup nd) h),
    fun nd _ _ _ _ h => y.keep nd (x.keep (y.order.sublist.nodup nd) h)⟩

theorem Link.ofEffect (eff : Effect true s t) : Link s t := by
  refine ⟨eff.order,?_,fun nd => (eff.growth nd).retain⟩
  intro nd prior k a hit
  have growth := eff.growth nd
  obtain ⟨_,_,fresh,coverage⟩ := growth.enqueue
  rcases coverage k a hit with old | ⟨mb,mem,rfl⟩
  · obtain ⟨_,_,decl⟩ := prior old
    exact ⟨_,_,growth.retain decl⟩
  · obtain ⟨b,decl⟩ := fresh mb mem
    cases Option.some.inj (decl.callable.symm.trans hit)
    exact ⟨_,_,decl⟩

private structure SpanOf (s t : St) (xs : List Visit) : Prop where
  total : Link s t
  cut : ∀ v ∈ xs, Link s v.before ∧ Link v.after t

private theorem SpanOf.append (x : SpanOf s t xs) (y : SpanOf t u ys) :
    SpanOf s u (xs ++ ys) := by
  refine ⟨x.total.trans y.total,?_⟩
  intro v mem
  rcases List.mem_append.mp mem with l | r
  · exact ⟨(x.cut _ l).1,(x.cut _ l).2.trans y.total⟩
  · exact ⟨x.total.trans (y.cut _ r).1,(y.cut _ r).2⟩

private theorem queueLinks {n} (run : (queue n).run s = .ok (xs,t))
    (visits : ∀ v ∈ xs, Completed v) : SpanOf s t xs := by
  suffices SpanOf s t ([] ++ xs) from this
  refine (drain (xs := []) (P := SpanOf s) (Q := Completed) ?_
    run ⟨.same rfl rfl rfl,by simp⟩ visits).2
  intro b prev mb ms z _ before job
  have pop : Link b {b with pending := ms} := .same rfl rfl rfl
  have check := Link.ofEffect ((Pass.Safe.job (.instanceOf mb)).run job)
  exact before.append ⟨pop.trans check,by
    intro v h; cases List.mem_singleton.mp h; exact ⟨pop,.same rfl rfl rfl⟩⟩

theorem visitLinks (p : Phases w) (v : Visit) (mem : v ∈ w.visits) :
    Link p.declared v.before ∧ Link v.after st := by
  have all := w.completed
  rw [p.visits] at all
  obtain ⟨pre,late⟩ := List.forall_mem_append.mp all
  have first := queueLinks p.first (List.forall_mem_append.mp pre).2
  have last := queueLinks p.second late
  have jobs := direct p.calls
  have ordinary : SpanOf p.declared p.beforeEarly p.direct :=
    ⟨.ofEffect jobs.effect.toEffect,fun v h =>
      ⟨.ofEffect (jobs.steps v h).1.toEffect,.ofEffect (jobs.steps v h).2.toEffect⟩⟩
  have middle := Link.ofEffect (Pass.model p)
  have finish := Link.ofEffect ((show Pass.Safe Check.markRecursion by
    unfold Check.markRecursion; checker_effect).run p.finish)
  have out : Link w.final st := by
    apply (show ∀ z : St, z = {w.final with effects := st.effects} → Link w.final z from ?_) _ w.output
    rintro z rfl; exact .same rfl rfl rfl
  have post := finish.trans out
  have endPart : SpanOf p.defined st p.late :=
    ⟨middle.trans (last.total.trans post),
      fun v h => ⟨middle.trans (last.cut v h).1,(last.cut v h).2.trans post⟩⟩
  rw [p.visits] at mem
  exact ((ordinary.append first).append endPart).cut v mem

/-- Opening the job sets the unit and substitution. Closing it restores
those fields even if the body added more signatures. -/
private theorem localRun {v : Visit} (h : Completed v) :
    ∃ z, v.job.definition.run (v.job.localState v.before) = .ok ((),z) ∧ Link z v.after := by
  obtain ⟨j,b,a⟩ := v
  cases j with
  | ordinary unit hdr =>
    obtain ⟨o,i,f⟩ := hdr
    obtain ⟨z,run,rfl⟩ := inUnitEffect (i := unit) (f := Check.defineCallable o i f)
      (s := b) (t := a) (a := ()) h
    exact ⟨z,run,.same rfl rfl rfl⟩
  | instanceOf mb =>
    obtain ⟨z,run,rfl⟩ := inUnitEffect (i := mb.unit)
      (f := Check.withSubst mb.subst (Check.defineMono mb)) (s := b) (t := a) (a := ()) h
    simp only [Check.withSubst,StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind,
      StateT.run_pure] at run
    obtain ⟨⟨_,y⟩,good,last⟩ := bindResult run
    cases last
    exact ⟨y,uncatch good (fun _ => ⟨_,rfl⟩),.same rfl rfl rfl⟩

/-- Link the block at this position to both ends of its visit. In
particular owner resolution can allocate before the block starts. -/
theorem blockLinks {v : Visit} {p : BodyHistory.Block} (h : Completed v)
    (pos : blockAt v = some p) (action : p.sig.action = true) :
    Link v.before p.start ∧ ∃ z, (Check.stepBlock p.item.body p.sig.result).run p.start =
      .ok ((),z) ∧ Link z v.after := by
  obtain ⟨z,run,out⟩ := localRun h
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
    constructor
    · have start : Link v.before (v.job.localState v.before) := by
        cases v.job <;> exact .same rfl rfl rfl
      have one := (show Pass.Safe v.job.key by cases v.job <;> unfold Job.key <;> checker_effect).run (b := true) key
      have two := (show Pass.Safe v.job.owner by cases v.job <;> unfold Job.owner <;> checker_effect).run (b := true) owner
      have three := (show Pass.Safe (parameters v.job.item sig o) by unfold parameters; checker_effect).run (b := true) pars
      apply (start.trans (.ofEffect (one.trans (two.trans three)))).trans
      cases v.job <;> exact .same rfl rfl rfl
    rw [StateT.run_bind,StateT.run_modify,pure_bind] at h₂
    obtain ⟨⟨⟩,q,inside,clear⟩ := bindRun h₂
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
    have cleanup := Link.ofEffect ((show Pass.Safe v.job.clear by
      cases v.job <;> unfold Job.clear <;> checker_effect).run clear)
    refine ⟨d,actual,Link.trans ?_ (cleanup.trans out)⟩
    exact .same rfl rfl rfl

/-- No uniqueness assumption about a prefix is needed. Selection
already checks the final log, and each intermediate log is a suffix. -/
theorem blockSignature {rs} (selected : BodyLimits.roots st = .ok rs)
    {i p} (visit : At w i p) (action : p.sig.action = true) :
    ∃ z, (Check.stepBlock p.item.body p.sig.result).run p.start = .ok ((),z) ∧
      ∀ {a : St}, Link p.start a → Link a z → ∀ {k sig},
        signature (a.callables.get? k) = some sig →
        signature (st.callables.get? k) = some sig := by
  obtain ⟨v,hv,atV⟩ := Option.bind_eq_some_iff.mp visit.position
  have mem := List.mem_of_getElem? hv
  obtain ⟨ph⟩ := phases w
  obtain ⟨before,after⟩ := visitLinks ph v mem
  obtain ⟨entry,z,run,exit⟩ := blockLinks (w.completed _ mem) atV action
  refine ⟨z,run,?_⟩
  intro a left right k sig read
  have pre := before.trans (entry.trans left)
  have post := right.trans (exit.trans after)
  have final := unique (BodyLimits.roots_distinctDeclarations selected)
  have init := ((direct ph.calls).effect.toEffect.trail.trans (logs ph).1).unique final
  obtain ⟨_,_,decl⟩ := pre.next (post.order.sublist.nodup final.order) (pairedSetup ph init) read
  exact (post.keep final.order decl).callable

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Calls
