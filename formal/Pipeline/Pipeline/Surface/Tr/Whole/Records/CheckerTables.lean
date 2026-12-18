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

/-- Selection checks the final registration log for duplicates.
Every earlier log is a suffix, including across job pops. -/
structure CallFrame (s t : St) : Prop where
  order : s.callableOrder <:+ t.callableOrder
  read : t.callableOrder.Nodup → ∀ {k c},
    s.callables.get? k = some c → t.callables.get? k = some c

theorem CallFrame.same (order : t.callableOrder = s.callableOrder)
    (calls : t.callables = s.callables) : CallFrame s t :=
  ⟨by rw [order]; exact List.suffix_refl _,fun _ _ _ h => by rwa [calls]⟩

theorem CallFrame.trans (x : CallFrame s t) (y : CallFrame t u) : CallFrame s u :=
  ⟨x.order.trans y.order,fun nd _ _ h => y.read nd (x.read (y.order.sublist.nodup nd) h)⟩

/-- Every callable signature at an earlier cut has a committed body
and a matching definition in the selected recording. -/
theorem CallFrame.committed {rs key row a} (later : CallFrame s st) (w : History g m st)
    (selected : BodyLimits.roots st = .ok rs)
    (hit : s.callables.get? key = some row) (kind : signature (some row) = some a) :
    ∃ i q, At w i q ∧ q.key = key ∧ Declaration st key q.item q.start.cur a := by
  have last := later.read (unique (BodyLimits.roots_distinctDeclarations selected)).order hit
  have sig := (congrArg signature last).trans kind
  obtain ⟨i,q,pos,rfl⟩ := callableCoverage w selected sig
  have decl := declarationPreservation selected pos
  exact ⟨i,q,pos,rfl,Option.some.inj (decl.callable.symm.trans sig) ▸ decl⟩

theorem Effect.calls {locked} (e : Effect locked s t) : CallFrame s t :=
  ⟨e.order,fun nd => (e.growth nd).read⟩

/-- Unlike Progress, this projection survives a queue pop. -/
structure During (s t : St) : Prop extends Tables s t where
  clear : t.opaqueTys = s.opaqueTys
  bounds : BoundFrame s t
  resolutions : ResFrame s t
  constants : t.consts = s.consts
  calls : CallFrame s t
  clashes : ClashFrame s t
  getters : GetterFrame s t
  patterns : BodyQuant.PatternTrail s t

theorem Progress.during (e : Progress true s t) : During s t :=
  ⟨e.tables rfl,e.clear,e.bounds,e.resolutions,e.constants,e.toEffect.calls,e.clashes,e.getters,e.patterns⟩

theorem During.refl (s : St) : During s s := ⟨.refl _,rfl,.same rfl rfl,.same rfl rfl rfl,rfl,.same rfl rfl,.same rfl,.same rfl rfl,.same rfl rfl rfl⟩

theorem During.trans (a : During s t) (b : During t u) : During s u :=
  ⟨a.toTables.trans b.toTables,b.clear.trans a.clear,a.bounds.trans b.bounds,
    a.resolutions.trans b.resolutions,b.constants.trans a.constants,a.calls.trans b.calls,a.clashes.trans b.clashes,a.getters.trans b.getters b.calls.order,
    a.patterns.trans b.patterns⟩

structure Interval (s t : St) (xs : List Visit) : Prop where
  total : During s t
  record : t.record = s.record
  writers : t.callableOrder.Nodup → NewBounds s t
  cut : ∀ v ∈ xs, During s v.before ∧ During v.after t

theorem Interval.append (a : Interval s t xs) (b : Interval t u ys) :
    Interval s u (xs ++ ys) := by
  refine ⟨a.total.trans b.total,b.record.trans a.record,fun nd =>
    (a.writers (b.total.calls.order.sublist.nodup nd)).trans (b.writers nd) b.total.bounds
      b.record b.total.calls.order b.total.resolutions (b.total.calls.read nd),?_⟩
  intro v h
  rcases List.mem_append.mp h with l | r
  · exact ⟨(a.cut v l).1,(a.cut v l).2.trans b.total⟩
  · exact ⟨a.total.trans (b.cut v r).1,(b.cut v r).2⟩

/-- A queue drain preserves the recorded tables across both job checks
and the pops between them. This also gives the individual visit cuts. -/
theorem queueInterval {n} (run : (queue n).run s = .ok (xs,t))
    (visits : ∀ v ∈ xs, Completed v) : Interval s t xs := by
  suffices Interval s t ([] ++ xs) from this
  refine (drain (xs := []) (P := Interval s) (Q := Completed) ?_
    run ⟨.refl _,rfl,fun _ => .same rfl,by simp⟩ visits).2
  intro b prev mb ms z _ before job
  have pop : During b {b with pending := ms} :=
    ⟨.same rfl rfl rfl rfl rfl rfl rfl,rfl,.same rfl rfl,.same rfl rfl rfl,rfl,.same rfl rfl,.same rfl,.same rfl rfl,.same rfl rfl rfl⟩
  have check : Progress true {b with pending := ms} z :=
    (Safe.job (.instanceOf mb)).progress job
  exact before.append ⟨pop.trans check.during,check.record,check.writers,by
    intro v h; cases List.mem_singleton.mp h; exact ⟨pop,.refl _⟩⟩

theorem intervals (p : Phases w) : Interval p.declared st w.visits := by
  have all := w.completed
  rw [p.visits] at all ⊢
  obtain ⟨pre,late⟩ := List.forall_mem_append.mp all
  have first := queueInterval p.first (List.forall_mem_append.mp pre).2
  have last := queueInterval p.second late
  have jobs := direct p.calls
  have ordinary : Interval p.declared p.beforeEarly p.direct :=
    ⟨jobs.effect.during,jobs.effect.record,jobs.effect.writers,
      fun v h => ⟨(jobs.steps v h).1.during,(jobs.steps v h).2.during⟩⟩
  have middle : Progress true p.defined p.lowered :=
    (show Pass.Safe (Check.inUnit 0 (Check.lowerModel false)) by checker_effect).progress p.model
  have finish : Progress true p.drained w.final :=
    (show Pass.Safe Check.markRecursion by unfold Check.markRecursion; checker_effect).progress p.finish
  have out : During w.final st := by
    apply (show ∀ z : St, z = {w.final with effects := st.effects} → During w.final z from ?_) _ w.output
    rintro z rfl; exact ⟨.same rfl rfl rfl rfl rfl rfl rfl,rfl,.same rfl rfl,.same rfl rfl rfl,rfl,.same rfl rfl,.same rfl,.same rfl rfl,.same rfl rfl rfl⟩
  have model : Interval p.defined p.lowered [] :=
    ⟨middle.during,middle.record,middle.writers,by simp⟩
  have closed : Interval p.drained st [] := by
    refine ⟨finish.during.trans out,?_,?_,by simp⟩
    · exact (congrArg St.record w.output).trans finish.record
    exact Eq.mpr (congrArg (fun z : St => z.callableOrder.Nodup → NewBounds p.drained z)
      w.output) finish.writers
  have endPart : Interval p.defined st p.late := by
    simpa only [List.nil_append,List.append_nil] using (model.append last).append closed
  exact (ordinary.append first).append endPart

/-- A final entry must have been absent at the recording start.
Trace it through all three job streams and the declaration pass,
including checks made while resolving an ordinary header. -/
theorem firstBoundCall {key payload} (w : History g m st)
    (selected : BodyLimits.Declaration.Distinct st)
    (hit : st.boundExprs.get? key = some payload) : BoundCall st key payload := by
  obtain ⟨p⟩ := phases w
  have d := unique selected
  have declared := (direct p.calls).effect.toEffect.trail.unique ((logs p).1.unique d)
  have setup := (setupWithGetters p.setup).2.1 declared
  have later := intervals p
  have all := setup.trans (later.writers d.order) later.total.bounds later.record
    later.total.calls.order later.total.resolutions (later.total.calls.read d.order)
  apply all _ _ _ hit
  rw [recordingStartOfStable (w := w) (resolvedInputStability w)]
  simp [BodyEntry.recordingStart]

/-- Getter declarations start empty. Check each install, then keep it
through both drains, ordinary bodies and model lowering. -/
theorem registeredGetters (w : History g m st)
    (selected : BodyLimits.Declaration.Distinct st) : Getters st := by
  obtain ⟨p⟩ := phases w
  have distinct := unique selected
  have declared := (direct p.calls).effect.toEffect.trail.unique ((logs p).1.unique distinct)
  apply (intervals p).total.getters.valid distinct.order
  apply (setupWithGetters p.setup).1 declared
  rw [recordingStartOfStable (w := w) (resolvedInputStability w)]
  simp [Getters,BodyEntry.recordingStart]

theorem During.getter {o name key ty} (later : During s st)
    (w : History g m st) (selected : BodyLimits.Declaration.Distinct st)
    (row : (o,name,key,ty) ∈ s.derived) :
    ∃ ps, st.callables.get? key = some (.fn ps ty) :=
  registeredGetters w selected (later.getters.keep row)

theorem derivedFieldRow {o name key ty}
    (lookup : (Check.derivedField o name).run s = .ok (some (key,ty),t)) :
    (o,name,key,ty) ∈ t.derived := by
  unfold Check.derivedField at lookup
  obtain ⟨_,_,query,ret⟩ := bindRun lookup
  cases query
  rw [StateT.run_pure] at ret
  obtain ⟨l,⟨owner,n,k,res⟩,r,rows,found,_⟩ :=
    List.findSome?_eq_some_iff.mp (Prod.mk.inj (Except.ok.inj ret)).1
  dsimp only at found
  split at found
  case isFalse => contradiction
  cases Option.some.inj found
  rename_i test
  simp only [Bool.and_eq_true,beq_iff_eq] at test
  rw [← (Prod.mk.inj (Except.ok.inj ret)).2,rows,test.1,test.2]
  simp

/-- Consume the exact lookup exposed by the checked field case. -/
theorem During.derivedField {o name key ty} (later : During s st)
    (w : History g m st) (selected : BodyLimits.Declaration.Distinct st)
    (lookup : (Check.derivedField o name).run s = .ok (some (key,ty),s)) :
    ∃ ps, st.callables.get? key = some (.fn ps ty) :=
  later.getter w selected (derivedFieldRow lookup)

theorem noOpaque (w : History g m st) : st.opaqueTys = [] := by
  obtain ⟨p⟩ := phases w
  rw [(intervals p).total.clear,(setupRun p.setup).2.2.1,
    recordingStartOfStable (w := w) (resolvedInputStability w)]
  rfl

private def Home (v : Visit) :=
  (v.job.localState v.before).cur < v.before.units.size

private theorem queueHomes {n} (run : (queue n).run s = .ok (xs,t))
    (all : ∀ v ∈ xs, Completed v) (start : Located s) :
    Located t ∧ ∀ v ∈ xs, Home v := by
  suffices Located t ∧ ∀ v ∈ [] ++ xs, Home v from this
  refine (drain (xs := []) (P := fun b prev => Located b ∧ ∀ v ∈ prev, Home v)
    (Q := Completed) ?_ run ⟨start,by simp⟩ all).2
  intro b prev mb ms z pop before job
  have good : Located {b with pending := ms} :=
    ⟨before.1.1,before.1.2.1,fun j mem => before.1.2.2 j (by rw [pop]; exact .tail _ mem)⟩
  have effect : Progress true {b with pending := ms} z :=
    (Safe.job (.instanceOf mb)).progress job
  refine ⟨effect.located good,List.forall_mem_append.mpr ⟨before.2,?_⟩⟩
  intro v mem; cases List.mem_singleton.mp mem
  exact (before.1.2.2 mb (by rw [pop]; exact .head _)).1

private theorem homes (w : History g m st) : ∀ v ∈ w.visits, Home v := by
  obtain ⟨p⟩ := phases w
  have all := w.completed
  rw [p.visits] at all ⊢
  obtain ⟨pre,late⟩ := List.forall_mem_append.mp all
  have start : Located w.source := by
    rw [recordingStartOfStable (w := w) (resolvedInputStability w)]
    simp [Located,BodyEntry.recordingStart]
  have jobs := direct p.calls
  have first := queueHomes p.first (List.forall_mem_append.mp pre).2
    (jobs.effect.located ((setupRun p.setup).2.2.2.1 start))
  have middle : Progress true p.defined p.lowered :=
    (show Pass.Safe (Check.inUnit 0 (Check.lowerModel false)) by checker_effect).progress p.model
  refine List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨?_,first.2⟩,
    (queueHomes p.second late (middle.located first.1)).2⟩
  intro v mem
  have pos := List.mem_map_of_mem (f := Visit.job) mem
  rw [jobs.jobs] at pos
  obtain ⟨⟨u,h⟩,hj,job⟩ := List.mem_map.mp pos
  obtain ⟨j,bound,entry⟩ := List.mem_flatMap.mp hj
  obtain ⟨_,_,eq⟩ := List.mem_map.mp entry
  cases eq
  unfold Home
  rw [← job,(jobs.steps v mem).1.toEffect.env.units]
  exact List.mem_range.mp bound

theorem unitAt {i p} (pos : At w i p) : p.start.cur < st.units.size := by
  obtain ⟨v,hv,hit⟩ := Option.bind_eq_some_iff.mp pos.position
  have mem := List.mem_of_getElem? hv
  obtain ⟨ph⟩ := phases w
  have cuts := intervals ph
  rw [cuts.total.units,← (cuts.cut _ mem).1.units]
  have home := homes w v mem
  obtain ⟨k,sig,z,read,_⟩ := checkedAt w hv
  rw [blockAt,read] at hit
  cases sig with
  | none => contradiction
  | some a =>
    change (enter v.job k a z).toOption = some p at hit
    cases result : enter v.job k a z with
    | error _ => rw [result] at hit; contradiction
    | ok q =>
      rw [result] at hit; cases hit
      rw [(entered result).2.2.1]
      unfold lookup at read
      obtain ⟨⟨_,u⟩,key,last⟩ := bindResult read
      have state := (Prod.mk.inj (Prod.mk.inj (Except.ok.inj last)).2).2
      rw [← state]
      have keep : Effect true (v.job.localState v.before) u := by
        refine Safe.run ?_ key
        cases v.job <;> unfold Job.key <;> checker_effect
      rw [keep.cur]
      exact home

end Pass

private theorem localEnd {v : Visit} (h : Completed v) :
    ∃ z, v.job.definition.run (v.job.localState v.before) = .ok ((),z) ∧ During z v.after := by
  obtain ⟨j,b,a⟩ := v
  cases j with
  | ordinary unit hdr =>
    obtain ⟨o,i,f⟩ := hdr
    obtain ⟨z,run,rfl⟩ := inUnitEffect (i := unit) (f := Check.defineCallable o i f)
      (s := b) (t := a) (a := ()) h
    exact ⟨z,run,⟨.same rfl rfl rfl rfl rfl rfl rfl,rfl,.same rfl rfl,.same rfl rfl rfl,rfl,.same rfl rfl,.same rfl,.same rfl rfl,.same rfl rfl rfl⟩⟩
  | instanceOf mb =>
    obtain ⟨z,run,rfl⟩ := inUnitEffect (i := mb.unit)
      (f := Check.withSubst mb.subst (Check.defineMono mb)) (s := b) (t := a) (a := ()) h
    simp only [Check.withSubst,StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind,
      StateT.run_pure] at run
    obtain ⟨⟨_,y⟩,good,last⟩ := bindResult run
    cases last
    exact ⟨y,uncatch good (fun _ => ⟨_,rfl⟩),⟨.same rfl rfl rfl rfl rfl rfl rfl,rfl,.same rfl rfl,.same rfl rfl rfl,rfl,.same rfl rfl,.same rfl,.same rfl rfl,.same rfl rfl rfl⟩⟩

/-- Both the state before the block and its actual result lie between
the visit endpoints. The checker restores body, Self and substitution. -/
theorem callableInterval {v : Visit} {p : Block} (h : Completed v) (pos : blockAt v = some p) :
    Tables v.before p.start ∧ ∃ z, (checkBlock p.sig p.item).run p.start =
      .ok ((),z) ∧ During z v.after := by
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
      checker_effect).progress (b := true) clear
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
    refine ⟨d,actual,?_⟩
    apply During.trans _ (cleanup.during.trans out)
    exact ⟨.same rfl rfl rfl rfl rfl rfl rfl,rfl,.same rfl rfl,.same rfl rfl rfl,rfl,.same rfl rfl,.same rfl,.same rfl rfl,.same rfl rfl rfl⟩

theorem callableTables {v : Visit} {p : Block} (h : Completed v) (pos : blockAt v = some p) :
    Tables v.before p.start ∧ ∃ z, (checkBlock p.sig p.item).run p.start =
      .ok ((),z) ∧ Tables z v.after := by
  obtain ⟨before,z,run,after⟩ := callableInterval h pos
  exact ⟨before,z,run,after.toTables⟩

theorem blockTables {v : Visit} {p : Block} (h : Completed v) (pos : blockAt v = some p)
    (action : p.sig.action = true) :
    Tables v.before p.start ∧ ∃ z, (Check.stepBlock p.item.body p.sig.result).run p.start =
      .ok ((),z) ∧ Tables z v.after := by
  simpa only [checkBlock,ite_eq_left action] using callableTables h pos

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory
