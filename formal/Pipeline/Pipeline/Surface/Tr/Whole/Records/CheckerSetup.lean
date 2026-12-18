import Pipeline.Surface.Tr.Whole.Records.BodyConstantRows
import Pipeline.Surface.Tr.Whole.Records.CheckerDeclare

/-! Turn source headers into an account of the actual ordinary visits.
The ordinary lookup is made in the state *at* the visit. Earlier bodies
can change both tables, but only at instance keys. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory
open _root_.Surface
open _root_.Surface.Check (St M Diag Ty)
namespace Pass

variable {s t z st : St} {xs : List Visit} {js : List Slot}

theorem entered {j k a p} (ok : enter j k a s = .ok p) :
    p.key = k ∧ p.item = j.item ∧ p.start.cur = s.cur ∧ p.sig = a ∧
      modeBits p.start = modeBits s := by
  unfold enter at ok
  obtain ⟨⟨owner,y⟩,own,rest⟩ := bindResult ok
  obtain ⟨⟨body,b⟩,args,last⟩ := bindResult rest
  have one : Effect true s y := by
    refine Safe.run ?_ own
    cases j <;> unfold Job.owner <;> checker_effect
  have two : Effect true y b := by
    refine Safe.run ?_ args
    unfold parameters
    checker_effect
  cases last
  cases j <;> exact ⟨rfl,rfl,two.cur.trans one.cur,rfl,two.flags.trans one.flags⟩

theorem ordinaryLookup {v : Visit} {j : Slot}
    (pre : Effect true s v.before) (d : Unique v.before)
    (valid : Valid s j) (job : v.job = .ordinary j.1 j.2) :
    lookup v = .ok (key s j.1 j.2,signature (s.callables.get? (key s j.1 j.2)),
      {v.before with cur := j.1}) := by
  obtain ⟨u,o,i,f⟩ := j
  have keep := (pre.outside _ (d.outside (pre.env.valid.mpr valid))).1
  rw [pre.env.keyEq] at keep
  let a := {v.before with cur := u}
  have env : Env s a := ⟨pre.input,(pre.names rfl).1,(pre.names rfl).2⟩
  unfold lookup
  rw [job]
  change ((Check.callableKey o f i).run a >>= _) = _
  have read : (Check.callableKey o f i).run a = .ok (key s u (o,i,f),a) :=
    (keyRun a (o,i,f)).trans (by rw [env.keyEq])
  rw [read,okBind]
  change Except.ok (ε := Diag) (key s u (o,i,f),
    signature (v.before.callables.get? (key s u (o,i,f))),a) = _
  exact congrArg (fun c => Except.ok (key s u (o,i,f), signature c,a)) keep

theorem account (b : Book s js) (jobs : Direct s t xs js) (d : Unique t)
    (all : ∀ v ∈ xs, Completed v) : Account s xs := by
  have prior (v : Visit) (mem : v ∈ xs) : Unique v.before :=
    (((Safe.job _).run (all v mem)).trans (jobs.steps v mem).2.toEffect).trail.unique d
  refine ⟨?_,?_,b.pending⟩
  · intro k a sig
    rcases b.coverage k a sig with ⟨j,hj,rfl⟩ | pending
    · have pos : Job.ordinary j.1 j.2 ∈ xs.map Visit.job := by
        rw [jobs.jobs]; exact List.mem_map.mpr ⟨j,hj,rfl⟩
      obtain ⟨v,hv,job⟩ := List.mem_map.mp pos
      have hit := ordinaryLookup (jobs.steps v hv).1.toEffect (prior v hv) (b.listed j hj).1 job
      exact .inl ⟨v,hv,by rw [dispatched,hit,sig]; simp⟩
    · exact .inr pending
  · intro v hv p block
    have pos := List.mem_map_of_mem (f := Visit.job) hv
    rw [jobs.jobs] at pos
    obtain ⟨⟨u,o,i,f⟩,hj,job⟩ := List.mem_map.mp pos
    have entry := b.listed _ hj
    have hit := ordinaryLookup (jobs.steps v hv).1.toEffect (prior v hv) entry.1 job.symm
    rw [blockAt,hit] at block
    cases sig : signature (s.callables.get? (key s u (o,i,f))) with
    | none =>
      rw [sig] at block
      contradiction
    | some a =>
      rw [sig] at block
      change (enter v.job (key s u (o,i,f)) a {v.before with cur := u}).toOption = some p at block
      rw [← job] at block
      cases ok : enter (.ordinary u (o,i,f)) (key s u (o,i,f)) a {v.before with cur := u} with
      | error _ => rw [ok] at block; contradiction
      | ok q =>
        rw [ok] at block
        cases block
        obtain ⟨hk,hf,hu,ha,_⟩ := entered ok
        rw [hk,hf,hu,ha]
        exact entry.2.2 a sig

/-- Constant installation is the one setup transition that may change
the constant table. The other environment components are unchanged. -/
theorem installConstants (h : (Check.declareConsts false).run s = .ok ((),t)) :
    Effect false s t ∧ Ledger s t ∧ (Located s → Located t) ∧
      t.opaqueTys = s.opaqueTys ∧ Tables s t := by
  rw [(BodyLayout.ConstantRows.install h).1]
  exact ⟨.same rfl rfl rfl (fun _ => ⟨rfl,rfl⟩) rfl rfl rfl rfl,
    .same rfl rfl,id,rfl,.same rfl rfl rfl rfl rfl rfl rfl⟩

/-- Before declareTypes finishes, header resolution can still change.
Start the ordinary book only once the type names are available. -/
theorem setupWithGetters (ok : declarations.run s = .ok ([],t)) :
    (Unique t → Getters s → Getters t) ∧ (Unique t → NewBounds s t) ∧
    Ledger s t ∧ Stable s t ∧ modeBits t = modeBits s ∧ t.opaqueTys = s.opaqueTys ∧
    (Located s → Located t) ∧ (Account s [] → Unique t → Book t (slots t (List.range t.units.size))) := by
  unfold declarations at ok
  obtain ⟨_,a,types,h⟩ := bindRun ok
  obtain ⟨⟨⟩,b,consts,h⟩ := bindRun h
  obtain ⟨_,c,givens,h⟩ := bindRun h
  obtain ⟨_,d,defs,h⟩ := bindRun h
  obtain ⟨⟨⟩,e,calls,h⟩ := bindRun h
  obtain ⟨_,f,derived,h⟩ := bindRun h
  obtain ⟨_,g,specs,finish⟩ := bindRun h
  have init := Safe.declareTypes _ (.refl _) types
  obtain ⟨install,log,located,clear,_⟩ := installConstants consts
  have definitions := (Safe.checkGivens.progress givens).trans (Safe.defineTypes _ (.refl _) defs)
  have pre := (init.toEffect.trans install).trans definitions.toEffect
  have post : Progress true e t :=
    (((Safe.declareDerived.progress derived).trans (Safe.declareSpecs.progress specs)).trans
      (Safe.defineConsts.progress finish))
  have middle := (declare calls).after post
  refine ⟨?_,?_,init.ledger.trans (log.trans (definitions.ledger.trans middle.ledger)),
    Eq.trans middle.trail.env.input pre.input,middle.flags.trans pre.flags,
    middle.clear.trans (definitions.clear.trans (clear.trans init.clear)),
    middle.located ∘ definitions.located ∘ located ∘ init.located,?_⟩
  · intro distinct known
    have nd := (middle.trail.unique distinct).order
    have constants : GetterFrame a b := by
      rw [(BodyLayout.ConstantRows.install consts).1]
      exact .same rfl rfl
    intro o n k ty row
    exact middle.getters distinct (((init.getters.trans constants install.order).trans
      definitions.getters definitions.order).valid nd known) row
  · intro distinct
    have nd := (middle.trail.unique distinct).order
    have atConsts : NewBounds s b := by
      rw [(BodyLayout.ConstantRows.install consts).1]
      exact init.writers (install.order.sublist.nodup (definitions.order.sublist.nodup nd))
    have earlier := atConsts.trans (definitions.writers nd) definitions.bounds definitions.record
      definitions.order definitions.resolutions (definitions.growth nd).read
    exact earlier.trans (middle.writers distinct) middle.bounds (congrArg Prod.fst middle.flags)
      middle.trail.order middle.resolutions (middle.calls distinct)
  intro empty unique
  rw [middle.trail.env.units,middle.trail.env.slotsEq]
  have h := Book.start (empty.grow (pre.growth (middle.trail.unique unique).order))
  exact middle.run unique h

theorem setupWithLedger (ok : declarations.run s = .ok ([],t)) :
    Ledger s t ∧ Stable s t ∧ modeBits t = modeBits s ∧ t.opaqueTys = s.opaqueTys ∧
    (Located s → Located t) ∧ (Account s [] → Unique t → Book t (slots t (List.range t.units.size))) :=
  (setupWithGetters ok).2.2

theorem setupRun (ok : declarations.run s = .ok ([],t)) :
    Stable s t ∧ modeBits t = modeBits s ∧ t.opaqueTys = s.opaqueTys ∧
    (Located s → Located t) ∧ (Account s [] → Unique t → Book t (slots t (List.range t.units.size))) := (setupWithLedger ok).2

variable {g : Graph} {m : String} {w : History g m st}

theorem emptyStart (st : St) : Account (BodyEntry.recordingStart st) [] := by
  constructor
  · intro k a h
    have miss : (BodyEntry.recordingStart st).callables.get? k = none := by
      simp [BodyEntry.recordingStart]
    rw [miss] at h; contradiction
  · simp
  · simp [BodyEntry.recordingStart]

theorem setup (p : Phases w) :
    Stable w.source p.declared ∧
    (BodyLimits.Declaration.Distinct st → Account p.declared p.direct) := by
  obtain ⟨stable,_,_,_,start⟩ := setupRun p.setup
  refine ⟨stable,?_⟩
  intro selected
  have run := p.stable stable (fun v hv => (completed w v hv).input) (model p).input
  have empty : Account w.source [] := by
    rw [recordingStartOfStable (w := w) run]
    exact emptyStart _
  have jobs := direct p.calls
  have after := (logs p).1.unique (unique selected)
  apply account (start empty (jobs.effect.toEffect.trail.unique after)) jobs after
  intro v hv
  exact w.completed v (by rw [p.visits]; exact List.mem_append_left _ (List.mem_append_left _ hv))

/-- Popping a pending instance changes the queue alone. Keep all modes
at every visit, including jobs appended during the drain. -/
private theorem queueModes {n} {flags : Bool × Bool × Bool} (run : (queue n).run s = .ok (xs,t))
    (on : modeBits s = flags) (writes : ∀ v ∈ xs, modeBits v.after = modeBits v.before) :
    modeBits t = flags ∧ ∀ v ∈ xs, modeBits v.before = flags := by
  refine (drain (xs := []) (P := fun u vs =>
    modeBits u = flags ∧ ∀ v ∈ vs, modeBits v.before = flags)
    (Q := fun v => modeBits v.after = modeBits v.before) ?_ run ⟨on,by simp⟩ writes).2
  intro b prev mb ms z _ pre keep
  refine ⟨keep.trans pre.1,?_⟩
  refine List.forall_mem_append.mpr ⟨pre.2,?_⟩
  intro v mem
  cases List.mem_singleton.mp mem
  exact pre.1

theorem historyModes (w : History g m st) :
    modeBits st = modeBits w.source ∧ ∀ v ∈ w.visits, modeBits v.before = modeBits w.source := by
  obtain ⟨p⟩ := phases w
  have declared := (setupRun p.setup).2.1
  have jobs := direct p.calls
  have writes : ∀ v ∈ w.visits, modeBits v.after = modeBits v.before :=
    fun v hv => (completed w v hv).flags
  rw [p.visits] at writes ⊢
  obtain ⟨pre,late⟩ := List.forall_mem_append.mp writes
  have early := queueModes p.first (jobs.effect.flags.trans declared)
    (List.forall_mem_append.mp pre).2
  have last := queueModes p.second ((model p).flags.trans early.1) late
  refine ⟨?_,?_⟩
  · exact (congrArg modeBits w.output).trans ((congrArg modeBits p.finished).trans last.1)
  exact List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr
    ⟨fun v hv => (jobs.steps v hv).1.flags.trans declared,early.2⟩,last.2⟩

/-- Follow lookup, owner resolution and parameter installation at the
actual visit. No uniqueness, selection or layout assumption is needed. -/
theorem modesAt {i p} (pos : At w i p) :
    modeBits p.start = modeBits w.source := by
  obtain ⟨v,atPos,hit⟩ := Option.bind_eq_some_iff.mp pos.position
  have before := (historyModes w).2 v (List.mem_of_getElem? atPos)
  obtain ⟨k,sig,z,read,_⟩ := checkedAt w atPos
  rw [blockAt,read] at hit
  cases sig with
  | none => contradiction
  | some a =>
    change (enter v.job k a z).toOption = some p at hit
    cases result : enter v.job k a z with
    | error _ => rw [result] at hit; contradiction
    | ok q =>
      rw [result] at hit
      cases hit
      obtain ⟨_,_,_,_,enteredFlags⟩ := entered result
      refine enteredFlags.trans (Eq.trans ?_ before)
      unfold lookup at read
      obtain ⟨⟨_,u⟩,key,last⟩ := bindResult read
      have state := (Prod.mk.inj (Prod.mk.inj (Except.ok.inj last)).2).2
      rw [← state]
      have keep : Effect true (v.job.localState v.before) u := by
        refine Safe.run ?_ key
        cases v.job <;> unfold Job.key <;> checker_effect
      exact keep.flags.trans (by cases v.job <;> rfl)

theorem recordAt {i p} (pos : At w i p) (on : w.source.record = true) :
    p.start.record = true :=
  (congrArg Prod.fst (modesAt pos)).trans on

end Pass
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory
