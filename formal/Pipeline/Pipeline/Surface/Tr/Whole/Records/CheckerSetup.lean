import Pipeline.Surface.Tr.Whole.Records.CheckerDeclare

/-! Turn source headers into an account of the actual ordinary visits.
The ordinary lookup is made in the state *at* the visit. Earlier bodies
can change both tables, but only at instance keys. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory
open _root_.Surface
open _root_.Surface.Check (St M Diag Ty)
namespace Pass

variable {s t z st : St} {xs : List Visit} {js : List Slot}

private theorem entered {u o i f k a p}
    (ok : enter (.ordinary u (o,i,f)) k a {s with cur := u} = .ok p) :
    p.key = k ∧ p.item = f ∧ p.start.cur = u ∧ p.sig = a := by
  unfold enter at ok
  obtain ⟨⟨owner,y⟩,own,rest⟩ := bindResult ok
  obtain ⟨⟨body,b⟩,args,last⟩ := bindResult rest
  have one : Effect true {s with cur := u} y := by
    refine Safe.run ?_ own
    unfold Job.owner
    checker_effect
  have two : Effect true y b := by
    refine Safe.run ?_ args
    unfold parameters
    checker_effect
  cases last
  exact ⟨rfl,rfl,two.cur.trans one.cur,rfl⟩

private theorem ordinaryLookup {v : Visit} {j : Slot}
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
    (((Safe.job _).run (all v mem)).trans (jobs.steps v mem).2).trail.unique d
  refine ⟨?_,?_,b.pending⟩
  · intro k a sig
    rcases b.coverage k a sig with ⟨j,hj,rfl⟩ | pending
    · have pos : Job.ordinary j.1 j.2 ∈ xs.map Visit.job := by
        rw [jobs.jobs]; exact List.mem_map.mpr ⟨j,hj,rfl⟩
      obtain ⟨v,hv,job⟩ := List.mem_map.mp pos
      have hit := ordinaryLookup (jobs.steps v hv).1 (prior v hv) (b.listed j hj).1 job
      exact .inl ⟨v,hv,by rw [dispatched,hit,sig]; simp⟩
    · exact .inr pending
  · intro v hv p block
    have pos := List.mem_map_of_mem (f := Visit.job) hv
    rw [jobs.jobs] at pos
    obtain ⟨⟨u,o,i,f⟩,hj,job⟩ := List.mem_map.mp pos
    have entry := b.listed _ hj
    have hit := ordinaryLookup (jobs.steps v hv).1 (prior v hv) entry.1 job.symm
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
        obtain ⟨hk,hf,hu,ha⟩ := entered ok
        rw [hk,hf,hu,ha]
        exact entry.2.2 a sig

/-- Before declareTypes finishes, header resolution can still change.
Start the ordinary book only once the type names are available. -/
private theorem setupRun (ok : declarations.run s = .ok ([],t)) :
    Stable s t ∧ (Account s [] → Unique t → Book t (slots t (List.range t.units.size))) := by
  unfold declarations at ok
  obtain ⟨_,a,types,h⟩ := bindRun ok
  obtain ⟨_,b,consts,h⟩ := bindRun h
  obtain ⟨_,c,givens,h⟩ := bindRun h
  obtain ⟨_,d,defs,h⟩ := bindRun h
  obtain ⟨⟨⟩,e,calls,h⟩ := bindRun h
  obtain ⟨_,f,derived,h⟩ := bindRun h
  obtain ⟨_,g,specs,finish⟩ := bindRun h
  have init := Safe.declareTypes _ (.refl _) types
  have pre := ((init.trans ((Safe.declareConsts _).run consts)).trans
    (Safe.checkGivens.run givens)).trans (Safe.defineTypes.run defs)
  have post : Effect true e t :=
    (((Safe.declareDerived.run derived).trans (Safe.declareSpecs.run specs)).trans
      (Safe.defineConsts.run finish))
  have middle := (declare calls).after post
  refine ⟨Eq.trans middle.trail.env.input pre.input,?_⟩
  intro empty unique
  rw [middle.trail.env.units,middle.trail.env.slotsEq]
  have h := Book.start (empty.grow (pre.growth (middle.trail.unique unique).order))
  exact middle.run unique h

variable {g : Graph} {m : String} {w : History g m st}

private theorem emptyStart (st : St) : Account (BodyEntry.recordingStart st) [] := by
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
  obtain ⟨stable,start⟩ := setupRun p.setup
  refine ⟨stable,?_⟩
  intro selected
  have run := p.stable stable (fun v hv => (completed w v hv).input) (model p).input
  have empty : Account w.source [] := by
    rw [recordingStartOfStable (w := w) run]
    exact emptyStart _
  have jobs := direct p.calls
  have after := (logs p).1.unique (unique selected)
  apply account (start empty (jobs.effect.trail.unique after)) jobs after
  intro v hv
  exact w.completed v (by rw [p.visits]; exact List.mem_append_left _ (List.mem_append_left _ hv))

end Pass
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory
