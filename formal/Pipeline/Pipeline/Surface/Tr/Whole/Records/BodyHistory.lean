import Surface.Check.Model

/-! F0019, #440. Committed callable checks. Split a recording run at the
actual intermediate states, including both drains of the instance queue.
Collected failures are rolled back, so only a clean pass supplies visits. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory
open _root_.Surface
open _root_.Surface.Check (M St Diag)

variable {α β : Type} {s t : St}

theorem bindRun {x : M α} {k : α → M β} {v : β}
    (h : (x >>= k).run s = .ok (v,t)) :
    ∃ a z, x.run s = .ok (a,z) ∧ (k a).run z = .ok (v,t) := by
  rw [StateT.run_bind] at h
  cases hx : x.run s with
  | error e => rw [hx] at h; contradiction
  | ok p => cases p; rw [hx] at h; exact ⟨_,_,rfl,h⟩

theorem bindResult {x : Except Diag α} {k : α → Except Diag β} {v : β}
    (h : (x >>= k) = .ok v) : ∃ a, x = .ok a ∧ k a = .ok v := by
  cases x with
  | error _ => contradiction
  | ok a => exact ⟨_,rfl,h⟩

theorem okBind {x : α} {k : α → Except Diag β} :
    (Except.ok x >>= k) = k x := rfl

/-- The recording input is determined by the graph and the model selector,
including the plain trait substitutions. -/
def resolve (g : Graph) (model : String) : Except Diag St := do
  let some entry := g.files.head? | throw { span := default, msg := "no entry file" }
  let diag := fun (d : Effects.Diag) => ({ file := d.file, span := d.span, msg := d.msg } : Diag)
  let ast ← (Pure.read entry.ast).mapError diag
  let (model,named) : String × Effects.Subst := match model.splitOn "[" with
    | [base, tail] =>
      if (Effects.models ast).any (·.name.text == model) then (model, [])
      else (base, ((tail.dropEnd 1).toString.splitOn ", ").filterMap fun pair =>
        match pair.splitOn "=" with
        | [i, h] => some (i, h)
        | _ => none)
    | _ => (model, [])
  let bound ← (Effects.resolve ast (some model)).mapError diag
  let (resolved,plain) ← (Effects.resolvePlain bound model named).mapError diag
  let rm ← Check.resolveModel resolved model
  let units ← Check.mkUnits resolved g
  return { units, model := rm, record := true, plain }

theorem recorded {g : Graph} {m : String} (hc : Check.checkModel g m true = .ok t) :
    ∃ s info final, resolve g m = .ok s ∧
      (Check.run false).run s = .ok (info,final) ∧ t = { final with effects := t.effects } := by
  unfold Check.checkModel at hc
  cases h : Check.checkModelInfo g m true false with
  | error _ => rw [h] at hc; contradiction
  | ok p =>
    obtain ⟨info,st⟩ := p
    rw [h] at hc
    change Except.ok (ε := Diag) st = .ok t at hc
    cases hc
    unfold Check.checkModelInfo at h
    unfold resolve
    split at h
    · rename_i entry head
      simp only [head]
      obtain ⟨ast,r,h⟩ := bindResult h
      simp only [r, okBind]
      dsimp only at h
      obtain ⟨a,ha,h⟩ := bindResult h
      obtain ⟨⟨file,plain⟩,hb,h⟩ := bindResult h
      obtain ⟨rm,hr,h⟩ := bindResult h
      obtain ⟨units,hu,h⟩ := bindResult h
      obtain ⟨⟨i,final⟩,run,h⟩ := bindResult h
      refine ⟨_,i,final,?_,run,?_⟩
      · erw [ha,okBind,hb,okBind,hr,okBind,hu,okBind]; rfl
      · cases h; rfl
    · contradiction

private theorem someError (lt : Diag → Diag → Bool) (ds : List Diag) (e : Diag) :
    ds.foldl (fun best d => match best with
      | none => some d
      | some b => if lt d b then some d else some b) (some e) ≠ none := by
  induction ds generalizing e with
  | nil => simp
  | cons d ds ih => rw [List.foldl_cons]; dsimp only; split <;> apply ih

private theorem clean {ds : List Diag} (h : (Check.firstError ds).run s = .ok (none,t)) :
    ds = [] ∧ t = s := by
  unfold Check.firstError at h
  simp only [StateT.run_bind,StateT.run_get,pure_bind,← Array.forIn_toList,
    ← apply_ite (pure : ForInStep (List String) → M _),
    ← apply_ite (ForInStep.yield : List String → ForInStep _),
    List.forIn_pure_yield_eq_foldl, StateT.run_pure] at h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  cases ds with
  | nil => exact ⟨rfl,h.2.symm⟩
  | cons d ds =>
    simp only [List.foldl_cons] at h
    exact absurd h.1 (someError _ _ _)

def declarations : M (List Diag) := do
  Check.declareTypes
  Check.declareConsts false
  Check.checkGivens
  Check.defineTypes
  Check.declareCallables
  Check.declareDerived
  Check.declareSpecs
  Check.defineConsts

/-- The two drains are separated by model lowering. A body can be
instantiated for the first time by a model reference. -/
structure Passes (s t : St) (info : Check.ModelInfo) where
  declared : St
  defined : St
  lowered : St
  drained : St
  setup : declarations.run s = .ok ([],declared)
  calls : Check.defineCallables.run declared = .ok ([],defined)
  model : (Check.inUnit 0 (Check.lowerModel false)).run defined = .ok (info,lowered)
  pending : Check.drainPending.run lowered = .ok ([],drained)
  finish : Check.markRecursion.run drained = .ok ((),t)

theorem passes {i} (h : (Check.run false).run s = .ok (i,t)) : Nonempty (Passes s t i) := by
  unfold Check.run at h
  rw [← bind_assoc Check.declareSpecs, ← bind_assoc Check.declareDerived,
    ← bind_assoc Check.declareCallables, ← bind_assoc Check.defineTypes,
    ← bind_assoc Check.checkGivens, ← bind_assoc (Check.declareConsts false),
    ← bind_assoc Check.declareTypes] at h
  obtain ⟨ds,a,setup,h1⟩ := bindRun h
  obtain ⟨es,b,calls,h2⟩ := bindRun h1
  obtain ⟨e,c,first,h3⟩ := bindRun h2
  cases e with
  | some _ => contradiction
  | none =>
    obtain ⟨empty,rfl⟩ := clean first
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp empty
    obtain ⟨j,d,model,h4⟩ := bindRun h3
    obtain ⟨fs,z,pending,h5⟩ := bindRun h4
    obtain ⟨err,w,last,h6⟩ := bindRun h5
    cases err with
    | some _ => contradiction
    | none =>
      obtain ⟨rfl,rfl⟩ := clean last
      obtain ⟨⟨⟩,y,finish,h7⟩ := bindRun h6
      cases h7
      exact ⟨⟨_,_,_,_,setup,calls,model,pending,finish⟩⟩

abbrev Header := Option Ident × Option _root_.Surface.Path × FnItem

/-- One slot in the checker's actual schedule. For an instance, the queue
head has already been popped. The substitution is installed inside the unit. -/
inductive Job where
  | ordinary (u : Nat) (header : Header)
  | instanceOf (mb : Check.Pending)

def Job.check : Job → M Unit
  | .ordinary u (o,i,f) => Check.inUnit u (Check.defineCallable o i f)
  | .instanceOf mb => Check.inUnit mb.unit (Check.withSubst mb.subst (Check.defineMono mb))

structure Visit where
  job : Job
  before : St
  after : St

def visit (j : Job) : M Visit := do
  let s ← get
  j.check
  return ⟨j,s,← get⟩

def headers (u : Nat) (hs : List Header) : M (List Visit) :=
  hs.mapM fun h => visit (.ordinary u h)

def ordinary : List Nat → M (List Visit)
  | [] => pure []
  | u::us => do
    let xs ← headers u (← Check.inUnit u Check.fnItems)
    return xs ++ (← ordinary us)

def queue : Nat → M (List Visit)
  | 0 => Check.err default "unfinished queue"
  | n+1 => do
    let mb::ms := (← get).pending | return []
    modify fun st => { st with pending := ms }
    let x ← visit (.instanceOf mb)
    return x :: (← queue n)

private abbrev Errors := List Diag
private def recover : M Unit :=
  modify fun st => { st with within := none, inMono := false, synthetic := false }

private def report (f : M Unit) (es : Errors) : M Errors := do
  if let some e ← Check.collect f then
    recover
    return es ++ [e]
  return es

private theorem collected (f : M Unit) :
    (Check.collect f).run s = match f.run s with
      | .error d => .ok (some d,s)
      | .ok (_,z) => .ok (none,z) := by
  unfold Check.collect
  change (tryCatch ((do f; pure none : M (Option Diag)).run s)
    (fun e => pure (some e,s))) = _
  rw [StateT.run_bind]
  cases f.run s <;> rfl

private theorem reported {f : M Unit} {es : Errors}
    (h : (report f es).run s = .ok ([],t)) : es = [] ∧ f.run s = .ok ((),t) := by
  unfold report at h
  rw [StateT.run_bind,collected] at h
  cases hf : f.run s with
  | error d =>
    rw [hf,okBind] at h
    simp only [recover,StateT.run_bind,StateT.run_modify,pure_bind,StateT.run_pure] at h
    simp [pure,Except.pure] at h
  | ok a =>
    obtain ⟨⟨⟩,z⟩ := a
    rw [hf,okBind] at h
    cases h
    exact ⟨rfl,rfl⟩

private def itemLoop (u : Nat) (hs : List Header) (es : Errors) : M Errors :=
  forIn hs es fun h ds => do return .yield (← report (Job.ordinary u h).check ds)

private def unitLoop (us : List Nat) (es : Errors) : M Errors :=
  forIn us es fun u ds => do
    let items ← Check.inUnit u Check.fnItems
    return .yield (← itemLoop u items ds)

private def queueLoop (ns : List Nat) (es : Errors) : M (Errors × Bool) :=
  forIn ns (es,false) fun _ a => do
    let mb::ms := (← get).pending | return .done (a.1,true)
    modify fun st => { st with pending := ms }
    return .yield (← report (Job.instanceOf mb).check a.1,a.2)

private theorem unitPass :
    Check.defineCallables = (do
      let ds ← unitLoop (List.range (← get).units.size) []
      return ds ++ (← Check.drainPending)) := by
  unfold Check.defineCallables unitLoop itemLoop report recover
  simp only [bind_assoc]
  congr 1
  funext s
  congr 2
  funext u ds
  congr 1
  funext items
  congr 2
  funext h es
  obtain ⟨o,i,f⟩ := h
  simp only [Job.check]
  congr 1
  funext e
  cases e <;> simp only [pure_bind,bind_assoc]

private theorem pendingPass :
    Check.drainPending = (do
      let (es,done) ← queueLoop (List.range' 0 checkDepth) []
      unless done do throw { span := default, msg := "check: a loop ran past checkDepth rounds" }
      return es) := by
  unfold Check.drainPending queueLoop report recover
  dsimp only
  erw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [bind_assoc]
  congr 2
  funext n a
  congr 1
  funext s
  cases s.pending with
  | nil => rfl
  | cons mb ms =>
    simp only [Job.check]
    congr 1
    funext _
    congr 1
    funext e
    cases e <;> simp only [pure_bind,bind_assoc]

def Completed (v : Visit) : Prop := v.job.check.run v.before = .ok ((),v.after)

private theorem itemVisits {u hs es} (ok : (itemLoop u hs es).run s = .ok ([],t)) :
    es = [] ∧ ∃ xs, (headers u hs).run s = .ok (xs,t) ∧ ∀ v ∈ xs, Completed v := by
  induction hs generalizing s es with
  | nil => cases ok; exact ⟨rfl,[],rfl,by simp⟩
  | cons h hs ih =>
    unfold itemLoop at ok
    rw [List.forIn_cons,bind_assoc] at ok
    obtain ⟨ds,z,one,rest⟩ := bindRun ok
    simp only [pure_bind] at rest
    obtain ⟨rfl,xs,run,all⟩ := ih rest
    obtain ⟨rfl,checked⟩ := reported one
    refine ⟨rfl,⟨.ordinary u h,s,z⟩::xs,?_,List.forall_mem_cons.mpr ⟨checked,all⟩⟩
    unfold headers at run ⊢
    rw [List.mapM_cons]
    simp only [visit, StateT.run_bind, StateT.run_get, pure_bind,checked,okBind,StateT.run_pure]
    unfold visit at run
    rw [run]; rfl

private theorem unitVisits {us es} (ok : (unitLoop us es).run s = .ok ([],t)) :
    es = [] ∧ ∃ xs, (ordinary us).run s = .ok (xs,t) ∧ ∀ v ∈ xs, Completed v := by
  induction us generalizing s es with
  | nil => cases ok; exact ⟨rfl,[],rfl,by simp⟩
  | cons u us ih =>
    unfold unitLoop at ok
    rw [List.forIn_cons,bind_assoc] at ok
    obtain ⟨hs,a,found,body⟩ := bindRun ok
    rw [bind_assoc] at body
    obtain ⟨ds,z,one,rest⟩ := bindRun body
    simp only [pure_bind] at rest
    obtain ⟨rfl,xs,run,all⟩ := ih rest
    obtain ⟨rfl,ys,items,checked⟩ := itemVisits one
    refine ⟨rfl,ys ++ xs,?_,List.forall_mem_append.mpr ⟨checked,all⟩⟩
    simp only [ordinary,StateT.run_bind,found,items,run,okBind]; rfl

private theorem queueVisits {ns es} (ok : (queueLoop ns es).run s = .ok (([],true),t)) :
    es = [] ∧ ∃ xs, (queue ns.length).run s = .ok (xs,t) ∧ ∀ v ∈ xs, Completed v := by
  induction ns generalizing s es with
  | nil => cases ok
  | cons i ns ih =>
    unfold queueLoop at ok
    rw [List.forIn_cons,bind_assoc,StateT.run_bind,StateT.run_get,pure_bind] at ok
    dsimp only at ok
    cases eq : s.pending with
    | nil =>
      rw [eq] at ok
      cases ok
      refine ⟨rfl,[],?_,by simp⟩
      simp only [List.length_cons,queue,StateT.run_bind,StateT.run_get,pure_bind,eq]; rfl
    | cons mb ms =>
      rw [eq] at ok
      simp only [bind_assoc,StateT.run_bind,StateT.run_modify,pure_bind] at ok
      obtain ⟨⟨ds,z⟩,one,rest⟩ := bindResult ok
      obtain ⟨rfl,xs,run,all⟩ := ih rest
      obtain ⟨rfl,checked⟩ := reported one
      refine ⟨rfl,⟨.instanceOf mb,{s with pending := ms},z⟩::xs,?_,
        List.forall_mem_cons.mpr ⟨checked,all⟩⟩
      simp only [List.length_cons,queue,visit,StateT.run_bind,StateT.run_get,pure_bind,eq,
        StateT.run_modify,checked,okBind,StateT.run_pure,run]
      rfl

private theorem drainVisits (ok : Check.drainPending.run s = .ok ([],t)) :
    ∃ xs, (queue checkDepth).run s = .ok (xs,t) ∧ ∀ v ∈ xs, Completed v := by
  rw [pendingPass] at ok
  obtain ⟨⟨ds,done⟩,z,loop,h⟩ := bindRun ok
  cases done with
  | false => contradiction
  | true =>
    cases h
    have result := (queueVisits loop).2
    rwa [List.length_range'] at result

def schedule : M (List Visit) := do
  let _ ← declarations
  let direct ← ordinary (List.range (← get).units.size)
  let early ← queue checkDepth
  let _ ← Check.inUnit 0 (Check.lowerModel false)
  let late ← queue checkDepth
  Check.markRecursion
  return direct ++ early ++ late

theorem scheduled {i} (ok : (Check.run false).run s = .ok (i,t)) :
    ∃ xs, schedule.run s = .ok (xs,t) ∧ ∀ v ∈ xs, Completed v := by
  obtain ⟨p⟩ := passes ok
  have calls := p.calls
  rw [unitPass,StateT.run_bind,StateT.run_get,pure_bind] at calls
  obtain ⟨ds,z,units,rest⟩ := bindRun calls
  obtain ⟨es,w,drain,h⟩ := bindRun rest
  change Except.ok (ε := Diag) (ds ++ es,w) = .ok ([],p.defined) at h
  obtain ⟨empty,rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp empty
  obtain ⟨_,xs,hx,ax⟩ := unitVisits units
  obtain ⟨ys,hy,ay⟩ := drainVisits drain
  obtain ⟨zs,hz,az⟩ := drainVisits p.pending
  refine ⟨xs ++ ys ++ zs,?_,List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨ax,ay⟩,az⟩⟩
  simp only [schedule,StateT.run_bind,StateT.run_get,pure_bind,p.setup,hx,hy,p.model,hz,
    p.finish,okBind]
  rfl

/-- A graph determines the complete list, even for a call first reached
during model lowering. No witness may add or discard visits. -/
def history (g : Graph) (m : String) : Except Diag (List Visit × St) := do
  schedule.run (← resolve g m)

structure History (g : Graph) (m : String) (st : St) where
  source : St
  info : Check.ModelInfo
  final : St
  visits : List Visit
  checked : Check.checkModel g m true = .ok st
  input : resolve g m = .ok source
  run : (Check.run false).run source = .ok (info,final)
  output : st = { final with effects := st.effects }
  trace : history g m = .ok (visits,final)
  completed : ∀ v ∈ visits, Completed v

theorem checkedHistory {g : Graph} {m : String} (hc : Check.checkModel g m true = .ok t) :
    Nonempty (History g m t) := by
  obtain ⟨b,i,z,src,h,out⟩ := recorded hc
  obtain ⟨xs,visits,all⟩ := scheduled h
  exact ⟨⟨b,i,z,xs,hc,src,h,out,by rw [history,src,okBind]; exact visits,all⟩⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory

