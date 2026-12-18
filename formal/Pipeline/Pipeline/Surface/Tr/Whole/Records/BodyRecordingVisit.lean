import Pipeline.Surface.Tr.Whole.Records.BodyRecordingSchedule
import Pipeline.Surface.Tr.Whole.Records.BodySlotVisit

/-! F0019, #440. Open a completed visit at its block. Ordinary owner
resolution is a real checker call. Queue, unit, substitution and receiver
changes are independent of all three observed recording tables. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
open _root_.Surface
open _root_.Surface.Check (St M)
open Slots (Focus Good Mode Address quiet home localMode)

variable {s t z st : St} {v : Visit} {q : Block} {j : Job} {g : Graph} {m : String}
  {w : History g m st} {policy : Policy} {r : Address} {k : Focus}

/-- The neutral state changes common to the two consumers. -/
def Passive (policy : Policy) : Prop :=
  ∀ f : St → St, (∀ b, (f b).tyAt = b.tyAt ∧ (f b).wantAt = b.wantAt ∧
    (f b).monoWant = b.monoWant) → ∀ b, policy.checked (modify f : M Unit) b

theorem Passive.change (ok : Passive policy) (f : St → St)
    (eq : ∀ b, (f b).tyAt = b.tyAt ∧ (f b).wantAt = b.wantAt ∧
      (f b).monoWant = b.monoWant) (b : St) : CommittedInterval policy b (f b) :=
  .checked (y := ()) rfl (ok f eq b)

/-- Only installed formulas carry body support. The impl tables
are sources for signatures, even if a method's return looks temporal.
Each source has a fixed home independent of the current unit. -/
structure Sources (r : Address) (s : St) : Prop where
  names : Good (quiet r) s.names
  consts : Good (quiet r) s.consts
  structs : Good (quiet r) s.genericStructs
  types : Good (quiet r) s.genericTypes
  impls : ∀ name xs, s.genericImpls.get? name = some xs →
    ∀ p ∈ xs, SignatureSupport (quiet r p.1) p.2
  builtin : ∀ p ∈ s.builtinImpls, SignatureSupport (quiet r p.1) p.2
  model : Good (quiet r) s.model
  specs : Good (quiet r) s.specs
  calls : RegisteredBodySupport (quiet r) s
  files : Entries (quiet r) s
  used : ∀ u, Good (quiet r u) s.units[u]!.used

theorem Sources.same (h : Sources r s) (names : t.names = s.names) (consts : t.consts = s.consts)
    (structs : t.genericStructs = s.genericStructs) (types : t.genericTypes = s.genericTypes)
    (impls : t.genericImpls = s.genericImpls) (builtin : t.builtinImpls = s.builtinImpls)
    (model : t.model = s.model) (specs : t.specs = s.specs) (calls : t.callables = s.callables)
    (units : t.units = s.units) : Sources r t := by
  constructor
  · rw [names]; exact h.names
  · rw [consts]; exact h.consts
  · rw [structs]; exact h.structs
  · rw [types]; exact h.types
  · rw [impls]; exact h.impls
  · rw [builtin]; exact h.builtin
  · rw [model]; exact h.model
  · rw [specs]; exact h.specs
  · unfold RegisteredBodySupport; rw [calls]; exact h.calls
  · unfold Entries; rw [units]; exact h.files
  · rw [units]; exact h.used

structure Active (k : Focus) (s : St) : Prop where
  sources : Sources k.key s
  mode : Mode.ofState s = k.mode

theorem Passive.pop (ok : Passive policy) (b : St) (ms : List Check.Pending) :
    Carries policy (Active k) b { b with pending := ms } := by
  intro h
  exact ⟨⟨h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,h.mode⟩,
    ok.change (fun a => { a with pending := ms }) (fun _ => ⟨rfl,rfl,rfl⟩) b⟩

theorem Passive.output (ok : Passive policy) (p : Phases w) :
    CommittedInterval policy p.drained st := by
  have out := ok.change (fun a => { a with effects := st.effects }) (fun _ => ⟨rfl,rfl,rfl⟩) w.final
  rw [← w.output,p.finished] at out
  exact out

private theorem localInput (ok : Passive policy) (h : Active (quiet r) s) (j : Job) :
    Active (quiet r (home j)) (j.localState s) ∧ CommittedInterval policy s (j.localState s) := by
  refine ⟨⟨?_,?_⟩,ok.change (fun a => j.localState a) ?_ s⟩
  · cases j <;> exact h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · have same : Mode.ofState (j.localState s) = { Mode.ofState s with cur := home j } := by
      cases j <;> rfl
    rw [same,h.mode]; rfl
  · cases j <;> exact fun _ => ⟨rfl,rfl,rfl⟩

private theorem localOutput (ok : Passive policy) (h : Active (quiet r) v.before)
    (run : Completed v) :
    ∃ z, v.job.definition.run (v.job.localState v.before) = .ok ((),z) ∧
      (Active (quiet r (home v.job)) z → Active (quiet r) v.after ∧
        CommittedInterval policy z v.after) := by
  obtain ⟨j,b,t⟩ := v
  have unit : b.cur = 0 := congrArg Mode.cur h.mode
  cases j with
  | ordinary u hdr =>
    obtain ⟨o,i,f⟩ := hdr
    obtain ⟨z,good,rfl⟩ := Pass.inUnitEffect (i := u) (f := Check.defineCallable o i f)
      (s := b) (t := t) (a := ()) run
    refine ⟨z,good,fun keep => ⟨⟨keep.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,?_⟩,
      ok.change (fun a => { a with cur := b.cur }) (fun _ => ⟨rfl,rfl,rfl⟩) z⟩⟩
    change { Mode.ofState z with cur := b.cur } = _
    rw [keep.mode,unit]; rfl
  | instanceOf mb =>
    obtain ⟨z,eq,rfl⟩ := Pass.inUnitEffect (i := mb.unit)
      (f := Check.withSubst mb.subst (Check.defineMono mb)) (s := b) (t := t) (a := ()) run
    simp only [Check.withSubst,StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind,
      StateT.run_pure] at eq
    obtain ⟨⟨_,y⟩,good,last⟩ := bindResult eq
    cases last
    refine ⟨y,Pass.uncatch good (fun _ => ⟨_,rfl⟩),fun keep =>
      ⟨⟨keep.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,?_⟩,
      ok.change (fun a => { a with cur := b.cur, tySubst := b.tySubst })
        (fun _ => ⟨rfl,rfl,rfl⟩) y⟩⟩
    change { Mode.ofState y with cur := b.cur } = _
    rw [keep.mode,unit]; rfl

/-- A named owner can instantiate declarations. In particular the
pointwise proof must not assume its entire coercion table is unchanged. -/
def Named (policy : Policy) (r : Address) : Prop :=
  ∀ {u s t name ty}, Active (quiet r u) s →
    (Check.namedType name).run s = .ok (ty,t) →
    Active (quiet r u) t ∧ CommittedInterval policy s t

private theorem keyState {key : String} (run : j.key.run s = .ok (key,t)) : t = s := by
  cases j with
  | ordinary u hdr =>
    obtain ⟨o,i,f⟩ := hdr
    have read := Pass.keyRun s (o,i,f)
    change (Check.callableKey o f i).run s = _ at read run
    rw [read] at run
    cases run; rfl
  | instanceOf => cases run; rfl

/-- Instance jobs already carry a resolved owner. A free function
also has no type lookup before its block. -/
def OwnerInput (policy : Policy) (r : Address) : Job → Prop
  | .ordinary _ (some _,_,_) => Named policy r
  | _ => True

private theorem ownerInput (named : Named policy r) (job : Job) : OwnerInput policy r job := by
  match job with
  | .ordinary _ (some _,_,_) => exact @named
  | .ordinary _ (none,_,_) | .instanceOf _ => trivial

private theorem ownerAt {u o} (named : OwnerInput policy r j) (h : Active (quiet r u) s)
    (run : j.owner.run s = .ok (o,t)) :
    Active (quiet r u) t ∧ CommittedInterval policy s t := by
  cases j with
  | instanceOf => cases run; exact ⟨h,.empty⟩
  | ordinary u hdr =>
    obtain ⟨name,i,f⟩ := hdr
    cases name with
    | none => cases run; exact ⟨h,.empty⟩
    | some name =>
      change ((some name).mapM Check.namedType).run s = .ok (o,t) at run
      rw [Option.mapM_some,← bind_pure_comp] at run
      obtain ⟨_,_,ty,done⟩ := bindRun run
      cases done
      exact (show Named policy r from named) h ty

private theorem marked (ok : Passive policy) (key b o) (h : Active (quiet r (home j)) s) :
    let y := {j.mark key s with selfTy? := o,body := b}
    Active ⟨r,localMode j key⟩ y ∧ CommittedInterval policy s y := by
  refine ⟨⟨?_,?_⟩,ok.change (fun a => {j.mark key a with selfTy? := o,body := b}) ?_ s⟩
  · cases j <;> exact h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · have cur : s.cur = home j := congrArg Mode.cur h.mode
    have mono : s.inMono = false := congrArg Mode.instance_ h.mode
    cases j <;> simp [Mode.ofState,Job.mark,localMode,cur,mono,home]
  · cases j <;> exact fun _ => ⟨rfl,rfl,rfl⟩

private theorem unmark {key b o} (ok : Passive policy) (h : Active ⟨r,localMode j key⟩ s)
    (clear : j.clear.run {s with body := b,selfTy? := o} = .ok ((),t)) :
    Active (quiet r (home j)) t ∧ CommittedInterval policy s t := by
  have cur : s.cur = home j := (congrArg Mode.cur h.mode).trans (Slots.modeUnit _ _)
  have mono : s.inMono = Slots.generated j :=
    (congrArg Mode.instance_ h.mode).trans (Slots.modeGen _ _)
  cases j <;> cases clear
  · exact ⟨⟨h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
        by simp [Mode.ofState,cur,mono,quiet,Slots.generated]⟩,
      ok.change (fun a => { a with body := b,selfTy? := o,within := none,synthetic := false })
        (fun _ => ⟨rfl,rfl,rfl⟩) s⟩
  · exact ⟨⟨h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,by simp [Mode.ofState,cur,quiet]⟩,
      ok.change (fun a => { a with body := b,selfTy? := o,within := none,synthetic := false,inMono := false }) (fun _ => ⟨rfl,rfl,rfl⟩) s⟩

/-- The block can write at the protected address. Only its outgoing
mode and syntax sources are needed to resume the schedule. -/
structure OpenBlock (policy : Policy) (r : Address) (v : Visit) (q : Block) : Prop where
  start : Active ⟨r,localMode v.job q.key⟩ q.start
  before : CommittedInterval policy v.before q.start
  resume : ∃ z, (checkBlock q.sig q.item).run q.start = .ok ((),z) ∧
    (Active ⟨r,localMode v.job q.key⟩ z →
      Active (quiet r) v.after ∧ CommittedInterval policy z v.after)

private theorem splitVisit (ok : Passive policy) (named : OwnerInput policy r v.job)
    (run : Completed v) (h : Active (quiet r) v.before) :
    match blockAt v with
    | none => Active (quiet r) v.after ∧ CommittedInterval policy v.before v.after
    | some q => OpenBlock policy r v q := by
  obtain ⟨entered,pre⟩ := localInput ok h v.job
  obtain ⟨z,run,outside⟩ := localOutput ok h run
  rw [dispatch_eq,dispatch] at run
  obtain ⟨key,b,read,callRun⟩ := bindRun run
  cases keyState read
  rw [StateT.run_bind,StateT.run_get,pure_bind] at callRun
  dsimp only at callRun
  have lookupAt : lookup v = .ok (key,signature ((v.job.localState v.before).callables.get? key),
      v.job.localState v.before) := by rw [lookup,read,okBind]; rfl
  cases hs : signature ((v.job.localState v.before).callables.get? key) with
  | none =>
    rw [hs] at callRun lookupAt
    rw [show blockAt v = none by rw [blockAt,lookupAt]; rfl]
    cases callRun
    obtain ⟨done,post⟩ := outside entered
    exact ⟨done,.seq pre post⟩
  | some sig =>
    rw [hs] at callRun lookupAt
    unfold call at callRun
    obtain ⟨o,y,owner,h₁⟩ := bindRun callRun
    obtain ⟨args,u,pars,h₂⟩ := bindRun h₁
    cases parametersUnchanged pars
    obtain ⟨prior,resolve⟩ := ownerAt named entered owner
    obtain ⟨start,mark⟩ := marked ok key args o prior
    rw [StateT.run_bind,StateT.run_modify,pure_bind] at h₂
    obtain ⟨⟨⟩,a,inside,clear⟩ := bindRun h₂
    simp only [Check.withSelfTy,StateT.run_bind,StateT.run_get,StateT.run_modify,
      pure_bind,StateT.run_pure] at inside
    obtain ⟨⟨_,b'⟩,called,reset⟩ := bindResult inside
    cases reset
    have nested := Pass.uncatch called (fun _ => ⟨_,rfl⟩)
    simp only [Check.withBody,StateT.run_bind,StateT.run_get,StateT.run_modify,
      pure_bind,StateT.run_pure] at nested
    obtain ⟨⟨_,d⟩,done,reset⟩ := bindResult nested
    cases reset
    have actual := Pass.uncatch done (fun _ => ⟨_,rfl⟩)
    have hit : blockAt v = some ⟨key,v.job.item,sig,{v.job.mark key y with selfTy? := o,body := args}⟩ := by
      rw [blockAt,lookupAt]
      change (enter v.job key sig (v.job.localState v.before)).toOption = _
      simp only [enter,owner,okBind,pars]; rfl
    rw [hit]
    dsimp only
    refine ⟨start,.seq pre (.seq resolve mark),d,actual,fun exit => ?_⟩
    obtain ⟨unmarked,release⟩ := unmark ok exit clear
    obtain ⟨last,post⟩ := outside unmarked
    exact ⟨last,.seq release post⟩

theorem openVisit (ok : Passive policy) (named : OwnerInput policy r v.job) (run : Completed v)
    (h : Active (quiet r) v.before) (hit : blockAt v = some q) : OpenBlock policy r v q := by
  have parts := splitVisit ok named run h
  rw [hit] at parts
  exact parts

/-- Block checking has only the mode and syntax inputs of the
current block. It cannot demand support for a different method. -/
def Blocks (policy : Policy) (r : Address) : Prop :=
  ∀ {j : Job} {q : Block} {z : St}, Active ⟨r,localMode j q.key⟩ q.start →
    Good (⟨r,localMode j q.key⟩ : Focus) q.item.body →
    (checkBlock q.sig q.item).run q.start = .ok ((),z) →
    Active ⟨r,localMode j q.key⟩ z ∧ CommittedInterval policy q.start z

theorem visits (ok : Passive policy) (named : Named policy r) (blocks : Blocks policy r) :
    Jobs policy (Active (quiet r)) r w := by
  intro v _ run supported h
  have parts := splitVisit ok (ownerInput named _) run h
  cases found : blockAt v with
  | none => rw [found] at parts; exact parts
  | some q =>
    rw [found] at parts
    obtain ⟨start,pre,z,body,resume⟩ := (show OpenBlock policy r v q from parts)
    obtain ⟨exit,inside⟩ := blocks (j := v.job) (q := q) start (supported _ found) body
    obtain ⟨last,post⟩ := resume exit
    exact ⟨last,.seq pre (.seq inside post)⟩

/-- For a selected block the two outside intervals now end at the
actual block entry and begin at its actual result, respectively. -/
theorem Gaps.block {p : Phases w} {rs : BodyLimits.RequestRoots st} {sp : Span}
    {name : Option String} (gaps : Gaps policy (Active (quiet r)) p)
    (ok : Passive policy) (named : Named policy r) (blocks : Blocks policy r)
    (selected : BodyLimits.roots st = .ok rs)
    (mem : v ∈ w.visits) (hit : blockAt v = some q)
    (cost : Slots.Cost sp (Slots.bodySites q.item) 1)
    (addr : r = ⟨home v.job,name,sp,none,none⟩)
    (owner : name = none ∨ name = some q.key)
    (indexed : Slots.generated v.job = true → name = some q.key) :
    Active ⟨r,localMode v.job q.key⟩ q.start ∧ CommittedInterval policy w.source q.start ∧
    ∃ z, (checkBlock q.sig q.item).run q.start = .ok ((),z) ∧
      (Active ⟨r,localMode v.job q.key⟩ z → CommittedInterval policy z st) := by
  subst r
  obtain ⟨⟨before,earlier⟩,later⟩ :=
    gaps.chosen (visits ok named blocks) selected mem hit cost owner indexed
  obtain ⟨start,enter,z,run,resume⟩ := openVisit ok (ownerInput named _) (w.completed _ mem) before hit
  refine ⟨start,.seq earlier enter,z,run,fun after => ?_⟩
  obtain ⟨out,leave⟩ := resume after
  exact .seq leave (.seq (later out) (ok.output p))

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
