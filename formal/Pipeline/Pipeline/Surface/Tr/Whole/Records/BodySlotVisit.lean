import Pipeline.Surface.Tr.Whole.Records.BodySlotRoot
import Pipeline.Surface.Tr.Whole.Records.BodySlotCharge

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
open _root_.Surface
open BodyLimits.Occurrence

open _root_.Surface.Check (St M)
variable {s t z st : St} {g : Graph} {m : String} {w : History g m st}
  {xs ys : List Visit} {v : Visit} {q : Block} {sp : Span}

variable {r out : Address} {j : Job} {fact : Prop}

def quiet (r : Address) (u := 0) : Focus := ⟨r,u,none,false,false⟩
abbrev Rest (r : Address) := State (quiet r)

private theorem localInput (h : Rest r s) (j : Job) :
    State (quiet r (home j)) (j.localState s) := by
  cases j
  · exact h.atUnit _
  · exact h.restore (by
      simp [Mode.ofState,Job.localState,home,h.within,h.instance_,h.synthetic,quiet]) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (.plain rfl)

private theorem localOutput (h : Rest r v.before) (run : Completed v) :
    ∃ z, v.job.definition.run (v.job.localState v.before) = .ok ((),z) ∧
      (∀ out, State (quiet out (home v.job)) z → Rest out v.after) := by
  obtain ⟨j,b,t⟩ := v
  cases j with
  | ordinary u hdr =>
    obtain ⟨o,i,f⟩ := hdr
    obtain ⟨z,ok,rfl⟩ := Pass.inUnitEffect (i := u) (f := Check.defineCallable o i f)
      (s := b) (t := t) (a := ()) run
    refine ⟨z,ok,?_⟩
    intro out keep
    exact keep.restore (by
      change { Mode.ofState z with cur := b.cur } = _
      rw [keep.mode,h.cur]; rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (.plain rfl)
  | instanceOf mb =>
    obtain ⟨z,eq,rfl⟩ := Pass.inUnitEffect (i := mb.unit)
      (f := Check.withSubst mb.subst (Check.defineMono mb)) (s := b) (t := t) (a := ()) run
    simp only [Check.withSubst,StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind,
      StateT.run_pure] at eq
    obtain ⟨⟨_,y⟩,good,last⟩ := bindResult eq
    cases last
    refine ⟨y,Pass.uncatch good (fun _ => ⟨_,rfl⟩),?_⟩
    intro out keep
    exact keep.restore (by
      change { Mode.ofState y with cur := b.cur } = _
      rw [keep.mode,h.cur]; rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (.plain rfl)

private theorem marked {b o key} (outside : Outside r.reserved (localMode j key))
    (h : State (quiet r (home j)) s) :
    State (ρ := .expression) ⟨r,localMode j key⟩ {j.mark key s with selfTy? := o,body := b} := by
  cases j
  · exact h.restore (by
      simp [Mode.ofState,Job.mark,localMode,h.cur,h.instance_,quiet,home]) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl outside
  · exact h.restore (by
      simp [Mode.ofState,Job.mark,localMode,h.cur,quiet,home]) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl outside


private theorem unmark {key} (h : State (ρ := .expression) ⟨out,localMode j key⟩ s)
    (clear : j.clear.run s = .ok ((),t)) : State (quiet out (home j)) t := by
  cases j <;> cases clear
  · exact h.restore (by simp [Mode.ofState,h.cur,h.instance_,localMode,home])
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (.plain rfl)
  · exact h.restore (by simp [Mode.ofState,h.cur])
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (.plain rfl)

/-- A reservation can be suspended during the one body allowed to
write under its key. The site must still be empty on return. -/
def suspend (r : Address) : Address := {r with reserved := none}

theorem State.suspend {m : Mode} (h : State (ρ := .expression) ⟨r,m⟩ s) :
    State (ρ := .expression) ⟨Slots.suspend r,m⟩ s :=
  ⟨⟨h.names,h.consts,h.structs,h.types,h.impls,h.builtin,h.model,h.specs,h.calls,h.files⟩,
    h.mode,h.stored,.free,fun _ bad => nomatch bad⟩

theorem State.resume {m : Mode} (h : State (ρ := .expression) ⟨Slots.suspend r,m⟩ s)
    (off : Outside r.reserved m) (free : Vacant r.reserved s) : State (ρ := .expression) ⟨r,m⟩ s :=
  ⟨⟨h.names,h.consts,h.structs,h.types,h.impls,h.builtin,h.model,h.specs,h.calls,h.files⟩,
    h.mode,h.stored,off,free⟩

theorem transferOpen (h : Rest r v.before) (run : Completed v)
    (skip : blockAt v = none → r = out ∧ fact)
    (body : ∀ q, blockAt v = some q → State (ρ := .expression) ⟨suspend r,localMode v.job q.key⟩ q.start →
      Vacant r.reserved q.start → ∀ z, (checkBlock q.sig q.item).run q.start = .ok ((),z) →
        State (ρ := .expression) ⟨suspend out,localMode v.job q.key⟩ z ∧ Vacant out.reserved z ∧ fact) :
    Rest out v.after ∧ fact := by
  obtain ⟨z,run,outside⟩ := localOutput h run
  rw [dispatch_eq,dispatch] at run
  obtain ⟨key,b,read,callRun⟩ := bindRun run
  have ks : Safe (quiet r (home v.job)) v.job.key := by
    cases v.job <;> unfold Job.key <;> checker_slots
  have entered := (ks (localInput h _) read).1
  rw [StateT.run_bind,StateT.run_get,pure_bind] at callRun
  dsimp only at callRun
  have lookupAt : lookup v = .ok (key,signature (b.callables.get? key),b) := by
    rw [lookup,read,okBind]; rfl
  cases hs : signature (b.callables.get? key) with
  | none =>
    rw [hs] at callRun lookupAt
    obtain ⟨rfl,extra⟩ := skip (by rw [blockAt,lookupAt]; rfl)
    cases callRun
    exact ⟨outside _ entered,extra⟩
  | some sig =>
    rw [hs] at callRun lookupAt
    unfold call at callRun
    obtain ⟨o,y,owner,h₁⟩ := bindRun callRun
    obtain ⟨args,u,pars,h₂⟩ := bindRun h₁
    cases parametersUnchanged pars
    have getOwner : Safe (quiet r (home v.job)) v.job.owner := by
      cases v.job <;> unfold Job.owner <;> checker_slots
    have before := (getOwner entered owner).1
    let q : Block := ⟨key,v.job.item,sig,{v.job.mark key y with selfTy? := o,body := args}⟩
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
    have nested := Pass.uncatch called (fun _ => ⟨_,rfl⟩)
    simp only [Check.withBody,StateT.run_bind,StateT.run_get,StateT.run_modify,
      pure_bind,StateT.run_pure] at nested
    obtain ⟨⟨_,d⟩,done,reset⟩ := bindResult nested
    cases reset
    have actual := Pass.uncatch done (fun _ => ⟨_,rfl⟩)
    have entry : Vacant r.reserved q.start := by
      apply before.vacant.same
      unfold q
      cases v.job <;> rfl
    obtain ⟨kept,empty,extra⟩ := body q hit (marked .free before.suspend) entry d actual
    refine ⟨outside _ (State.resume ?_ (.plain rfl) (empty.same ?_)),extra⟩
    · refine unmark (key := q.key) ?_ clear
      exact kept.restore kept.mode rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl kept.outside
    cases e : v.job <;> rw [e] at clear <;> cases clear <;> rfl

/-- The body is the only phase allowed to switch the protected type.
An owner lookup can instantiate generic declarations before scope entry. -/
theorem transfer (h : Rest r v.before) (run : Completed v)
    (allowed : ∀ q, blockAt v = some q → Outside r.reserved (localMode v.job q.key))
    (skip : blockAt v = none → r = out ∧ fact)
    (body : ∀ q, blockAt v = some q → State (ρ := .expression) ⟨r,localMode v.job q.key⟩ q.start →
      ∀ z, (checkBlock q.sig q.item).run q.start = .ok ((),z) →
        State (ρ := .expression) ⟨out,localMode v.job q.key⟩ z ∧ fact) : Rest out v.after ∧ fact := by
  refine transferOpen h run skip ?_
  intro q hit before free z checked
  obtain ⟨kept,extra⟩ := body q hit (before.resume (allowed q hit) free) z checked
  exact ⟨kept.suspend,kept.vacant,extra⟩

theorem Tables.inactive {ρ : SlotRole} {k : FocusFor ρ} (s : St) (off : ∀ u, ¬ (k.home u).live) : Tables k s := by
  have ty {u} (t : TypeExpr) : Good (k.home u) t :=
    AllowedAt.source (fun h => (off u h).elim)
  have expr {u} (e : Expr) : Good (k.home u) e := Or.inr (fun h => (off u h).elim)
  have block {u} (b : _root_.Surface.Block) : Good (k.home u) b := Or.inl (fun h => (off u h).elim)
  have supported {u} (b : _root_.Surface.Block) : FormulaSupport (k.home u) b := by
    unfold FormulaSupport
    split
    · exact block _
    · trivial
  have fn {u} (f : FnItem) : Good (k.home u) f :=
    ⟨by rintro ⟨_,_,_⟩ _; exact ty _,ty _,fun _ => supported _⟩
  have decl {u} (t : TypeItem) : Good (k.home u) t := by
    change Good (k.home u) t.def_
    cases t.def_ with
    | atoms => exact True.intro
    | alias => exact ty _
    | variant =>
      intro c _
      change Good (k.home u) c.payload
      cases c.payload with
      | positional => exact fun _ _ => ty _
      | named => exact fun _ _ => ty _
      | none => exact True.intro
  have record {u} (t : StructItem) : Good (k.home u) t :=
    ⟨fun _ _ => ty _,fun _ _ => fn _⟩
  have impl {u} (i : ImplItem) : Good (k.home u) i :=
    ⟨fun _ _ => ty _,fun _ _ => fn _⟩
  have entry {u} (e : ModelEntry) : Good (k.home u) e := by
    cases e <;> first | exact True.intro | exact expr _
  have useItem {u} (i : UseItem) : Good (k.home u) i := by
    intro g _
    cases g with
    | type => exact ty _
    | const => exact True.intro
  constructor
  · intro _ a _
    cases a <;> first | exact True.intro | exact ty _
  · exact fun _ _ _ => ty _
  · exact fun _ _ _ => record _
  · exact fun _ _ _ => decl _
  · exact fun _ _ _ _ _ => impl _
  · exact fun _ _ => impl _
  · exact fun _ _ => entry _
  · exact fun _ _ _ _ _ => entry _
  · intro _ f _
    cases f <;> first | exact True.intro | exact supported _
  intro u
  refine ⟨?_,fun _ _ => useItem _⟩
  intro i _
  cases i <;> first
    | exact True.intro
    | exact useItem _
    | exact ty _
    | exact decl _
    | exact record _
    | exact impl _
    | exact fn _
    | exact fun _ _ => entry _

theorem Safe.checkBlock {ρ : SlotRole} {k : FocusFor ρ} {f : FnItem} {sig : Signature} (good : Good k f.body) :
    Safe k (BodyHistory.checkBlock sig f) := by
  unfold BodyHistory.checkBlock
  split
  · exact Safe.stepBlock _ _ good
  · exact seq (Safe.fnBlock _ _ good) (fun _ _ => ret trivial)

theorem preserveWhen (run : Completed v) (h : Rest r v.before)
    (allowed : ∀ q, blockAt v = some q → Outside r.reserved (localMode v.job q.key))
    (away : ∀ q, blockAt v = some q →
      Good (⟨r,localMode v.job q.key⟩ : Focus) q.item.body) : Rest r v.after := by
  refine (transfer (out := r) (fact := True) h run allowed (fun _ => ⟨rfl,trivial⟩) ?_).1
  intro q hit before z done
  exact ⟨(Safe.checkBlock (away q hit) before done).1,trivial⟩

theorem preserve {a : Target} (addr : Tracks a st r) (row : Line st v)
    (free : a.charge v.job = 0) (run : Completed v)
    (h : Rest r v.before) : Rest r v.after :=
  preserveWhen run h (fun _ _ => by rw [addr.unreserved]; exact .free)
    (fun _ hit => addr.later row hit free)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
