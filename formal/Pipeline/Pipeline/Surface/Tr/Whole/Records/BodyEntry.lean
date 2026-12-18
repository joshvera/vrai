import Pipeline.Surface.Tr.Whole.Records.BodyVisits
import Pipeline.Surface.Tr.Whole.Records.BodyLimits
import Pipeline.Surface.Tr.Model

/-! F0019, #440. Shared recording and scope evidence at a selected
callable. Both expression and statement paths start at this same entry. -/

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyEntry
open _root_.Surface TypedTLA
open _root_.Surface.Check (St)

variable {st before after : St} {Γ : TyEnv} {cx : Cx}

/-- A fresh extension can add variables but cannot change an existing one. -/
def Extends (Γ Δ : TyEnv) : Prop := ∀ x τ, Γ x = some τ → Δ x = some τ

/-- The checker exposes the most recent binding at every spelling. A graph
can read a checker slot or shadow it with an ordinary source binding. -/
structure Scope (b : St) (Γ : TyEnv) (c : Cx) : Prop where
  receiver : b.body.hasSelf = true → ∃ x τ, c.self = some x ∧
    Front.lay c.st Front.layDepth b.body.selfTy = some τ ∧ Γ x = some τ
  visible : ∀ name t info,
    (b.body.scopes.findSome? fun sc => sc.lookup name) = some (t,info) →
    ∃ x τ, (c.locals.lookup name = some x ∨
      (c.locals.lookup name = none ∧ name = "self" ∧ c.self = some x)) ∧
      Front.lay c.st Front.layDepth t = some τ ∧ Γ x = some τ

theorem scopeExtend {Δ : TyEnv} (h : Scope before Γ cx) (ext : Extends Γ Δ) :
    Scope before Δ cx := by
  constructor
  · intro has
    obtain ⟨x,τ,name,ty,bound⟩ := h.receiver has
    exact ⟨x,τ,name,ty,ext x τ bound⟩
  · intro name t info seen
    obtain ⟨x,τ,read,ty,bound⟩ := h.visible name t info seen
    exact ⟨x,τ,read,ty,ext x τ bound⟩

variable {g : Graph} {m : String} {w : BodyHistory.History g m st}
  {i : Nat} {p : BodyHistory.Block}

/-- An initial action checks in its own empty scope. No caller bindings
leak into it, even if the checker had just visited another body. -/
theorem initScope (visit : BodyHistory.At w i p) (args : p.sig.params = [])
    (noSelf : p.item.selfParam = none)
    (entered : Check.enter.run p.start = .ok ((),before)) (unit : Nat) :
    Scope before Γ (Cx.forCall st unit p.key p.item.name.text) := by
  have installed := visit.installed
  have self := installed.self
  have locals := installed.locals
  simp [BodyHistory.parameterScope,noSelf,args] at self locals
  cases entered
  constructor
  · intro h; change p.start.body.hasSelf = true at h; simp [self] at h
  · intro name t info h
    change (([] :: p.start.body.scopes).findSome? fun sc => sc.lookup name) = _ at h
    rw [locals] at h; contradiction

private theorem oneLocal {name x : String} {t u : Check.Ty} {info o : Check.Opaque}
    (h : ([[],[(x,u,o)]].findSome? fun sc => sc.lookup name) = some (t,info)) :
    name = x ∧ t = u := by
  by_cases eq : name = x
  · subst name
    simp only [List.findSome?_cons,List.lookup_cons,beq_self_eq_true] at h
    cases h; exact ⟨rfl,rfl⟩
  · simp only [List.findSome?_cons,List.lookup_cons,beq_eq_false_iff_ne.mpr eq] at h
    contradiction

/-- Next and predicate roots use the same target state variable. The
checker introduces either the receiver or the named argument. -/
theorem stateScope {state τ} (visit : BodyHistory.At w i p) (args : p.sig.params = [state])
    (shape : p.item.selfParam = none → p.item.params.length = 1)
    (entered : Check.enter.run p.start = .ok ((),before))
    (layout : Front.lay st Front.layDepth state = some τ) (bound : Γ "self" = some τ)
    (unit : Nat) :
    Scope before Γ ((Cx.forCall st unit p.key p.item.name.text).bindState p.item) := by
  have installed := visit.installed
  have self := installed.self
  have locals := installed.locals
  cases entered
  cases recv : p.item.selfParam with
  | some x =>
    have has : p.start.body.hasSelf = true := by rw [self,recv]; rfl
    have ty : p.start.body.selfTy = state := by rw [installed.receiver has,args]; rfl
    simp [BodyHistory.parameterScope,recv,args] at locals
    constructor
    · intro _
      refine ⟨"self",τ,by simp [Cx.bindState,recv],?_,bound⟩
      simp only [Cx.bindState,recv]
      change Front.lay st Front.layDepth p.start.body.selfTy = _
      rw [ty]; exact layout
    · intro name t info h
      change (([] :: p.start.body.scopes).findSome? fun sc => sc.lookup name) = _ at h
      rw [locals] at h
      obtain ⟨eq,ty⟩ := oneLocal h
      subst name t
      simp only [Cx.bindState,recv]
      exact ⟨"self",τ,.inr (by simp),layout,bound⟩
  | none =>
    obtain ⟨⟨x,pt,sp⟩,params⟩ := List.length_eq_one_iff.mp (shape recv)
    simp [BodyHistory.parameterScope,BodyHistory.paramEntry,recv,args,params] at locals self
    constructor
    · intro h; change p.start.body.hasSelf = true at h; simp [self] at h
    · intro name t info h
      change (([] :: p.start.body.scopes).findSome? fun sc => sc.lookup name) = _ at h
      rw [locals] at h
      obtain ⟨eq,ty⟩ := oneLocal h
      subst name t
      simp only [Cx.bindState,recv,params]
      exact ⟨"self",τ,.inl (by simp [Cx.bindVar]),layout,bound⟩

/-- The request occurrence and its target calling convention. -/
abbrev Requested (rs : BodyLimits.RequestRoots st) (step : Bool) (r : BodyLimits.Root)
    (c : Cx) : Prop :=
  if step then
    (r = rs.initial ∧ st.callables.get? r.key = some (.action [] rs.state) ∧
      c = Cx.forCall st r.unit r.key r.fn.name.text) ∨
    (r = rs.next ∧ st.callables.get? r.key = some (.action [rs.state] rs.state) ∧
      c = (Cx.forCall st r.unit r.key r.fn.name.text).bindState r.fn)
  else (∃ i : Nat, ∃ p, rs.tests[i]? = some p ∧ r = p.val) ∧
    c = (Cx.forCall st r.unit r.key r.fn.name.text).bindState r.fn

/-- At a request root the checker enters a scope before the first statement.
Keep the actual predicate occurrence, including its BooleanAt witness. -/
structure Entry (rs : BodyLimits.RequestRoots st) (step : Bool) (r : BodyLimits.Root)
    (b : St) (c : Cx) (source : Recording := .fromState) : Prop where
  requested : Requested rs step r c
  installed : st.fnDefs.get? r.key = some (r.fn,r.unit)
  block : ∃ start finish : St,
    CommittedEntry st r.key start source ∧
    start.cur = r.unit ∧ start.within = some r.key ∧
    start.body.hasSelf = r.fn.selfParam.isSome ∧
    (start.body.hasSelf = true → start.body.selfTy = rs.state) ∧
    Check.enter.run start = .ok ((),b) ∧
    (if step then (Check.stepBlock r.fn.body rs.state).run start = .ok ((),finish)
     else ∃ result, (Check.block r.fn.body (some .bool)).run start = .ok (result,finish) ∧
       result.ty = .bool)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyEntry
