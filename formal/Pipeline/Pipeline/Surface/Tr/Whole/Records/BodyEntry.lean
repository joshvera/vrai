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

/- Until the shared trace lands, project the pre-block state from the
same resolved input as Check.run. On a successful run there are no
collected errors. Stop at the requested key, retaining all prior writes. -/
private def recordingStart (st : St) : St :=
  { units := st.units, model := st.model, plain := st.plain, record := true }

/-- The common part of defineCallable and defineMono before block entry. -/
private def install (key : String) (f : SFn) (owner : Option Check.Ty)
    (mono synthetic : Bool) : Check.M St := do
  let (params,ctx) ← match (← get).callables.get? key with
    | some (.fn ps _) => pure (ps,Check.Ctx.fn)
    | some (.action ps _) => pure (ps,Check.Ctx.action)
    | _ => Check.err f.span "missing callable"
  let mut b : Check.Body := { ctx, owner }
  let mut types := params
  if f.selfParam.isSome then
    let t :: rest := types | Check.err f.span "missing receiver"
    b := { b with hasSelf := true, selfTy := t, scopes := [[("self",t,.none)]] }
    types := rest
  for (.mk n pt _,t) in f.params.zip types do
    b := { b with scopes := [(n.text,t,Check.Opaque.ofType pt) :: b.scopes.head!] }
  let s ← get
  return { s with within := some key, synthetic, inMono := mono, selfTy? := owner, body := b }

private def pendingEntry (key : String) : Check.M (Option St) := do
  for _ in [0:checkDepth] do
    let mb :: rest := (← get).pending | return none
    modify fun s => { s with pending := rest }
    if mb.key == key then
      return some (← Check.inUnit mb.unit (Check.withSubst mb.subst
        (install key mb.item (some mb.owner) true (Check.lawCopy none mb.item))))
    Check.inUnit mb.unit (Check.withSubst mb.subst (Check.defineMono mb))
  Check.err default "pending entry beyond checkDepth"

private def recordedEntry (key : String) : Check.M St := do
  Check.declareTypes
  Check.declareConsts false
  Check.checkGivens
  Check.defineTypes
  Check.declareCallables
  Check.declareDerived
  Check.declareSpecs
  let _ ← Check.defineConsts
  for u in List.range (← get).units.size do
    for (owner,iface,f) in ← Check.inUnit u Check.fnItems do
      if (← Check.inUnit u (Check.callableKey owner f iface)) == key then
        return ← Check.inUnit u do
          install key f (← owner.mapM Check.namedType) false (Check.lawCopy owner f)
      Check.inUnit u (Check.defineCallable owner iface f)
  if let some b ← pendingEntry key then return b
  let _ ← Check.inUnit 0 (Check.lowerModel false)
  let some b ← pendingEntry key | Check.err default "missing recorded entry"
  return b

/-- Replay the recording prefix up to the selected callable's block. -/
def entryAt (st : St) (key : String) : Except Check.Diag St :=
  ((recordedEntry key).run (recordingStart st)).map Prod.fst

/-- The equality covers the entire St, including scopes, substitutions,
receiver and recording history. Deriving this projection by inversion of
the committed run is the shared trace obligation. -/
structure CommittedEntry (st : St) (key : String) (start : St) : Prop where
  recorded : ∃ info final, (Check.run false).run (recordingStart st) = .ok (info,final) ∧
    st = { final with effects := st.effects }
  atEntry : entryAt st key = .ok start

theorem entryUnique {key : String} (x : CommittedEntry st key before)
    (y : CommittedEntry st key after) : before = after :=
  Except.ok.inj (x.atEntry.symm.trans y.atEntry)

/-- The Cell and Other structures may both have an enabled field.
Distinct receiver types already contradict equality of the entries. -/
theorem noOtherReplay {key : String} {cell other : Nat}
    (actual : CommittedEntry st key before) (cellTy : before.body.selfTy = .def_ cell)
    (replayTy : after.body.selfTy = .def_ other) (different : cell ≠ other) :
    ¬ CommittedEntry st key after := by
  intro replay
  rw [← entryUnique actual replay,cellTy] at replayTy
  cases replayTy
  exact different rfl

/-- At a request root the checker enters a scope before the first statement.
Keep the actual predicate occurrence, including its BooleanAt witness. -/
structure Entry (rs : BodyLimits.RequestRoots st) (step : Bool) (r : BodyLimits.Root)
    (b : St) (c : Cx) : Prop where
  requested : if step then
      (r = rs.initial ∧ st.callables.get? r.key = some (.action [] rs.state) ∧
        c = Cx.forCall st r.unit r.key r.fn.name.text) ∨
      (r = rs.next ∧ st.callables.get? r.key = some (.action [rs.state] rs.state) ∧
        c = (Cx.forCall st r.unit r.key r.fn.name.text).bindState r.fn)
    else (∃ i : Nat, ∃ p, rs.tests[i]? = some p ∧ r = p.val) ∧
      c = (Cx.forCall st r.unit r.key r.fn.name.text).bindState r.fn
  installed : st.fnDefs.get? r.key = some (r.fn,r.unit)
  block : ∃ start finish : St,
    CommittedEntry st r.key start ∧
    start.cur = r.unit ∧ start.within = some r.key ∧
    start.body.hasSelf = r.fn.selfParam.isSome ∧
    (start.body.hasSelf = true → start.body.selfTy = rs.state) ∧
    Check.enter.run start = .ok ((),b) ∧
    (if step then (Check.stepBlock r.fn.body rs.state).run start = .ok ((),finish)
     else ∃ result, (Check.block r.fn.body (some .bool)).run start = .ok (result,finish) ∧
       result.ty = .bool)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyEntry
