import Pipeline.Surface.Tr.Whole.Records.BodyLimits
import Pipeline.Surface.Tr.Model

/-! F0019, #440. Induct on successful checker runs inside a lexical scope.
The checker's loop keeps its depth across statements. Translation spends
fuel on the suffix, which can resume in a larger environment. -/

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)

variable {Φ : FnTyEnv} {Γ : TyEnv} {cx : Cx} {k : Nat}
  {F : TyEnv → Type} {alg : Alg Φ F} {out : Out Φ F}
  {ss : List SStmt} {tail : SExpr}

/-- No prefix means no change of type, term or environment. -/
theorem valueNil {v : STm Φ Γ} (child : tr k Φ Γ cx tail = .ok v) :
    trBlock (k+1) Φ Γ cx [] tail = .ok v := by
  rw [trBlock.eq_def]
  exact child

theorem actionNil {a : F Γ} (child : trA k Φ Γ cx F alg out tail = .ok a) :
    trBlockA (k+1) Φ Γ cx F alg out [] tail = .ok a := by
  rw [trBlockA.eq_def]
  exact child

/-- A next-state leaf with no recursive translation premise. The receiver
may have any name or layout. No global restriction on coercions is used. -/
theorem returnSelf {S : Ty} {x : Var} (sp : Span)
    (plain : cx.wantAtRec cx.unit sp = none)
    (self : cx.self = some x) (bound : Γ x = some S) :
    trBlockA (k+3) Φ Γ cx _ (Alg.act Φ S) (Out.top S) [] (.mk .selfValue sp) =
      .ok (Ta.ret ⟨.var x,.var bound⟩) := by
  have read : tr (k+1) Φ Γ cx (.mk .selfValue sp) = .ok ⟨S,⟨.var x,.var bound⟩⟩ := by
    rw [tr,plain]
    simp only [self,Tm.var]
    split
    · rename_i t ht
      rw [bound] at ht
      cases ht
      rfl
    · rename_i h
      rw [bound] at h
      contradiction
  apply actionNil
  rw [trA.eq_def]
  simp [read,Out.top,Bind.bind,Except.bind,STm.at,Tm.at?,Tm.cast,pure,Except.pure]

theorem guardCons {c : SExpr} {t : Tm Φ Γ .bool} {a : F Γ} (sp : Span)
    (test : trAt k Φ Γ cx .bool c = .ok t)
    (rest : trBlockA k Φ Γ cx F alg out ss tail = .ok a) :
    trBlockA (k+1) Φ Γ cx F alg out (.require c sp :: ss) tail = .ok (alg.req t a) := by
  rw [trBlockA.eq_def]
  change (do return alg.req (← trAt k Φ Γ cx .bool c)
               (← trBlockA k Φ Γ cx F alg out ss tail)) = _
  rw [test,rest]
  rfl

theorem actionIf {c no : SExpr} {t : Tm Φ Γ .bool} {a b : F Γ} (s sp : Span)
    (test : trAt k Φ Γ cx .bool c = .ok t)
    (yes : trBlockA k Φ Γ cx F alg out ss tail = .ok a)
    (other : trA k Φ Γ cx F alg out no = .ok b) :
    trA (k+1) Φ Γ cx F alg out (.mk (.if_ c (.mk ss tail s) (some no)) sp) =
      .ok (alg.any [alg.req t a, alg.req (Tm.not t) b]) := by
  rw [trA.eq_def]
  simp only [test,yes,other]
  rfl

theorem actionBlock {a : F Γ} (s sp : Span)
    (child : trBlockA k Φ Γ cx F alg out ss tail = .ok a) :
    trA (k+1) Φ Γ cx F alg out (.mk (.block (.mk ss tail s)) sp) = .ok a := by
  rw [trA.eq_def]
  exact child

/-- Includes both construction and spread. The continuation receives the
whole record once, including when a bound action resumes its caller. -/
theorem returnStruct {p : _root_.Surface.Path} {args fields base sp} {v : STm Φ Γ} {a : F Γ}
    (value : tr k Φ Γ cx (.mk (.struct p args fields base) sp) = .ok v)
    (resume : out.k Γ v = .ok a) :
    trA (k+1) Φ Γ cx F alg out (.mk (.struct p args fields base) sp) = .ok a := by
  rw [trA.eq_def]
  change (do let t ← tr k Φ Γ cx (.mk (.struct p args fields base) sp)
             out.k Γ t) = _
  rw [value]
  exact resume

/-- At either action root a state term meets the top continuation directly. -/
theorem stateResult {S : Ty} {p : _root_.Surface.Path} {args fields base sp} {t : Tm Φ Γ S}
    (value : tr k Φ Γ cx (.mk (.struct p args fields base) sp) = .ok ⟨S,t⟩) :
    trBlockA (k+2) Φ Γ cx _ (Alg.act Φ S) (Out.top S) []
      (.mk (.struct p args fields base) sp) = .ok (Ta.ret t) := by
  apply actionNil
  apply returnStruct value
  simp [Out.top,Bind.bind,Except.bind,STm.at,Tm.at?,Tm.cast,pure,Except.pure]

/-- The loop inside stepBlockAt, after scope entry and before scope exit. -/
def steps (d : Nat) (state : Check.Ty) (ss : List SStmt) (tail : SExpr) : Check.M Unit := do
  for s in ss do Check.stepStmtAt d s
  Check.stepAt d tail state

variable {d : Nat} {state : Check.Ty} {before after : St}

private theorem bindOk {α β : Type} {x : α} {f : α → Except Check.Diag β} :
    (Except.ok x >>= f) = f x := rfl

theorem stepsCons {s : SStmt}
    (run : (steps d state (s :: ss) tail).run before = .ok ((),after)) :
    ∃ mid, (Check.stepStmtAt d s).run before = .ok ((),mid) ∧
      (steps d state ss tail).run mid = .ok ((),after) := by
  unfold steps at *
  cases h : (Check.stepStmtAt d s).run before with
  | error err =>
    simp only [List.forIn_cons, StateT.run_bind, h] at run
    contradiction
  | ok pair =>
    obtain ⟨⟨⟩,mid⟩ := pair
    refine ⟨mid,rfl,?_⟩
    simp only [List.forIn_cons, StateT.run_bind, h, bindOk] at run
    exact run

/-- The body of one iteration of blockAt. In particular the annotation is
resolved before the value, and the pattern is checked after it. -/
def binding (d : Nat) : SStmt → Check.M Unit
  | .require _ sp | .requireLet _ _ sp =>
    Check.err sp "`require` is a guard of an action; a function has no guards"
  | .let_ p t v _ => do
    let w ← t.mapM (Check.tyAt d)
    let vv ← Check.exprAt d v w
    Check.letPatternAt d p vv.ty vv.plain

def values (d : Nat) (want : Option Check.Ty) (ss : List SStmt) (tail : SExpr) : Check.M V := do
  for s in ss do binding d s
  Check.exprAt d tail want

variable {want : Option Check.Ty} {v : V} {sp : Span}

theorem blockRun :
    Check.blockAt (d+1) (.mk ss tail sp) want = Check.scope (do
      let r ← values d want ss tail
      return if ss.isEmpty then r else { ty := r.ty, plain := r.plain }) := by
  rw [Check.blockAt]
  unfold values
  simp only [bind_assoc]
  apply congrArg Check.scope
  congr 1
  congr 1
  funext s u
  cases s <;> simp only [binding, bind_assoc]

theorem stepBlockRun :
    Check.stepBlockAt (d+1) (.mk ss tail sp) state = Check.scope (steps d state ss tail) := by
  rw [Check.stepBlockAt]
  rfl

theorem valuesCons {s : SStmt}
    (run : (values d want (s :: ss) tail).run before = .ok (v,after)) :
    ∃ mid, (binding d s).run before = .ok ((),mid) ∧
      (values d want ss tail).run mid = .ok (v,after) := by
  unfold values at *
  cases h : (binding d s).run before with
  | error err =>
    simp only [List.forIn_cons, StateT.run_bind, h] at run
    contradiction
  | ok pair =>
    obtain ⟨⟨⟩,mid⟩ := pair
    refine ⟨mid,rfl,?_⟩
    simp only [List.forIn_cons, StateT.run_bind, h, bindOk] at run
    exact run

/-- The induction motive is left general so the suffix can quantify over
fresh extensions, including those introduced inside a bound action. -/
theorem stepsInduction {st : St} {rs : BodyLimits.RequestRoots st}
    (selected : BodyLimits.roots st = .ok rs)
    (run : (steps d state ss tail).run before = .ok ((),after))
    (P : St → List SStmt → Prop)
    (finish : ∀ b, (Check.stepAt d tail state).run b = .ok ((),after) → P b [])
    (bindCase : ∀ b m p t e s rest,
      (Check.stepStmtAt d (.let_ p t e s)).run b = .ok ((),m) →
      (steps d state rest tail).run m = .ok ((),after) →
      BodyLimits.SpanInjective st →
      P m rest → P b (.let_ p t e s :: rest))
    (guardCase : ∀ b m e s rest,
      (Check.stepStmtAt d (.require e s)).run b = .ok ((),m) →
      (steps d state rest tail).run m = .ok ((),after) →
      P m rest → P b (.require e s :: rest))
    (matchCase : ∀ b m p e s rest,
      (Check.stepStmtAt d (.requireLet p e s)).run b = .ok ((),m) →
      (steps d state rest tail).run m = .ok ((),after) →
      BodyLimits.SpanInjective st →
      P m rest → P b (.requireLet p e s :: rest)) :
    P before ss := by
  induction ss generalizing before with
  | nil =>
    simp only [steps,List.forIn_nil,pure_bind] at run
    exact finish before run
  | cons s rest ih =>
    obtain ⟨mid,head,next⟩ := stepsCons run
    cases s with
    | let_ p t e s =>
      exact bindCase _ _ _ _ _ _ _ head next (BodyLimits.roots_spanInjective selected) (ih next)
    | require e s => exact guardCase _ _ _ _ _ head next (ih next)
    | requireLet p e s =>
      exact matchCase _ _ _ _ _ _ head next (BodyLimits.roots_spanInjective selected) (ih next)

theorem valuesInduction {st : St} {rs : BodyLimits.RequestRoots st}
    (selected : BodyLimits.roots st = .ok rs)
    (run : (values d want ss tail).run before = .ok (v,after))
    (P : St → List SStmt → Prop)
    (finish : ∀ b, (Check.exprAt d tail want).run b = .ok (v,after) → P b [])
    (bindCase : ∀ b m p t e s rest,
      (binding d (.let_ p t e s)).run b = .ok ((),m) →
      (values d want rest tail).run m = .ok (v,after) →
      BodyLimits.SpanInjective st →
      P m rest → P b (.let_ p t e s :: rest)) :
    P before ss := by
  induction ss generalizing before with
  | nil =>
    simp only [values,List.forIn_nil,pure_bind] at run
    exact finish before run
  | cons s rest ih =>
    obtain ⟨mid,head,next⟩ := valuesCons run
    cases s with
    | let_ p t e s =>
      exact bindCase _ _ _ _ _ _ _ head next (BodyLimits.roots_spanInjective selected) (ih next)
    | require e s => contradiction
    | requireLet p e s => contradiction


/-- Unannotated value lets do no type lookup before checking the RHS.
The pattern receives exactly its type and opaque-field information. -/
theorem unannotatedRun {p : Pattern} {e : SExpr}
    (run : (binding d (.let_ p none e sp)).run before = .ok ((),after)) :
    ∃ w mid, (Check.exprAt d e none).run before = .ok (w,mid) ∧
      (Check.letPatternAt d p w.ty w.plain).run mid = .ok ((),after) := by
  change (do let w ← Check.exprAt d e none
             Check.letPatternAt d p w.ty w.plain : Check.M Unit).run before = _ at run
  rw [StateT.run_bind] at run
  cases h : (Check.exprAt d e none).run before with
  | error err => rw [h] at run; contradiction
  | ok pair =>
    obtain ⟨w,mid⟩ := pair
    rw [h,bindOk] at run
    exact ⟨w,mid,rfl,run⟩

/-- A name consumes the value before extending either environment. -/
theorem valueName {x : Ident} {t e} {u : STm Φ Γ}
    {r : STm Φ (Γ.extend (cx.name x.text) u.ty)} (path pat s : Span)
    (rhs : trLetValue k Φ Γ cx t e = .ok u)
    (rest : trBlock k Φ (Γ.extend (cx.name x.text) u.ty) (cx.bind x.text) ss tail = .ok r) :
    trBlock (k+1) Φ Γ cx (.let_ (.mk (.path ⟨[x],path⟩) pat) t e s :: ss) tail =
      .ok ⟨r.ty,Tm.letIn (cx.name x.text) u.tm r.tm⟩ := by
  rw [trBlock.eq_def]
  simp only [rhs,Bind.bind,Except.bind,rest]
  rfl

/-- The checker flattens else-if chains. A translation step still consumes
one condition, the corresponding block, and the ordered remainder. -/
theorem valueIf {c no : SExpr} {t : Tm Φ Γ .bool} {τ : Ty} {a b : Tm Φ Γ τ} (s sp : Span)
    (plain : cx.wantAtRec cx.unit sp = none)
    (ty : cx.tyAt sp = .ok τ)
    (test : trAt k Φ Γ cx .bool c = .ok t)
    (yes : trBlockAt k Φ Γ cx τ ss tail = .ok a)
    (other : trAt k Φ Γ cx τ no = .ok b) :
    tr (k+1) Φ Γ cx (.mk (.if_ c (.mk ss tail s) (some no)) sp) =
      .ok ⟨τ,Tm.ite t a b⟩ := by
  rw [tr,plain]
  simp only [ty,Bind.bind,Except.bind,test,yes,other]
  rfl

theorem valueBlock {u : STm Φ Γ} (s sp : Span)
    (plain : cx.wantAtRec cx.unit sp = none)
    (child : trBlock k Φ Γ cx ss tail = .ok u) :
    tr (k+1) Φ Γ cx (.mk (.block (.mk ss tail s)) sp) = .ok u := by
  rw [tr,plain]
  exact child

/-- Expose the actual Boolean child, including the state it leaves for
the suffix. The step statement itself contributes no further writes. -/
theorem guardRun {e : SExpr}
    (run : (Check.stepStmtAt (d+1) (.require e sp)).run before = .ok ((),after)) :
    ∃ w, (Check.exprAt d e (some .bool)).run before = .ok (w,after) := by
  rw [Check.stepStmtAt] at run
  cases h : (Check.exprAt d e (some .bool)).run before with
  | error err =>
    simp only [StateT.run_bind,h] at run
    contradiction
  | ok pair =>
    obtain ⟨w,m⟩ := pair
    simp only [StateT.run_bind,h,bindOk] at run
    change Except.ok (ε := Check.Diag) ((),m) = .ok ((),after) at run
    have hm : m = after := congrArg Prod.snd (Except.ok.inj run)
    subst m
    exact ⟨w,rfl⟩


/- Temporary local projection of #440 Reached. Only the source path and
typing facts are evidence here. In particular no read of an annotation,
coercion or resolution table is assumed to agree with a fresh check. -/
variable {st : St} {rs : BodyLimits.RequestRoots st}

/-- A fresh extension can add variables but cannot change an existing one. -/
def Extends (Γ Δ : TyEnv) : Prop := ∀ x τ, Γ x = some τ → Δ x = some τ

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

/-- The equality covers the entire St, including scopes, substitutions,
receiver and recording history. Deriving this projection by inversion of
the committed run is the shared trace obligation. -/
structure CommittedEntry (st : St) (key : String) (start : St) : Prop where
  recorded : ∃ info final, (Check.run false).run (recordingStart st) = .ok (info,final) ∧
    st = { final with effects := st.effects }
  atEntry : ((recordedEntry key).run (recordingStart st)).map Prod.fst = .ok start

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

/-- Source path to the current suffix. The two recursive edges are the
ones used below. Each stores the child check at its own depth and the
actual intermediate state. The index n counts fuel after block entry. -/
inductive StmtPath (rs : BodyLimits.RequestRoots st) (tail : SExpr) :
    Bool → Nat → St → List SStmt → Nat → TyEnv → Cx → Prop where
  | root {step r b c xs sp Γ} (entry : Entry rs step r b c)
      (body : r.fn.body = .mk xs tail sp) :
      StmtPath rs tail step (checkDepth-1) b xs (if step then 999 else 998) Γ c
  | guard {d b m e s rest j Γ c w}
      (parent : StmtPath rs tail true (d+1) b (.require e s :: rest) (j+1) Γ c)
      (checked : (Check.exprAt d e (some .bool)).run b = .ok (w,m))
      (ty : w.ty = .bool) :
      StmtPath rs tail true (d+1) m rest j Γ c
  | name {d b m mid x path pat e s rest j Γ c w σ}
      (parent : StmtPath rs tail false d b
        (.let_ (.mk (.path ⟨[x],path⟩) pat) none e s :: rest) (j+1) Γ c)
      (checked : (Check.exprAt d e none).run b = .ok (w,mid))
      (pattern : (Check.letPatternAt d (.mk (.path ⟨[x],path⟩) pat) w.ty w.plain).run mid =
        .ok ((),m))
      (ty : Front.lay st Front.layDepth w.ty = some σ) :
      StmtPath rs tail false d m rest j (Γ.extend (c.name x.text) σ) (c.bind x.text)

/-- The recording context survives a guard. Only a binder changes its scope. -/
structure Frame (b : St) (Γ : TyEnv) (c : Cx) : Prop where
  unit : b.cur = c.unit
  owner : b.within = some c.key
  recording : b.record = true
  scope : Scope b Γ c

structure StmtReached (rs : BodyLimits.RequestRoots st) (step : Bool) (d : Nat)
    (b : St) (xs : List SStmt) (tail : SExpr) (n : Nat) (Γ : TyEnv) (c : Cx) : Prop where
  checked : ∃ g model, Check.checkModel g model true = .ok st
  scan : BodyLimits.scan st = .ok ()
  path : StmtPath rs tail step d b xs n Γ c
  finalState : c.st = st
  frame : Frame b Γ c
  budget : xs.length < n

/-- The returned V already includes expectedV. It stays fixed as the
statement prefix shrinks, including before any binder is consumed. -/
structure ValueReached (rs : BodyLimits.RequestRoots st) (d : Nat) (want : Option Check.Ty)
    (b : St) (xs : List SStmt) (tail : SExpr) (v : V) (z : St)
    (n : Nat) (Γ : TyEnv) (c : Cx) (τ : Ty) : Prop where
  site : StmtReached rs false d b xs tail n Γ c
  run : (values d want xs tail).run b = .ok (v,z)
  expected : want = some .bool
  result : Front.lay st Front.layDepth v.ty = some τ
  destination : ∀ t, want = some t → Front.lay st Front.layDepth t = some τ

/-- Only the top return context is installed along root and guard edges.
Bound actions and Boolean observations need their own source edges. -/
inductive Handles (Φ : FnTyEnv) (τ : Ty) :
    (F : TyEnv → Type) → Alg Φ F → Out Φ F → Prop where
  | top : Handles Φ τ _ (Alg.act Φ τ) (Out.top τ)

/-- At top level even a change of environment is harmless. -/
theorem handlesTerm {τ : Ty} (h : Handles Φ τ F alg out) (t : Tm Φ Γ τ) :
    ∃ a, out.k Γ ⟨τ,t⟩ = .ok a := by
  cases h
  exact ⟨Ta.ret t, by simp [Out.top,Bind.bind,Except.bind,STm.at,Tm.at?,Tm.cast,pure,Except.pure]⟩

/-- The same continuation accepts the checked state after any fresh
extension. The checker returns Unit for a step, so use its state index. -/
structure ActionReached (rs : BodyLimits.RequestRoots st) (d : Nat) (state : Check.Ty)
    (b : St) (xs : List SStmt) (tail : SExpr) (z : St)
    (n : Nat) (Γ : TyEnv) (c : Cx) (alg : Alg Φ F) (out : Out Φ F) : Prop where
  site : StmtReached rs true d b xs tail n Γ c
  run : (steps d state xs tail).run b = .ok ((),z)
  expected : state = rs.state
  continuation : ∃ τ, Front.lay st Front.layDepth state = some τ ∧
    Handles Φ τ F alg out

/- Review regressions. These contradictions use the local facts alone,
without a lookup law, a translation hypothesis or the root signature. -/
theorem noBoolAsInt
    (h : ValueReached rs d want before ss tail v after k Γ cx .int) :
    v.ty ≠ .bool := by
  intro bool
  have result := h.result
  rw [bool] at result
  change some Ty.bool = some Ty.int at result
  contradiction

theorem noBoolToIntReturn
    (h : ActionReached rs d .bool before ss tail after k Γ cx
      (Alg.act Φ .int) (Out.top .int)) : False := by
  obtain ⟨τ,result,handler⟩ := h.continuation
  change some Ty.bool = some τ at result
  cases result
  obtain ⟨a,ok⟩ := handlesTerm (Γ := Γ) handler (Tm.boolLit true)
  contradiction

theorem receiverPresent {step : Bool} {Δ : TyEnv}
    (h : StmtReached rs step d before ss tail k Γ cx)
    (has : before.body.hasSelf = true) (ext : Extends Γ Δ) :
    ∃ x τ, cx.self = some x ∧ Front.lay st Front.layDepth before.body.selfTy = some τ ∧
      Δ x = some τ := by
  obtain ⟨x,τ,self,ty,bound⟩ := (scopeExtend h.frame.scope ext).receiver has
  rw [h.finalState] at ty
  exact ⟨x,τ,self,ty,bound⟩

/- Open laws for round 8 (see docs/research/induct-stmt.md). Annotation
replay needs aliasTys and constTys hits to agree with fresh checks under
the active substitution, including range equality and the declaration
owner of each constant endpoint. -/
example (selected : BodyLimits.roots st = .ok rs)
    (run : (steps (d+1) state ss tail).run before = .ok ((),after))
    (tailIH : ∀ b n Δ c, ActionReached rs (d+1) state b [] tail after n Δ c alg out →
      (Check.stepAt (d+1) tail state).run b = .ok ((),after) →
      ∃ a, trA n Φ Δ c F alg out tail = .ok a)
    (guardIH : ∀ b m e s rest n Δ c w,
      ActionReached rs (d+1) state b (.require e s :: rest) tail after n Δ c alg out →
      (Check.exprAt d e (some .bool)).run b = .ok (w,m) →
      w.ty = .bool ∧ Frame m Δ c ∧ ∃ t, trAt n Φ Δ c .bool e = .ok t) :
    ∀ n Δ c, ActionReached rs (d+1) state before ss tail after n Δ c alg out →
      ∃ a, trBlockA (n+1) Φ Δ c F alg out ss tail = .ok a := by
  refine stepsInduction selected run (fun b xs => ∀ n Δ c,
    ActionReached rs (d+1) state b xs tail after n Δ c alg out →
    ∃ a, trBlockA (n+1) Φ Δ c F alg out xs tail = .ok a) ?_ ?_ ?_ ?_
  · intro b checked n Δ c h
    obtain ⟨a,done⟩ := tailIH b n Δ c h checked
    exact ⟨a,actionNil done⟩
  · intro b m p ann e s rest head next spans ih n Δ c h
    by_cases choice : ∃ path sp args, e.k = .call (.mk (.path path) sp) args ∧
        Check.pathText path = "one_of"
    · by_cases maps : ∃ f a i u v r t z, e.k = .call f [.mk a
          (.mk (.call (.mk (.path ⟨[i],u⟩) v) [r,t]) z)] ∧ i.text = "maps"
      · sorry -- maps: bound owner and range equality for closed keys, annotation replay
      · sorry -- one_of: set type lookup and annotation replay for annNoNat
    · by_cases action : ∃ w u call z,
          (ann.mapM (Check.tyAt d)).run b = .ok (w,u) ∧
          (Check.actionCallAt d e).run u = .ok (some call,z)
      · by_cases name : ∃ q pos, p = .mk (.path q) pos
        · sorry -- bound name: action resolution and signature lookup, annotation replay
        · sorry -- bound tuple: action resolution, signature and pattern lookup, annotation replay
      · by_cases name : ∃ x path pos, p = .mk (.path ⟨[x],path⟩) pos
        · sorry -- value name: negative action lookup and annotation replay
        · sorry -- value pattern: negative action lookup, pattern lookup and annotation replay
  · intro b m e s rest head next ih n Δ c h
    obtain ⟨w,read⟩ := guardRun head
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.ne_of_gt (Nat.zero_lt_of_lt h.site.budget))
    obtain ⟨ty,frame,t,test⟩ := guardIH b m e s rest (j+1) Δ c w h read
    have site := h.site
    have budget : rest.length < j := Nat.lt_of_succ_lt_succ site.budget
    obtain ⟨a,done⟩ := ih j Δ c
      ⟨⟨site.checked,site.scan,.guard site.path read ty,site.finalState,frame,budget⟩,
        next,h.expected,h.continuation⟩
    exact ⟨_,guardCons s test done⟩
  · intro b m p e s rest head next spans ih n Δ c h
    sorry -- require let: scrutinee and pattern lookup in the effective instance

example (selected : BodyLimits.roots st = .ok rs)
    (run : (values d want ss tail).run before = .ok (v,after))
    (τ : Ty)
    (tailIH : ∀ b n Δ c, ValueReached rs d want b [] tail v after n Δ c τ →
      (Check.exprAt d tail want).run b = .ok (v,after) →
      ∃ t, tr n Φ Δ c tail = .ok ⟨τ,t⟩)
    (nameIH : ∀ b m (x : Ident) path pat e s rest j Δ c (w : V) mid,
      ValueReached rs d want b (.let_ (.mk (.path ⟨[x],path⟩) pat) none e s :: rest)
        tail v after (j+1) Δ c τ →
      (Check.exprAt d e none).run b = .ok (w,mid) →
      (Check.letPatternAt d (.mk (.path ⟨[x],path⟩) pat) w.ty w.plain).run mid = .ok ((),m) →
      ∃ σ, Front.lay st Front.layDepth w.ty = some σ ∧
        Frame m (Δ.extend (c.name x.text) σ) (c.bind x.text) ∧
        ∃ t, tr j Φ Δ c e = .ok ⟨σ,t⟩) :
    ∀ n Δ c, ValueReached rs d want before ss tail v after n Δ c τ →
      ∃ t, trBlock (n+1) Φ Δ c ss tail = .ok ⟨τ,t⟩ := by
  refine valuesInduction selected run (fun b xs => ∀ n Δ c,
    ValueReached rs d want b xs tail v after n Δ c τ →
    ∃ t, trBlock (n+1) Φ Δ c xs tail = .ok ⟨τ,t⟩) ?_ ?_
  · intro b checked n Δ c h
    obtain ⟨t,done⟩ := tailIH b n Δ c h checked
    exact ⟨t,valueNil done⟩
  · intro b m p ann e s rest head next spans ih n Δ c h
    by_cases simple : ∃ x path pat, p = .mk (.path ⟨[x],path⟩) pat
    · obtain ⟨x,path,pat,rfl⟩ := simple
      cases ann with
      | some te =>
        sorry -- annotation replay, including Self owner and substitution cache agreement
      | none =>
        obtain ⟨w,mid,checked,pattern⟩ := unannotatedRun head
        obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero
          (Nat.ne_of_gt (Nat.zero_lt_of_lt h.site.budget))
        obtain ⟨σ,ty,frame,t,rhs⟩ := nameIH b m x path pat e s rest j Δ c w mid h checked pattern
        have site := h.site
        have budget : rest.length < j := Nat.lt_of_succ_lt_succ site.budget
        obtain ⟨r,done⟩ := ih j (Δ.extend (c.name x.text) σ) (c.bind x.text)
          ⟨⟨site.checked,site.scan,.name site.path checked pattern ty,site.finalState,
            frame,budget⟩,next,h.expected,h.result,h.destination⟩
        have read : trLetValue (j+1) Φ Δ c none e = .ok ⟨σ,t⟩ := by
          rw [trLetValue.eq_def]
          exact rhs
        exact ⟨_,valueName path pat s read done⟩
    · sorry -- pattern and tail type lookup, annotation replay if present

private def drawProbe (sp : Span) (d r : SExpr) : SStmt :=
  .let_ (.mk (.path ⟨[⟨"x",sp⟩],sp⟩) sp) none
    (.mk (.call (.mk (.path ⟨[⟨"one_of",sp⟩],sp⟩) sp)
      [.mk none (.mk (.call (.mk (.path ⟨[⟨"choices",sp⟩],sp⟩) sp)
        [.mk none d,.mk none r]) sp)]) sp) sp

/-- A binary set-valued call is still a draw when its name is not maps. -/
theorem binaryDraw (sp : Span) (d r : SExpr) :
    let choices : SExpr := .mk (.call (.mk (.path ⟨[⟨"choices",sp⟩],sp⟩) sp)
      [.mk none d,.mk none r]) sp
    trBlockA (k+1) Φ Γ cx F alg out (drawProbe sp d r :: ss) tail = (do
      cx.annNoNat none
      let set ← tr k Φ Γ cx choices
      let t ← setElem "one_of" set.ty
      return alg.oneOf (cx.name "x") (← set.at (.set t) "one_of's set")
        (← trBlockA k Φ (Γ.extend (cx.name "x") t) (cx.bind "x") F alg out ss tail)) := by
  dsimp only
  rw [trBlockA.eq_def]
  rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
