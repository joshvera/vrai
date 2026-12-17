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

/-- Pattern lets are evaluated in order. The final environment, including
the temporary, is the one in which the suffix must be proved. -/
def letEnv : List (PLet Φ) → TyEnv → TyEnv
  | [], Δ => Δ
  | l :: ls, Δ => letEnv ls (Δ.extend l.x l.ty)

def Ready : List (PLet Φ) → TyEnv → Prop
  | [], _ => True
  | l :: ls, Δ => (∃ t, l.v Δ = .ok t) ∧ Ready ls (Δ.extend l.x l.ty)

theorem wrapValue {ls : List (PLet Φ)} {τ : Ty} {body : Open Φ τ}
    (ready : Ready ls Γ) (child : ∃ t, body (letEnv ls Γ) = .ok t) :
    ∃ t, wrapLets ls Γ body = .ok t := by
  induction ls generalizing Γ with
  | nil => exact child
  | cons l ls ih =>
    obtain ⟨⟨u,val⟩,rest⟩ := ready
    obtain ⟨v,done⟩ := ih rest child
    rw [wrapLets,val,done]
    exact ⟨_,rfl⟩

theorem wrapAction {ls : List (PLet Φ)} {body : (Δ : TyEnv) → E (F Δ)}
    (ready : Ready ls Γ) (child : ∃ a, body (letEnv ls Γ) = .ok a) :
    ∃ a, wrapLetsA alg ls Γ body = .ok a := by
  induction ls generalizing Γ with
  | nil => exact child
  | cons l ls ih =>
    obtain ⟨⟨u,val⟩,rest⟩ := ready
    obtain ⟨v,done⟩ := ih rest child
    rw [wrapLetsA,val,done]
    exact ⟨_,rfl⟩

/-- Inlined calls and closed map picks may reuse dead temporary slots.
Only target variables visible to the suspended caller must survive. -/
def Preserves (c : Cx) (Γ Δ : TyEnv) : Prop :=
  ∀ x, x ∈ c.live → Δ x = Γ x

def Simple (p : Pattern) : Prop := ∃ x path pat, p = .mk (.path ⟨[x],path⟩) pat

def Draw (p : Pattern) (e : SExpr) : Prop :=
  Simple p ∧ ∃ one path fn a arg sp, e = .mk (.call (.mk (.path ⟨[one],path⟩) fn)
    [.mk a arg]) sp ∧ one.text = "one_of"

/-- Erase just the two fields a pattern may change. In particular, the
constant stack, active declarations and recording owner are preserved. -/
def caller (c : Cx) : Cx := { c with locals := [], tempDepth := 0 }

/-- Follow all three mutually recursive pattern operations. Subpatterns
start in the accumulator's context, including bindings of earlier fields. -/
theorem patternCaller (Φ : FnTyEnv) (n : Nat) :
    (∀ c p t σ v (r : PRes Φ), matchPat n c p t σ v = .ok r → caller r.cx = caller c) ∧
    (∀ c ts v ps (a r : PRes Φ), subPats n c ts v ps a = .ok r →
      caller r.cx = caller a.cx) ∧
    (∀ c x ts i fs ps σ v (r : PRes Φ), payload n c x ts i fs ps σ v = .ok r →
      caller r.cx = caller c) := by
  induction n with
  | zero =>
    refine ⟨?_,?_,?_⟩ <;> intros <;> rename_i h <;>
      simp [matchPat, subPats, payload, fuelErr, throw] at h
  | succ n ih =>
    obtain ⟨pat,fields,ctor⟩ := ih
    refine ⟨?_,?_,?_⟩
    · rintro c ⟨k,sp⟩ t σ v r h
      cases k <;> rw [matchPat.eq_def] at h <;>
        simp only [Bind.bind, Except.bind, pure, Except.pure] at h
      all_goals
        repeat' first
          | exact ctor _ _ _ _ _ _ _ _ _ h
          | exact fields _ _ _ _ _ _ h
          | solve | cases h <;> rfl
          | split at h
    · intro c ts v ps a r h
      cases ps with
      | nil => rw [subPats.eq_def] at h; cases h; rfl
      | cons head rest =>
        obtain ⟨j,q,t⟩ := head
        rw [subPats.eq_def] at h
        simp only [Bind.bind, Except.bind] at h
        split at h
        · contradiction
        · rename_i u eq
          exact (fields _ _ _ _ _ _ h).trans (pat _ _ _ _ _ u eq)
    · intro c x ts i fs ps σ v r h
      rw [payload.eq_def] at h
      simp only [Bind.bind, Except.bind, pure, Except.pure] at h
      split at h <;> try contradiction
      split at h <;> try contradiction
      rename_i u eq
      cases h
      exact fields _ _ _ _ _ _ eq

theorem bindingCaller {n bound x p t σ} {r : PRes Φ}
    (h : matchBinding n cx bound x p t σ = .ok r) : caller r.cx = caller cx := by
  simp only [matchBinding, Bind.bind, Except.bind, pure, Except.pure] at h
  split at h <;> cases h <;> rfl

/-- An edge to a suffix with fuel j. Pattern moves use the actual
scrutinee, pattern fuel, ordered bindings and resulting context. -/
inductive Move (Γ : TyEnv) (c : Cx) (j : Nat) (m : St) : Bool → SStmt → Nat → TyEnv → Cx → Prop where
  | guard {e s} : Move Γ c j m true (.require e s) 1 Γ c
  | name {x path pat ann e s σ step}
      (ordinary : step = true → ¬ Draw (.mk (.path ⟨[x],path⟩) pat) e)
      (value : step = true → calledAction c e = none)
      (scope : Scope m (Γ.extend (c.name x.text) σ) (c.bind x.text)) :
      Move Γ c j m step (.let_ (.mk (.path ⟨[x],path⟩) pat) ann e s) (if step then 2 else 1)
        (Γ.extend (c.name x.text) σ) (c.bind x.text)
  | pattern {step p ann e s σ Φ t} {r : PRes Φ}
      (shape : ¬ Simple p) (ordinary : step = true → calledAction c e = none)
      (read : c.checkTy e.sp = .ok t) (layout : Front.lay c.st Front.layDepth t = some σ)
      (matched : matchBinding (if step then j+1 else j+2) c.deeper false (c.temp "l") p t σ = .ok r)
      (total : r.isTrue = true) :
      Move Γ c j m step (.let_ p ann e s) 2 (letEnv r.lets (Γ.extend (c.temp "l") σ)) r.cx
  | bound {p ann e s σ Δ Φ t key recv args f home params} {r : PRes Φ}
      (plain : ¬ Draw p e) (called : calledAction c e = some (key,recv,args))
      (signature : actionOf c key = .ok (f,home,params,t)) (layout : c.lay t = .ok σ)
      (matched : matchBinding (j+1) c.deeper true (c.temp "l") p t σ = .ok r)
      (total : r.isTrue = true) (ext : Preserves c Γ Δ) :
      Move Γ c j m true (.let_ p ann e s) 2 (letEnv r.lets (Δ.extend (c.temp "l") σ)) r.cx
  | matching {p e s σ Φ t} {r : PRes Φ}
      (read : c.checkTy e.sp = .ok t) (layout : Front.lay c.st Front.layDepth t = some σ)
      (matched : matchPat (j+1) c.deeper p t σ (fun _ => varAt (c.temp "l") σ) = .ok r) :
      Move Γ c j m true (.requireLet p e s) 1 (letEnv r.lets (Γ.extend (c.temp "l") σ)) r.cx
  | choice {x path pat ann e s σ Δ}
      (draw : Draw (.mk (.path ⟨[x],path⟩) pat) e) (ext : Preserves c Γ Δ)
      (scope : Scope m (Δ.extend (c.name x.text) σ) (c.bind x.text)) :
      Move Γ c j m true (.let_ (.mk (.path ⟨[x],path⟩) pat) ann e s) 1
        (Δ.extend (c.name x.text) σ) (c.bind x.text)

theorem moveCaller {j m step stmt cost Δ c} (move : Move Γ cx j m step stmt cost Δ c) :
    caller c = caller cx := by
  cases move with
  | pattern _ _ _ _ matched _ | bound _ _ _ _ matched _ _ =>
    exact bindingCaller (cx := cx.deeper) matched
  | matching _ _ matched =>
    exact (patternCaller _ _).1 cx.deeper _ _ _ _ _ matched
  | guard | name | choice => rfl

inductive StmtPath (rs : BodyLimits.RequestRoots st) (tail : SExpr) :
    Bool → Nat → St → List SStmt → Nat → TyEnv → Cx → Prop where
  | root {step r b c xs sp Γ} (entry : Entry rs step r b c)
      (body : r.fn.body = .mk xs tail sp) :
      StmtPath rs tail step (checkDepth-1) b xs (if step then 999 else 998) Γ c
  | suffix {step d b m stmt rest j cost Γ c Δ c'}
      (parent : StmtPath rs tail step d b (stmt :: rest) (j+cost) Γ c)
      (head : (if step then Check.stepStmtAt d stmt else binding d stmt).run b = .ok ((),m))
      (move : Move Γ c j m step stmt cost Δ c') :
      StmtPath rs tail step d m rest j Δ c'

/-- The recording context survives a guard. Only a binder changes its scope. -/
structure Frame (b : St) (Γ : TyEnv) (c : Cx) : Prop where
  unit : b.cur = c.unit
  owner : b.within = some c.key
  active : c.active = [c.key]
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

/-- The outer block returns to the top handler. Bound calls install a
temporary handler and resume this one after binding their result. -/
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

/-- The induction, rather than a child hypothesis, constructs the reached
suffix from the checked head, the remainder of the run and the move. -/
structure Post (st m : St) (Δ : TyEnv) (c : Cx) : Prop where
  finalState : c.st = st
  frame : Frame m Δ c

theorem valueSuffix {b m : St} {stmt : SStmt} {j cost : Nat} {Δ c τ}
    (h : ValueReached rs d want b (stmt :: ss) tail v after (j+cost) Γ cx τ)
    (head : (binding d stmt).run b = .ok ((),m))
    (next : (values d want ss tail).run m = .ok (v,after))
    (move : Move Γ cx j m false stmt cost Δ c)
    (post : Post st m Δ c) (budget : ss.length < j) :
    ValueReached rs d want m ss tail v after j Δ c τ :=
  ⟨⟨h.site.checked,h.site.scan,.suffix h.site.path head move,post.finalState,post.frame,budget⟩,
    next,h.expected,h.result,h.destination⟩

theorem actionSuffix {b m : St} {stmt : SStmt} {j cost : Nat} {Δ c}
    (h : ActionReached rs d state b (stmt :: ss) tail after (j+cost) Γ cx alg out)
    (head : (Check.stepStmtAt d stmt).run b = .ok ((),m))
    (next : (steps d state ss tail).run m = .ok ((),after))
    (move : Move Γ cx j m true stmt cost Δ c)
    (post : Post st m Δ c) (budget : ss.length < j) :
    ActionReached rs d state m ss tail after j Δ c alg out :=
  ⟨⟨h.site.checked,h.site.scan,.suffix h.site.path head move,post.finalState,post.frame,budget⟩,
    next,h.expected,h.continuation⟩

/-- Regression for the single annotated binding in the review. -/
theorem annotatedTail {b m : St} {x : Ident} {path pat te e s j σ τ}
    (h : ValueReached rs d want b
      [.let_ (.mk (.path ⟨[x],path⟩) pat) (some te) e s] tail v after (j+1) Γ cx τ)
    (head : (binding d (.let_ (.mk (.path ⟨[x],path⟩) pat) (some te) e s)).run b = .ok ((),m))
    (next : (values d want [] tail).run m = .ok (v,after))
    (frame : Frame m (Γ.extend (cx.name x.text) σ) (cx.bind x.text)) :
    ValueReached rs d want m [] tail v after j (Γ.extend (cx.name x.text) σ) (cx.bind x.text) τ :=
  valueSuffix h head next
    (.name (by intro bad; contradiction) (by intro bad; contradiction) frame.scope)
    ⟨h.site.finalState,frame⟩ (Nat.lt_of_succ_lt_succ h.site.budget)

abbrev Ann := Option _root_.Surface.TypeExpr

/-- Factor the actual annotation, value and pattern checks in order. -/
structure Rhs (d : Nat) (b m : St) (p : Pattern) (ann : Ann) (e : SExpr)
    (w : Option Check.Ty) (t : Check.Ty) : Prop where
  checked : ∃ u a z, (ann.mapM (Check.tyAt d)).run b = .ok (w,u) ∧
    (Check.exprAt d e w).run u = .ok (a,z) ∧ a.ty = t ∧
    (Check.letPatternAt d p a.ty a.plain).run z = .ok ((),m)

theorem rhsRun {p ann e} (h : (binding d (.let_ p ann e sp)).run before = .ok ((),after)) :
    ∃ w t, Rhs d before after p ann e w t := by
  rw [binding,StateT.run_bind] at h
  cases ha : (ann.mapM (Check.tyAt d)).run before with
  | error err => rw [ha] at h; contradiction
  | ok pair =>
    obtain ⟨w,u⟩ := pair
    rw [ha,bindOk,StateT.run_bind] at h
    cases hv : (Check.exprAt d e w).run u with
    | error err => rw [hv] at h; contradiction
    | ok pair =>
      obtain ⟨a,z⟩ := pair
      rw [hv,bindOk] at h
      exact ⟨w,a.ty,⟨u,a,z,ha,hv,rfl,h⟩⟩

/-- The child at an annotation uses the checked destination. Lookup of
that destination is a separate obligation, including the Self case. -/
def Replay (c : Cx) (ann : Ann) (e : SExpr) (w : Option Check.Ty) : Prop :=
  (ann.mapM fun te => c.letAnnotation te e.sp) = .ok w

/-- The recorded RHS may precede expectedV coercion. A lookup law
preserves the layout without equating raw and effective source types. -/
def PatternRead (c : Cx) (e : SExpr) (t : Check.Ty) : Prop :=
  ∃ raw, c.checkTy e.sp = .ok raw ∧
    Front.lay c.st Front.layDepth raw = Front.lay c.st Front.layDepth t

structure ValueReads (c : Cx) (p : Pattern) (ann : Ann) (e tail : SExpr)
    (w : Option Check.Ty) (t : Check.Ty) (τ : Ty) : Prop where
  annotation : Replay c ann e w
  pattern : ¬ Simple p → PatternRead c e t ∧ c.tyAt tail.sp = .ok τ

/-- RHS and pattern child hypotheses never mention a suffix translation. -/
def RhsTerm (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (k : Nat) (e : SExpr)
    (σ : Ty) : Option Check.Ty → Prop
  | none => ∃ t, tr k Φ Γ c e = .ok ⟨σ,t⟩
  | some w =>
    if natNested w then c.lay w = .ok σ ∧ ∃ t, trDest k Φ Γ c w σ e = .ok t
    else if w == .nat then σ = .int ∧ ∃ t, trDest k Φ Γ c w .int e = .ok t
    else ∃ t, tr k Φ Γ c e = .ok ⟨σ,t⟩

structure LetChild (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (n : Nat)
    (e : SExpr) (w : Option Check.Ty) (t : Check.Ty) (σ : Ty) : Prop where
  layout : Front.lay c.st Front.layDepth t = some σ
  expr : ∃ k, n = k+1 ∧ RhsTerm Φ Γ c k e σ w

theorem letTerm {ann e w t σ}
    (child : LetChild Φ Γ cx k e w t σ) (read : Replay cx ann e w) :
    ∃ u, trLetValue k Φ Γ cx ann e = .ok ⟨σ,u⟩ := by
  obtain ⟨j,rfl,rhs⟩ := child.expr
  unfold Replay at read
  rw [trLetValue.eq_def]
  cases ann with
  | none =>
    change Except.ok (ε := String) none = .ok w at read
    cases read
    exact rhs
  | some te =>
    simp only [Option.mapM_some] at read
    cases eq : cx.letAnnotation te e.sp with
    | error error => rw [eq] at read; contradiction
    | ok a =>
      rw [eq] at read
      change Except.ok (ε := String) (some a) = .ok w at read
      cases read
      simp only [RhsTerm] at rhs
      by_cases nested : natNested a = true
      · rw [ite_eq_left nested] at rhs
        obtain ⟨layout,u,done⟩ := rhs
        simp only [eq,Bind.bind,Except.bind,nested,↓reduceIte,layout,done]
        exact ⟨_,rfl⟩
      · rw [ite_eq_right nested] at rhs
        cases nat : a == .nat with
        | true =>
          rw [ite_eq_left nat] at rhs
          obtain ⟨rfl,u,done⟩ := rhs
          simp only [eq,Bind.bind,Except.bind,nested,↓reduceIte,natDest,nat,pure,Except.pure,
            Bool.not_true,Bool.false_eq_true,done]
          exact ⟨_,rfl⟩
        | false =>
          rw [ite_eq_right (by rw [nat]; decide)] at rhs
          obtain ⟨u,done⟩ := rhs
          simp only [eq,Bind.bind,Except.bind,nested,↓reduceIte,natDest,nat,pure,Except.pure,
            Bool.not_false,done]
          exact ⟨_,rfl⟩

structure PatternChild (Φ : FnTyEnv) (c : Cx) (n : Nat) (p : Pattern)
    (t : Check.Ty) (σ : Ty) (r : PRes Φ) (bound : Bool := false) : Prop where
  matched : matchBinding n c.deeper bound (c.temp "l") p t σ = .ok r
  total : r.isTrue = true

theorem valuePattern {p ann e s t σ τ} {r : PRes Φ} {u : Tm Φ Γ σ}
    (complex : ¬ Simple p)
    (read : cx.checkTy e.sp = .ok t)
    (rhs : trLetValue (k+1) Φ Γ cx ann e = .ok ⟨σ,u⟩)
    (pat : PatternChild Φ cx (k+1) p t σ r)
    (ty : cx.tyAt tail.sp = .ok τ)
    (ready : Ready r.lets (Γ.extend (cx.temp "l") σ))
    (child : ∃ v, trBlock k Φ (letEnv r.lets (Γ.extend (cx.temp "l") σ)) r.cx ss tail =
      .ok ⟨τ,v⟩) :
    ∃ v, trBlock (k+2) Φ Γ cx (.let_ p ann e s :: ss) tail = .ok ⟨τ,v⟩ := by
  obtain ⟨v,done⟩ := child
  obtain ⟨a,wrapped⟩ := wrapValue (body := fun Δ => trBlockAt (k+1) Φ Δ r.cx τ ss tail)
    ready (by
      rw [trBlockAt.eq_def]
      simp only [done]
      exact ⟨v,by simp [Bind.bind,Except.bind,STm.at,Tm.at?,Tm.cast,pure,Except.pure]⟩)
  rw [trBlock.eq_def]
  simp only
  split <;> rename_i heq <;> cases heq
  · exact False.elim (complex ⟨_,_,_,rfl⟩)
  · simp only [read,rhs,Bind.bind,Except.bind,pat.matched,pat.total,Bool.not_true,
      Bool.false_eq_true,↓reduceIte,ty,wrapped,pure,Except.pure]
    exact ⟨_,rfl⟩
  · rename_i impossible
    exact False.elim (impossible p ann e s rfl)

theorem valueInduction (selected : BodyLimits.roots st = .ok rs)
    (run : (values d want ss tail).run before = .ok (v,after))
    (τ : Ty)
    (tailIH : ∀ b n Δ c, ValueReached rs d want b [] tail v after n Δ c τ →
      (Check.exprAt d tail want).run b = .ok (v,after) →
      ∃ t, tr n Φ Δ c tail = .ok ⟨τ,t⟩)
    (reads : ∀ b m p ann e s rest n Δ c w t,
      ValueReached rs d want b (.let_ p ann e s :: rest) tail v after n Δ c τ →
      Rhs d b m p ann e w t → ValueReads c p ann e tail w t τ)
    (rhsIH : ∀ b m p ann e s rest n Δ c w t,
      ValueReached rs d want b (.let_ p ann e s :: rest) tail v after n Δ c τ →
      Rhs d b m p ann e w t →
      ∃ σ, LetChild Φ Δ c n e w t σ ∧
        (∀ x path pat, p = .mk (.path ⟨[x],path⟩) pat →
          Frame m (Δ.extend (c.name x.text) σ) (c.bind x.text)) ∧
        (¬ Simple p → ∀ raw, c.checkTy e.sp = .ok raw →
          ∃ j r, n = j+2 ∧ rest.length < j ∧ PatternChild Φ c n p raw σ r ∧
          Ready r.lets (Δ.extend (c.temp "l") σ) ∧
          Post st m (letEnv r.lets (Δ.extend (c.temp "l") σ)) r.cx)) :
    ∀ n Δ c, ValueReached rs d want before ss tail v after n Δ c τ →
      ∃ t, trBlock (n+1) Φ Δ c ss tail = .ok ⟨τ,t⟩ := by
  refine valuesInduction selected run (fun b xs => ∀ n Δ c,
    ValueReached rs d want b xs tail v after n Δ c τ →
    ∃ t, trBlock (n+1) Φ Δ c xs tail = .ok ⟨τ,t⟩) ?_ ?_
  · intro b checked n Δ c h
    obtain ⟨t,done⟩ := tailIH b n Δ c h checked
    exact ⟨t,valueNil done⟩
  · intro b m p ann e s rest head next spans ih n Δ c h
    obtain ⟨w,t,check⟩ := rhsRun head
    have lookup := reads b m p ann e s rest n Δ c w t h check
    obtain ⟨σ,child,name,pattern⟩ := rhsIH b m p ann e s rest n Δ c w t h check
    obtain ⟨u,rhs⟩ := letTerm child lookup.annotation
    by_cases simple : Simple p
    · obtain ⟨x,path,pat,rfl⟩ := simple
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero
        (Nat.ne_of_gt (Nat.zero_lt_of_lt h.site.budget))
      obtain ⟨r,done⟩ := ih j _ _ (valueSuffix h head next
        (.name (by intro bad; contradiction) (by intro bad; contradiction) (name x path pat rfl).scope)
        ⟨h.site.finalState,name x path pat rfl⟩ (Nat.lt_of_succ_lt_succ h.site.budget))
      exact ⟨_,valueName path pat s rhs done⟩
    · obtain ⟨⟨raw,read,lay⟩,ty⟩ := lookup.pattern simple
      obtain ⟨j,r,rfl,budget,pat,ready,post⟩ := pattern simple raw read
      have suffix := valueSuffix h head next
        (.pattern simple (by intro bad; contradiction) read (lay.trans child.layout)
          pat.matched pat.total) post budget
      exact valuePattern simple read rhs pat ty ready (ih j _ _ suffix)

theorem ordinary {p ann e s} (plain : ¬ Draw p e) :
    trBlockA (k+1) Φ Γ cx F alg out (.let_ p ann e s :: ss) tail =
      trLet k Φ Γ cx F alg out (.let_ p ann e s :: ss) tail := by
  rw [trBlockA.eq_def]
  simp only
  split <;> rename_i heq <;> cases heq
  · split
    · rename_i yes
      exact False.elim (plain ⟨⟨_,_,_,rfl⟩,_,_,_,_,_,_,rfl,
        eq_of_beq yes⟩)
    · rfl
  · split
    · rename_i yes
      exact False.elim (plain ⟨⟨_,_,_,rfl⟩,_,_,_,_,_,_,rfl,eq_of_beq yes⟩)
    · rfl
  · rfl

theorem stepName {x : Ident} {path pat ann e s σ} {u : Tm Φ Γ σ}
    (plain : ¬ Draw (.mk (.path ⟨[x],path⟩) pat) e)
    (negative : calledAction cx e = none)
    (rhs : trLetValue k Φ Γ cx ann e = .ok ⟨σ,u⟩)
    (child : ∃ a, trBlockA k Φ (Γ.extend (cx.name x.text) σ) (cx.bind x.text)
      F alg out ss tail = .ok a) :
    ∃ a, trBlockA (k+2) Φ Γ cx F alg out
      (.let_ (.mk (.path ⟨[x],path⟩) pat) ann e s :: ss) tail = .ok a := by
  obtain ⟨a,done⟩ := child
  rw [ordinary plain,trLet.eq_def]
  simp only [negative,Bind.bind,Except.bind,rhs,done]
  exact ⟨_,rfl⟩

theorem stepPattern {p ann e s t σ} {r : PRes Φ} {u : Tm Φ Γ σ}
    (complex : ¬ Simple p) (negative : calledAction cx e = none)
    (read : cx.checkTy e.sp = .ok t)
    (rhs : trLetValue k Φ Γ cx ann e = .ok ⟨σ,u⟩)
    (pat : PatternChild Φ cx k p t σ r)
    (ready : Ready r.lets (Γ.extend (cx.temp "l") σ))
    (child : ∃ a, trBlockA k Φ (letEnv r.lets (Γ.extend (cx.temp "l") σ)) r.cx
      F alg out ss tail = .ok a) :
    ∃ a, trBlockA (k+2) Φ Γ cx F alg out (.let_ p ann e s :: ss) tail = .ok a := by
  obtain ⟨a,wrapped⟩ := wrapAction (alg := alg)
    (body := fun Δ => trBlockA k Φ Δ r.cx F alg out ss tail) ready child
  rw [ordinary (fun h => complex h.1),trLet.eq_def]
  simp only [negative,Bind.bind,Except.bind,rhs]
  split
  · exact False.elim (complex ⟨_,_,_,rfl⟩)
  · simp only [read,pat.matched,pat.total,Bool.not_true,
      Bool.false_eq_true,↓reduceIte,wrapped,pure,Except.pure]
    exact ⟨_,rfl⟩

theorem stepMatch {p e s t σ} {r : PRes Φ} {u : Tm Φ Γ σ}
    (read : cx.checkTy e.sp = .ok t)
    (rhs : tr k Φ Γ cx e = .ok ⟨σ,u⟩)
    (pat : matchPat k cx.deeper p t σ (fun _ => varAt (cx.temp "l") σ) = .ok r)
    (test : ∃ t, r.cond (Γ.extend (cx.temp "l") σ) = .ok t)
    (ready : Ready r.lets (Γ.extend (cx.temp "l") σ))
    (child : ∃ a, trBlockA k Φ (letEnv r.lets (Γ.extend (cx.temp "l") σ)) r.cx
      F alg out ss tail = .ok a) :
    ∃ a, trBlockA (k+1) Φ Γ cx F alg out (.requireLet p e s :: ss) tail = .ok a := by
  obtain ⟨t,cond⟩ := test
  obtain ⟨a,wrapped⟩ := wrapAction (alg := alg)
    (body := fun Δ => trBlockA k Φ Δ r.cx F alg out ss tail) ready child
  rw [trBlockA.eq_def]
  simp only [read,rhs,Bind.bind,Except.bind,pat,cond,wrapped]
  exact ⟨_,rfl⟩

/-- A called step receives the actual typed continuation. The caller
must establish it at every fresh extension, including temporary slots. -/
def InlineChild (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (k : Nat)
    (alg : Alg Φ F) (key : String) (recv : Option SExpr) (args : List SArg) (σ : Ty) : Prop :=
  ∀ ret : Out Φ F, (∀ Δ, Preserves c Γ Δ → ∀ t : Tm Φ Δ σ, ∃ a, ret.k Δ ⟨σ,t⟩ = .ok a) →
    ∃ a, inlineA k Φ Γ c F alg key recv args ret = .ok a

theorem stepBound {p ann e s key recv args f home params t σ} {r : PRes Φ}
    (plain : ¬ Draw p e) (called : calledAction cx e = some (key,recv,args))
    (annotation : cx.annNoNat ann = .ok ())
    (signature : actionOf cx key = .ok (f,home,params,t))
    (regular : cx.st.fxOps.lookup key = none) (layout : cx.lay t = .ok σ)
    (pat : PatternChild Φ cx k p t σ r true)
    (invoke : InlineChild Φ Γ cx k alg key recv args σ)
    (resume : ∀ Δ, Preserves cx Γ Δ → Ready r.lets (Δ.extend (cx.temp "l") σ) ∧
      ∃ a, trBlockA k Φ (letEnv r.lets (Δ.extend (cx.temp "l") σ)) r.cx
        F alg out ss tail = .ok a) :
    ∃ a, trBlockA (k+2) Φ Γ cx F alg out (.let_ p ann e s :: ss) tail = .ok a := by
  rw [ordinary plain,trLet.eq_def]
  simp only [called,annotation,signature,layout,pat.matched,pat.total,regular,
    Bind.bind,Except.bind,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  apply invoke
  intro Δ ext t
  obtain ⟨ready,child⟩ := resume Δ ext
  obtain ⟨a,wrapped⟩ := wrapAction (alg := alg)
    (body := fun Δ => trBlockA k Φ Δ r.cx F alg out ss tail) ready child
  simp only [STm.at,Tm.at?,↓reduceDIte,wrapped,pure,Except.pure]
  exact ⟨_,rfl⟩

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

def Maps (e : SExpr) (d r : SExpr) : Prop :=
  ∃ pos path fn a b sp, e = .mk (.call (.mk (.path ⟨[⟨"maps",pos⟩],path⟩) fn)
    [.mk a d,.mk b r]) sp

/-- Closed picks can introduce temporaries before binding the map.
Symbolic maps call the same continuation without those temporaries. -/
def MapsChild (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (k : Nat)
    (alg : Alg Φ F) (x : String) (d r : SExpr) (σ : Ty) : Prop :=
  ∀ body : (Δ : TyEnv) → Cx → E (F Δ),
    (∀ Δ, Preserves c Γ Δ → ∃ a, body (Δ.extend (c.name x) σ) (c.bind x) = .ok a) →
    ∃ a, trOneOfMaps k Φ Γ c F alg x d r body = .ok a

theorem stepDraw {x one : Ident} {path pat ann e s pos fn a sp σ}
    (name : one.text = "one_of") (annotation : cx.annNoNat ann = .ok ())
    (set : (¬ ∃ d r, Maps e d r) → ∃ u, tr k Φ Γ cx e = .ok ⟨.set σ,u⟩)
    (maps : ∀ d r, Maps e d r → MapsChild Φ Γ cx k alg x.text d r σ)
    (resume : ∀ Δ, Preserves cx Γ Δ → ∃ b, trBlockA k Φ
      (Δ.extend (cx.name x.text) σ) (cx.bind x.text) F alg out ss tail = .ok b) :
    ∃ b, trBlockA (k+1) Φ Γ cx F alg out
      (.let_ (.mk (.path ⟨[x],path⟩) pat) ann
        (.mk (.call (.mk (.path ⟨[one],pos⟩) fn) [.mk a e]) sp) s :: ss) tail = .ok b := by
  rw [trBlockA.eq_def]
  simp only
  split <;> rename_i heq <;> cases heq
  · simp only [name,beq_self_eq_true,↓reduceIte,annotation,Bind.bind,Except.bind]
    exact maps _ _ ⟨_,_,_,_,_,_,rfl⟩ _ resume
  · rename_i notMaps
    obtain ⟨u,term⟩ := set (by
      rintro ⟨d,r,i,j,l,m,n,o,rfl⟩
      apply notMaps <;> first | rfl | assumption)
    obtain ⟨b,done⟩ := resume Γ (fun _ _ => rfl)
    simp only [name,beq_self_eq_true,↓reduceIte,annotation,Bind.bind,Except.bind,term,
      setElem,STm.at,Tm.at?,↓reduceDIte,pure,Except.pure,done]
    exact ⟨_,rfl⟩
  · rename_i impossible
    apply False.elim
    apply impossible <;> rfl

/-- Probe the action only after resolving the annotation. The negative
probe may itself have checked a receiver, so retain its post-state. -/
def Probe (d : Nat) (b : St) (ann : Ann) (e : SExpr)
    (w : Option Check.Ty) (call : Option Check.ActionCall) (z : St) : Prop :=
  ∃ u, (ann.mapM (Check.tyAt d)).run b = .ok (w,u) ∧
    (Check.actionCallAt d e).run u = .ok (call,z)

def StepRhs (d : Nat) (b m : St) (p : Pattern) (ann : Ann) (e : SExpr)
    (w : Option Check.Ty) (t : Check.Ty) : Prop :=
  ∃ z a u, Probe d b ann e w none z ∧
    (Check.exprAt d e w).run z = .ok (a,u) ∧ a.ty = t ∧
    (Check.letPatternAt d p a.ty a.plain).run u = .ok ((),m)

/-- Open read equations at the reached occurrence. No field asks for a
translated child, a suffix or the result of the enclosing statement. -/
structure StepReads (d : Nat) (b m : St) (c : Cx) (p : Pattern) (ann : Ann) (e : SExpr) : Prop where
  draw : Draw p e → c.annNoNat ann = .ok ()
  value : ¬ Draw p e → ∀ w t, StepRhs d b m p ann e w t →
    calledAction c e = none ∧ Replay c ann e w ∧ (¬ Simple p → PatternRead c e t)
  bound : ¬ Draw p e → ∀ w call z, Probe d b ann e w (some call) z →
    c.annNoNat ann = .ok () ∧ c.st.fxOps.lookup call.key = none ∧
    ∃ recv args f home, calledAction c e = some (call.key,recv,args) ∧
      actionOf c call.key = .ok (f,home,call.params,call.state)

/-- Separate the checker children from the equations needed to read
them back. In particular the call and map hypotheses quantify over their
continuations. Neither owns the remainder of the caller's statement list. -/
inductive StepChild (st : St) (d : Nat) (b m : St) (Γ : TyEnv) (c : Cx)
    (alg : Alg Φ F) (ann : Ann) (rest : List SStmt) : Pattern → SExpr → Nat → Prop where
  | value {p e w t j σ}
      (plain : ¬ Draw p e) (source : StepRhs d b m p ann e w t)
      (room : rest.length < j)
      (rhs : LetChild Φ Γ c (j+1) e w t σ)
      (name : ∀ x path pat, p = .mk (.path ⟨[x],path⟩) pat →
        Frame m (Γ.extend (c.name x.text) σ) (c.bind x.text))
      (pattern : ¬ Simple p → ∀ raw, c.checkTy e.sp = .ok raw →
        ∃ r, PatternChild Φ c (j+1) p raw σ r ∧
        Ready r.lets (Γ.extend (c.temp "l") σ) ∧
        Post st m (letEnv r.lets (Γ.extend (c.temp "l") σ)) r.cx) :
      StepChild st d b m Γ c alg ann rest p e (j+2)
  | bound {p e w call z j σ r}
      (plain : ¬ Draw p e) (source : Probe d b ann e w (some call) z)
      (room : rest.length < j) (layout : c.lay call.state = .ok σ)
      (pattern : PatternChild Φ c (j+1) p call.state σ r true)
      (invoke : ∀ recv args, calledAction c e = some (call.key,recv,args) →
        InlineChild Φ Γ c (j+1) alg call.key recv args σ)
      (post : ∀ Δ, Preserves c Γ Δ → Ready r.lets (Δ.extend (c.temp "l") σ) ∧
        Post st m (letEnv r.lets (Δ.extend (c.temp "l") σ)) r.cx) :
      StepChild st d b m Γ c alg ann rest p e (j+2)
  | draw {x one : Ident} {path pat pos fn a arg sp j σ t}
      (name : one.text = "one_of")
      (source : ∃ w z v u, (ann.mapM (Check.tyAt d)).run b = .ok (w,z) ∧
        (Check.exprAt d arg (w.map Check.Ty.set)).run z = .ok (v,u) ∧ v.ty = .set t ∧
        (Check.bind x.text t).run u = .ok ((),m))
      (layout : Front.lay st Front.layDepth t = some σ)
      (set : (¬ ∃ keys vals, Maps arg keys vals) → ∃ u, tr (j+1) Φ Γ c arg = .ok ⟨.set σ,u⟩)
      (maps : ∀ keys vals, Maps arg keys vals → MapsChild Φ Γ c (j+1) alg x.text keys vals σ)
      (post : ∀ Δ, Preserves c Γ Δ → Frame m (Δ.extend (c.name x.text) σ) (c.bind x.text)) :
      StepChild st d b m Γ c alg ann rest (.mk (.path ⟨[x],path⟩) pat)
        (.mk (.call (.mk (.path ⟨[one],pos⟩) fn) [.mk a arg]) sp) (j+1)

theorem actionInduction (selected : BodyLimits.roots st = .ok rs)
    (run : (steps (d+1) state ss tail).run before = .ok ((),after))
    (tailIH : ∀ b n Δ c, ActionReached rs (d+1) state b [] tail after n Δ c alg out →
      (Check.stepAt (d+1) tail state).run b = .ok ((),after) →
      ∃ a, trA n Φ Δ c F alg out tail = .ok a)
    (reads : ∀ b m p ann e s rest n Δ c,
      ActionReached rs (d+1) state b (.let_ p ann e s :: rest) tail after n Δ c alg out →
      (Check.stepStmtAt (d+1) (.let_ p ann e s)).run b = .ok ((),m) →
      StepReads d b m c p ann e)
    (letIH : ∀ b m p ann e s rest n Δ c,
      ActionReached rs (d+1) state b (.let_ p ann e s :: rest) tail after n Δ c alg out →
      (Check.stepStmtAt (d+1) (.let_ p ann e s)).run b = .ok ((),m) →
      StepChild st d b m Δ c alg ann rest p e n)
    (guardIH : ∀ b m e s rest n Δ c w,
      ActionReached rs (d+1) state b (.require e s :: rest) tail after n Δ c alg out →
      (Check.exprAt d e (some .bool)).run b = .ok (w,m) →
      w.ty = .bool ∧ Frame m Δ c ∧ ∃ t, trAt n Φ Δ c .bool e = .ok t)
    (matchRead : ∀ b p e s rest n Δ c w u,
      ActionReached rs (d+1) state b (.requireLet p e s :: rest) tail after n Δ c alg out →
      (Check.exprAt d e none).run b = .ok (w,u) → c.checkTy e.sp = .ok w.ty)
    (matchIH : ∀ b m p e s rest n Δ c,
      ActionReached rs (d+1) state b (.requireLet p e s :: rest) tail after n Δ c alg out →
      (Check.stepStmtAt (d+1) (.requireLet p e s)).run b = .ok ((),m) →
      ∃ w u σ t, ∃ r : PRes Φ, (Check.exprAt d e none).run b = .ok (w,u) ∧
        Front.lay st Front.layDepth w.ty = some σ ∧ tr n Φ Δ c e = .ok ⟨σ,t⟩ ∧
        matchPat n c.deeper p w.ty σ (fun _ => varAt (c.temp "l") σ) = .ok r ∧
        (∃ test, r.cond (Δ.extend (c.temp "l") σ) = .ok test) ∧
        Ready r.lets (Δ.extend (c.temp "l") σ) ∧
        Post st m (letEnv r.lets (Δ.extend (c.temp "l") σ)) r.cx) :
    ∀ n Δ c, ActionReached rs (d+1) state before ss tail after n Δ c alg out →
      ∃ a, trBlockA (n+1) Φ Δ c F alg out ss tail = .ok a := by
  refine stepsInduction selected run (fun b xs => ∀ n Δ c,
    ActionReached rs (d+1) state b xs tail after n Δ c alg out →
    ∃ a, trBlockA (n+1) Φ Δ c F alg out xs tail = .ok a) ?_ ?_ ?_ ?_
  · intro b checked n Δ c h
    obtain ⟨a,done⟩ := tailIH b n Δ c h checked
    exact ⟨a,actionNil done⟩
  · intro b m p ann e s rest head next spans ih n Δ c h
    have lookup := reads b m p ann e s rest n Δ c h head
    cases letIH b m p ann e s rest n Δ c h head with
    | @value p e w t j σ plain source room child name pattern =>
      obtain ⟨negative,replay,read⟩ := lookup.value plain w t source
      obtain ⟨u,rhs⟩ := letTerm child replay
      by_cases simple : Simple p
      · obtain ⟨x,path,pat,rfl⟩ := simple
        have suffix := actionSuffix h head next
          (.name (σ := σ) (fun _ => plain) (fun _ => negative) (name x path pat rfl).scope)
          ⟨h.site.finalState,name x path pat rfl⟩ room
        exact stepName plain negative rhs (ih j _ _ suffix)
      · obtain ⟨raw,recorded,lay⟩ := read simple
        obtain ⟨r,pat,ready,post⟩ := pattern simple raw recorded
        have suffix := actionSuffix h head next
          (.pattern simple (fun _ => negative) recorded (lay.trans child.layout)
            pat.matched pat.total) post room
        exact stepPattern simple negative recorded rhs pat ready (ih j _ _ suffix)
    | @bound p e w call z j σ r plain source room layout pat invoke post =>
      obtain ⟨annOk,regular,recv,args,f,home,called,sig⟩ := lookup.bound plain w call z source
      apply stepBound plain called annOk sig regular layout pat (invoke recv args called)
      intro Θ ext
      obtain ⟨ready,frame⟩ := post Θ ext
      have suffix := actionSuffix h head next
        (.bound plain called sig layout pat.matched pat.total ext) frame room
      exact ⟨ready,ih j _ _ suffix⟩
    | @draw x one path pat pos fn a arg sp j σ t name source layout set maps post =>
      have annOk := lookup.draw ⟨⟨_,_,_,rfl⟩,_,_,_,_,_,_,rfl,name⟩
      apply stepDraw name annOk set maps
      intro Θ ext
      have suffix := actionSuffix h head next
        (.choice (σ := σ) ⟨⟨_,_,_,rfl⟩,_,_,_,_,_,_,rfl,name⟩ ext (post Θ ext).scope)
        ⟨h.site.finalState,post Θ ext⟩ (Nat.lt_of_succ_lt_succ h.site.budget)
      exact ih j _ _ suffix
  · intro b m e s rest head next ih n Δ c h
    obtain ⟨w,read⟩ := guardRun head
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.ne_of_gt (Nat.zero_lt_of_lt h.site.budget))
    obtain ⟨ty,frame,t,test⟩ := guardIH b m e s rest (j+1) Δ c w h read
    have suffix := actionSuffix h head next .guard
      ⟨h.site.finalState,frame⟩ (Nat.lt_of_succ_lt_succ h.site.budget)
    obtain ⟨a,done⟩ := ih j Δ c suffix
    exact ⟨_,guardCons s test done⟩
  · intro b m p e s rest head next spans ih n Δ c h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.ne_of_gt (Nat.zero_lt_of_lt h.site.budget))
    obtain ⟨w,u,σ,t,r,checked,layout,rhs,pat,test,ready,post⟩ :=
      matchIH b m p e s rest (j+1) Δ c h head
    have read := matchRead b p e s rest (j+1) Δ c w u h checked
    have suffix := actionSuffix h head next
      (.matching read (by rw [h.site.finalState]; exact layout) pat) post
      (Nat.lt_of_succ_lt_succ h.site.budget)
    exact stepMatch read rhs pat test ready (ih j _ _ suffix)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
