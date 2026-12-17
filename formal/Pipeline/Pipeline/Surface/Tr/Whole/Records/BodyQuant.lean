import Pipeline.Surface.Tr.FragmentBlocks
import Pipeline.Surface.Tr.Whole.Records.BodyLimits
import Pipeline.Surface.Tr.Whole.Records.JointTrace

/-! F0019, #440. Induction inside a checked binder scope. Keep checker
depth, translator fuel and the joint trace's work allowance separate. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)

variable {Φ : FnTyEnv} {Γ : TyEnv} {cx : Cx} {k d : Nat}
  {F : TyEnv → Type} {alg : Alg Φ F} {out : Out Φ F}
  {ss : List SStmt} {tail : SExpr} {bs : List SBinder}
  {st before after : St} {rs : BodyLimits.RequestRoots st}

/-- A domain in the pending queue has no single-visit certificate.
In particular a zero candidate here does not establish BodyFuel. -/
theorem domainInconclusive {w : Joint.Work} {b : SBinder} (site : w.part = .domain b) :
    Joint.problem st w = some (.inconclusive w.pos) ∧
      ∀ ws n xs, ¬ Joint.Visits st (w :: ws) n xs := by
  have hazard : Joint.singleVisit st w = false := by
    simp [Joint.singleVisit, site]
  exact ⟨by simp [Joint.problem, hazard], fun _ _ _ h => h.noUnsafe (.here hazard)⟩

/-- The cut is checked before entering the binder. -/
theorem binderBudget (sp : Span) (n : Nat) :
    BodyLimits.budget cx sp n "binder" = .ok () ↔ 0 < n := by
  cases n <;> simp [BodyLimits.budget, BodyLimits.stop, pure, Except.pure]

theorem boolDomain :
    typeDom (k+2) Φ Γ cx .bool =
      .ok ⟨.set .bool, setLit .bool [Tm.boolLit false, Tm.boolLit true]⟩ := by
  rw [typeDom.eq_def]
  change tyDom (k+1) Φ Γ cx .bool = _
  rw [tyDom.eq_def]
  rfl

theorem rangeValue {lo hi : SExpr} {l h : Tm Φ Γ .int} {sp : Span} (inclusive : Bool)
    (plain : cx.wantAtRec cx.unit sp = none)
    (low : trAt k Φ Γ cx .int lo = .ok l) (high : trAt k Φ Γ cx .int hi = .ok h) :
    tr (k+1) Φ Γ cx (.mk (.range lo hi inclusive) sp) =
      .ok ⟨.set .int, if inclusive then Tm.rangeSet l h else rangeExcl l h⟩ := by
  rw [tr, plain]
  simp only [low, high]
  rfl

theorem quantNil (all : Bool) {p : Tm Φ Γ .bool}
    (body : trBlockAt k Φ Γ cx .bool ss tail = .ok p) :
    trQuant (k+1) Φ Γ cx all [] ss tail = .ok p := by
  rw [trQuant.eq_def]
  exact body

theorem anyBlock {a : F Γ} (sp : Span)
    (body : trBlockA k Φ Γ cx F alg out ss tail = .ok a) :
    trAny (k+1) Φ Γ cx F alg out [] (.block (.mk ss tail sp)) = .ok a := by
  rw [trAny.eq_def]
  exact body

theorem anyEmpty :
    trAny (k+1) Φ Γ cx F alg out [] (.arms []) = .ok (alg.any []) := by
  rw [trAny.eq_def]
  rfl

theorem noUnion (τ : Ty) (x : SExpr) (f : Option SExpr) :
    trUnion (k+1) Φ Γ cx τ [] x f =
      .error "translator: a set comprehension without a binder" := by
  rw [trUnion.eq_def]
  rfl

theorem noQuantFuel (all : Bool) :
    trQuant 0 Φ Γ cx all bs ss tail = fuelErr := by rw [trQuant.eq_def]

theorem noAnyFuel (body : _root_.Surface.AnyBody) :
    trAny 0 Φ Γ cx F alg out bs body = fuelErr := by rw [trAny.eq_def]

theorem noPickFuel (x : String) (dom : TypedTLA.Expr) (kt vt : Ty)
    (r : SExpr) (is : List Nat) (rest : (Δ : TyEnv) → Cx → E (F Δ)) :
    trPicks 0 Φ Γ cx F alg x dom kt vt r is rest = fuelErr := by rw [trPicks.eq_def]

theorem emptySetElements (τ : Ty) :
    trListAt (k+1) Φ Γ cx τ [] = .ok [] := by
  rw [trListAt.eq_def] <;> rfl

theorem emptyMapEntries {kt vt : Ty} (m : Tm Φ Γ (.map kt vt)) :
    trEntries (k+1) Φ Γ cx kt vt [] m = .ok m := by
  rw [trEntries.eq_def] <;> rfl

/- The arm loop checks branches at the same depth. Only checker state
flows from one sibling to another. Each translation starts with k. -/
def branches (d : Nat) (state : Check.Ty) (xs : List SExpr) : Check.M Unit := do
  for e in xs do Check.stepBranchAt d e state

variable {state : Check.Ty} {xs : List SExpr} {sp : Span}

theorem armsRun :
    Check.stepAt (d+1) (.mk (.any bs (.arms xs)) sp) state = Check.scope (do
      let _ ← Check.bindersAt d bs false
      branches d state xs) := by
  rw [Check.stepAt]
  rfl

theorem anyBlockRun {b : SBlock} :
    Check.stepAt (d+1) (.mk (.any bs (.block b)) sp) state = Check.scope (do
      let _ ← Check.bindersAt d bs false
      Check.stepBlockAt d b state) := by
  rw [Check.stepAt]
  rfl

private theorem bindOk {α β : Type} {x : α} {f : α → Except Check.Diag β} :
    (Except.ok x >>= f) = f x := rfl

theorem branchesCons {e : SExpr}
    (run : (branches d state (e :: xs)).run before = .ok ((), after)) :
    ∃ mid, (Check.stepBranchAt d e state).run before = .ok ((), mid) ∧
      (branches d state xs).run mid = .ok ((), after) := by
  unfold branches at *
  cases h : (Check.stepBranchAt d e state).run before with
  | error err =>
    simp only [List.forIn_cons, StateT.run_bind, h] at run
    contradiction
  | ok pair =>
    obtain ⟨⟨⟩,mid⟩ := pair
    refine ⟨mid,rfl,?_⟩
    simp only [List.forIn_cons, StateT.run_bind, h, bindOk] at run
    exact run

/-- Preserve order and multiplicity, including repeated equal branches.
The mutual hypothesis applies to each actual checked child in its own
pre-state, with the same continuation and local budget. -/
theorem anyArms {rs' : BodyLimits.RequestRoots cx.st} (selected : BodyLimits.roots cx.st = .ok rs')
    (run : (branches d state xs).run before = .ok ((), after))
    (child : ∀ b m e, e ∈ xs →
      (Check.stepBranchAt d e state).run b = .ok ((), m) →
      BodyLimits.SpanInjective cx.st → BodyLimits.Declaration.Distinct cx.st →
      ∃ a, trA k Φ Γ cx F alg out e = .ok a) :
    ∃ as : List (F Γ), as.length = xs.length ∧
      trAny (k+1) Φ Γ cx F alg out [] (.arms xs) = .ok (alg.any as) := by
  have go (ys : List SExpr) (b : St) (sub : ∀ e ∈ ys, e ∈ xs)
      (ok : (branches d state ys).run b = .ok ((), after)) :
      ∃ as : List (F Γ), as.length = ys.length ∧
        ys.mapM (trA k Φ Γ cx F alg out) = .ok as := by
    induction ys generalizing b with
    | nil => exact ⟨[],rfl,rfl⟩
    | cons e es ih =>
      obtain ⟨mid,head,rest⟩ := branchesCons ok
      obtain ⟨a,ha⟩ := child b mid e (sub e (.head _)) head
        (BodyLimits.roots_spanInjective selected) (BodyLimits.roots_distinctDeclarations selected)
      obtain ⟨as,len,hs⟩ := ih mid (fun x hx => sub x (.tail _ hx)) rest
      refine ⟨a :: as, by simp [len], ?_⟩
      rw [List.mapM_cons,ha,hs]
      rfl
  obtain ⟨as,len,hs⟩ := go xs before (fun _ hx => hx) run
  refine ⟨as,len,?_⟩
  rw [trAny.eq_def]
  simp only [hs]
  rfl

/-- Capture the scoped checker state before the body, including all
binder writes. The surrounding lexical scope is restored on exit. -/
theorem scopeBinders {α : Type} {a : α} {seq : Bool}
    {body : List Check.Ty × List String → Check.M α}
    (run : (Check.scope (Check.bindersAt d bs seq >>= body)).run before = .ok (a,after)) :
    ∃ r m z, (Check.bindersAt d bs seq).run
        {before with body := {before.body with scopes := [] :: before.body.scopes}} = .ok (r,m) ∧
      (body r).run m = .ok (a,z) ∧
      after = {z with body := {z.body with scopes := z.body.scopes.tail}} := by
  rw [arm_scope, StateT.run_bind] at run
  cases h : (Check.bindersAt d bs seq).run
      {before with body := {before.body with scopes := [] :: before.body.scopes}} with
  | error err => rw [h] at run; contradiction
  | ok pair =>
    obtain ⟨r,m⟩ := pair
    rw [h,bindOk] at run
    cases h' : (body r).run m with
    | error err => rw [h'] at run; contradiction
    | ok pair =>
      obtain ⟨v,z⟩ := pair
      rw [h'] at run
      cases run
      exact ⟨r,m,z,rfl,h',rfl⟩

/- The suffix of bindersAt has two live accumulators. Rechecking a tail
with bindersAt itself would forget which tuple projections are forbidden
in later domains. The entry equation below checks this loop against the
checker definition, including the order of the effects. -/
abbrev History := List Check.Ty × List String

def bindersFrom (d : Nat) (seq : Bool) (acc : History) (bs : List SBinder) :
    Check.M History := do
  let mut tys := acc.1
  let mut parts := acc.2
  for .mk pat dom _ in bs do
    let t ← match dom with
      | .in_ s => Check.valueDomainAt d s none seq
      | dom => Check.domainWantAt d dom none
    Check.notePat pat.sp t
    if let .in_ s := dom then
      if (Check.namesIn s).any parts.contains then
        Check.err pat.sp "this binder's domain uses a part of a tuple an earlier binder takes apart; bind that tuple by name"
    match pat with
    | .mk (.path p) _ =>
      if p.segments.length == 1 then Check.bind (Check.pathText p) t
      else Check.err pat.sp "a binder is a name or a tuple of names"
    | .mk (.tuple _) _ =>
      Check.bind "(tuple)" t
      Check.letPatternAt d pat t .none
      parts := parts ++ Check.patternNames pat
    | _ => Check.err pat.sp "a binder is a name or a tuple of names"
    tys := tys ++ [t]
  return (tys,parts)

variable {seq : Bool} {acc result : History}

theorem bindersRun :
    Check.bindersAt (d+1) bs seq = bindersFrom d seq ([],[]) bs := by
  rw [Check.bindersAt]
  rfl

/-- Distribute the loop continuation across the two binder checks. -/
private theorem bindIf {α β : Type} (p : Prop) [Decidable p] (x y : Check.M α)
    (f : α → Check.M β) :
    ((if p then x else y) >>= f) = (if p then x >>= f else y >>= f) := by
  split <;> rfl

private theorem splitLoop (b : SBinder) :
    bindersFrom d seq acc (b :: bs) =
      (bindersFrom d seq acc [b] >>= fun mid => bindersFrom d seq mid bs) := by
  -- Every branch yields the next accumulator. A generic forIn step
  -- could also stop early, in which case this equation would be false.
  obtain ⟨⟨kind,sp⟩,dom,pos⟩ := b
  cases dom <;> cases kind <;>
    simp only [bindersFrom, List.forIn_cons, List.forIn_nil, bind_assoc, pure_bind, bindIf] <;> rfl

theorem bindersCons {b : SBinder}
    (run : (bindersFrom d seq acc (b :: bs)).run before = .ok (result,after)) :
    ∃ next mid, (bindersFrom d seq acc [b]).run before = .ok (next,mid) ∧
      (bindersFrom d seq next bs).run mid = .ok (result,after) := by
  rw [splitLoop, StateT.run_bind] at run
  cases h : (bindersFrom d seq acc [b]).run before with
  | error err => rw [h] at run; contradiction
  | ok pair =>
    obtain ⟨next, mid⟩ := pair
    rw [h] at run
    exact ⟨next,mid,rfl,run⟩

/-- Induction on a successful binder check. The suffix hypothesis can be
instantiated at fresh variable and function environments, and at a smaller
translation budget. Both source domain constructors are required. -/
theorem bindersInduction (selected : BodyLimits.roots st = .ok rs)
    (run : (Check.bindersAt (d+1) bs seq).run before = .ok (result,after))
    (P : St → History → List SBinder → Prop)
    (nil : P after result [])
    (value : ∀ s m a r p e pos rest,
      (bindersFrom d seq a [.mk p (.in_ e) pos]).run s = .ok (r,m) →
      (bindersFrom d seq r rest).run m = .ok (result,after) →
      BodyLimits.SpanInjective st → P m r rest → P s a (.mk p (.in_ e) pos :: rest))
    (typed : ∀ s m a r p t pos rest,
      (bindersFrom d seq a [.mk p (.type t) pos]).run s = .ok (r,m) →
      (bindersFrom d seq r rest).run m = .ok (result,after) →
      BodyLimits.SpanInjective st → BodyLimits.Declaration.Distinct st →
      P m r rest → P s a (.mk p (.type t) pos :: rest)) :
    P before ([],[]) bs := by
  rw [bindersRun] at run
  generalize eq : (([],[]) : History) = start at run ⊢
  clear eq
  induction bs generalizing start before with
  | nil =>
    have eq : (start,before) = (result,after) := Except.ok.inj run
    cases eq
    exact nil
  | cons b bs ih =>
    obtain ⟨r,m,head,tailCheck⟩ := bindersCons run
    have rest : P m r bs := by apply ih; exact tailCheck
    cases b with
    | mk p dom pos =>
      cases dom with
      | in_ e =>
        exact value _ _ _ _ _ _ _ _ head tailCheck (BodyLimits.roots_spanInjective selected) rest
      | type t =>
        exact typed _ _ _ _ _ _ _ _ head tailCheck (BodyLimits.roots_spanInjective selected)
          (BodyLimits.roots_distinctDeclarations selected) rest

/-- The two Boolean quantifiers have the same checker continuation. -/
theorem booleanRun (all : Bool) (b : SBlock) (want : Option Check.Ty) :
    Check.exprBodyAt (d+1) (.mk (.quant (if all then .all else .exists_) bs b) sp) want =
      Check.scope (do
        let (_,_) ← Check.bindersAt d bs false
        let _ ← Check.blockAt d b (some .bool)
        return { ty := .bool }) := by
  cases all <;> rw [Check.exprBodyAt.eq_def] <;> rfl

theorem anyNotValue (body : _root_.Surface.AnyBody) (want : Option Check.Ty) (v : V) :
    (Check.exprBodyAt (d+1) (.mk (.any bs body) sp) want).run before ≠ .ok (v,after) := by
  cases bs <;> rw [Check.exprBodyAt.eq_def] <;> intro bad <;> contradiction

theorem booleanNotStep (all : Bool) (b : SBlock) :
    (Check.stepAt (d+1) (.mk (.quant (if all then .all else .exists_) bs b) sp) state).run
      before ≠ .ok ((),after) := by
  cases all <;> rw [Check.stepAt] <;> intro bad <;> contradiction

/- Temporary projections of the shared Reached, At and Handles from #440.
They describe a single checked use. Trace extraction and transport from
a selected root are still obligations of the surrounding induction. -/

def Extends (Γ Δ : TyEnv) : Prop := ∀ x t, Γ x = some t → Δ x = some t

structure LocalScope (b : St) (Γ : TyEnv) (c : Cx) : Prop where
  receiver : b.body.hasSelf = true → ∃ x τ, c.self = some x ∧
    Front.lay c.st Front.layDepth b.body.selfTy = some τ ∧ Γ x = some τ
  locals : ∀ name t info, (b.body.scopes.findSome? fun sc => sc.lookup name) = some (t,info) →
    ∃ x τ, (c.locals.lookup name = some x ∨
      (c.locals.lookup name = none ∧ name = "self" ∧ c.self = some x)) ∧
      Front.lay c.st Front.layDepth t = some τ ∧ Γ x = some τ

/-- The environment at entry and after each fresh extension. In particular
the receiver is independent of the spelling of the innermost binding. -/
structure LocalReached (rs : BodyLimits.RequestRoots st) (b : St) (n : Nat)
    (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) : Prop where
  model : ∃ g m, Check.checkModel g m true = .ok st
  selected : BodyLimits.roots st = .ok rs
  withinLimits : BodyLimits.scan st = .ok ()
  sameState : c.st = st
  unit : b.cur = c.unit
  owner : b.within.getD "" = c.key
  recording : b.record = true
  origin : (c.active = [] ∧ c.fn = "type_ok") ∨
    ∃ root : BodyLimits.Root, c.active.getLast? = some root.key ∧
      (root = rs.initial ∨ root = rs.next ∨ ∃ i : Nat, ∃ p, rs.tests[i]? = some p ∧ root = p.val) ∧
      st.fnDefs.get? root.key = some (root.fn,root.unit)
  recursive : ∀ x a r, (x,a,r) ∈ c.recs → Φ x = some (a,r)
  scope : ∀ Δ, Extends Γ Δ → LocalScope b Δ c
  fuel : 0 < n

/-- The expected-value check runs after recording the intrinsic result.
Translation at the outer occurrence uses the effective result layout. -/
structure LocalValue (rs : BodyLimits.RequestRoots st) (d : Nat) (b : St)
    (e : SExpr) (want : Option Check.Ty) (raw : V) (mid : St)
    (n : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (τ : Ty) : Prop where
  reached : LocalReached rs b n Φ Γ c
  site : BodyLimits.site c e.sp = .ok ()
  body : (Check.exprBodyAt d e want).run b = .ok (raw,mid)
  accepts : ∀ t, want = some t → Check.compatible raw.ty t = true
  expected : ∃ recorded v z,
    (Check.exprInnerAt (d+1) e want).run b = .ok (raw,recorded) ∧
    (Check.expectedV e raw want).run recorded = .ok (v,z) ∧
    (Check.exprAt (d+2) e want).run b = .ok (v,z) ∧
    Front.lay st Front.layDepth v.ty = some τ

/-- The value block and its consumer have to agree, even if the tail's
intrinsic check ignores its expected type. -/
structure LocalBlock (d : Nat) (b : St) (block : SBlock) (t : Check.Ty) (τ : Ty)
    (st : St) : Prop where
  checked : ∃ v z, (Check.blockAt d block (some t)).run b = .ok (v,z) ∧
    Check.compatible v.ty t = true ∧ Front.lay st Front.layDepth v.ty = some τ
  result : Front.lay st Front.layDepth t = some τ

/-- Exactly the step loop inside the block scope, including the empty suffix. -/
def stepsFrom (d : Nat) (state : Check.Ty) (ss : List SStmt) (tail : SExpr) : Check.M Unit := do
  for s in ss do Check.stepStmtAt d s
  Check.stepAt d tail state

theorem stepsRun (pos : Span) :
    Check.stepBlockAt (d+1) (.mk ss tail pos) state = Check.scope (stepsFrom d state ss tail) := by
  rw [Check.stepBlockAt]
  rfl

/-- A saved continuation remembers the caller's result and remaining code.
A Boolean observation has no obligation to return the action's state. -/
inductive LocalReturn where
  | top (result : Ty)
  | enabled
  | stepsTo (target : Var)
  | bind (pat : _root_.Surface.Pattern) (state : Check.Ty)
      (ss : List SStmt) (tail : SExpr) (outer : LocalReturn)

inductive LocalHandles (Φ : FnTyEnv) (Γ : TyEnv) :
    LocalReturn → Ty → (F : TyEnv → Type) → Alg Φ F → Out Φ F → Prop where
  | top (τ : Ty) : LocalHandles Φ Γ (.top τ) τ _ (Alg.act Φ τ) (Out.top τ)
  | enabled (τ : Ty) : LocalHandles Φ Γ .enabled τ _ (Alg.enabled Φ) Out.enabled
  | stepsTo {x τ} (bound : Γ x = some τ) :
    LocalHandles Φ Γ (.stepsTo x) τ _ (Alg.enabled Φ)
      ⟨fun _ v => do return Tm.eq (← v.at τ "a step's value") (← varAt x τ)⟩
  | bind {F : TyEnv → Type} {alg : Alg Φ F} {out : Out Φ F}
      {d state b z ss tail outer σ τ} (pat : _root_.Surface.Pattern)
      (caller : Cx) (tmp : Var) (lets : List (PLet Φ)) (fuel : Nat)
      (suffix : (stepsFrom d state ss tail).run b = .ok ((),z))
      (layout : Front.lay caller.st Front.layDepth state = some σ)
      (saved : LocalHandles Φ Γ outer σ F alg out) :
    LocalHandles Φ Γ (.bind pat state ss tail outer) τ F alg
      ⟨fun Δ v => do
        return alg.letAct tmp (← v.at τ "an action's value") (← wrapLetsA alg lets
          (Δ.extend tmp τ) fun Ξ => trBlockA fuel Φ Ξ caller F alg out ss tail)⟩

structure LocalSteps (rs : BodyLimits.RequestRoots st) (d : Nat) (b : St) (state : Check.Ty)
    (ss : List SStmt) (tail : SExpr) (z : St) (n : Nat) (Φ : FnTyEnv) (Γ : TyEnv)
    (c : Cx) (τ : Ty) (ret : LocalReturn) (alg : Alg Φ F) (out : Out Φ F) : Prop where
  reached : LocalReached rs b n Φ Γ c
  checked : (stepsFrom d state ss tail).run b = .ok ((),z)
  layout : Front.lay st Front.layDepth state = some τ
  handles : ∀ Δ, Extends Γ Δ → LocalHandles Φ Δ ret τ F alg out
  tailFuel : ss.length + 1 < n

/-- A prefix visits actual binders, carries both checker accumulators, and
spends one unit per binder. The suffix is not a second root. -/
structure LocalBinders (rs : BodyLimits.RequestRoots st) (d : Nat)
    (start : St) (whole : List SBinder) (budget : Nat) (base : TyEnv) (parent : Cx)
    (b : St) (acc : History) (bs : List SBinder) (n : Nat)
    (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) : Prop where
  reached : LocalReached rs b (n+1) Φ Γ c
  prefixRun : ∃ prior, whole = prior ++ bs ∧
    (bindersFrom d false ([],[]) prior).run start = .ok (acc,b) ∧
    n + prior.length = budget
  active : c.active = parent.active
  owner : c.key = parent.key
  environment : Extends base Γ
  remaining : bs.length ≤ n

/- Regression obligations for the three bad instantiations in #440. -/
theorem selfAvailable {v : V} {want : Option Check.Ty} {τ : Ty} {Δ : TyEnv}
    (h : LocalValue rs (d+1) before (.mk .selfValue sp) want v after k Φ Γ cx τ)
    (ext : Extends Γ Δ) :
    ∃ x σ, cx.self = some x ∧ Front.lay st Front.layDepth v.ty = some σ ∧ Δ x = some σ := by
  have run := h.body
  rw [Check.exprBodyAt.eq_def] at run
  cases has : before.body.hasSelf <;>
    simp only [_root_.Surface.Expr.k, StateT.run_bind, StateT.run_get, pure_bind, has] at run
  · contradiction
  · change Except.ok (ε := Check.Diag) (({ ty := before.body.selfTy } : V),before) =
      .ok (v,after) at run
    cases run
    obtain ⟨x,σ,name,layout,bound⟩ := (h.reached.scope Δ ext).receiver has
    rw [h.reached.sameState] at layout
    exact ⟨x,σ,name,layout,bound⟩

theorem noMissingSelf {v : V} {want : Option Check.Ty} {τ : Ty}
    (h : LocalValue rs (d+1) before (.mk .selfValue sp) want v after k Φ Γ cx τ) :
    cx.self ≠ none := by
  obtain ⟨_,_,name,_,_⟩ := selfAvailable h (Δ := Γ) (fun _ _ eq => eq)
  rw [name]
  exact nofun

theorem noBoolBlockAtInt {b : SBlock} {τ : Ty} {v : V}
    (h : LocalBlock d before b .int τ st)
    (checked : (Check.blockAt d b (some .int)).run before = .ok (v,after)) : v.ty ≠ .bool := by
  obtain ⟨w,z,run,ok,_⟩ := h.checked
  rw [checked] at run
  cases run
  intro eq
  rw [eq] at ok
  change false = true at ok
  contradiction

theorem noBoolResultAtInt {b : SBlock} (h : LocalBlock d before b .bool .int st) : False := by
  have layout := h.result
  change some Ty.bool = some Ty.int at layout
  contradiction

theorem LocalHandles.topLayout {τ σ : Ty}
    (h : LocalHandles Φ Γ (.top σ) τ F alg out) : τ = σ := by
  cases h
  rfl

theorem noBoolActionAtInt {z : St} {τ : Ty}
    (h : LocalSteps rs d before .bool ss tail z k Φ Γ cx τ (.top .int)
      (Alg.act Φ .int) (Out.top .int)) : False := by
  have same := (h.handles Γ (fun _ _ eq => eq)).topLayout
  have layout := h.layout
  rw [same] at layout
  change some (Ty.bool) = some Ty.int at layout
  contradiction

/- Each example is a local step of the pending mutual induction. The
checked consumer, target type and suffix are fixed before generalizing
over fresh environments and the remaining list. -/
section
variable {start mid finish : St} {raw : V} {want : Option Check.Ty} {τ : Ty}
  {base : TyEnv} {ret : LocalReturn}

example (all : Bool) (blockSpan : Span) (selected : BodyLimits.roots st = .ok rs)
    (outer : LocalValue rs (d+2) start
      (.mk (.quant (if all then .all else .exists_) bs (.mk ss tail blockSpan)) sp) want raw mid
      (k+2) Φ base cx .bool)
    (enter : Check.enter.run start = .ok ((),before))
    (run : (Check.bindersAt (d+1) bs false).run before = .ok (result,after))
    (checked : LocalBlock (d+1) after (.mk ss tail blockSpan) .bool .bool st)
    (body : ∀ n Δ c, LocalBinders rs d before bs k base cx after result [] n Φ Δ c →
      LocalBlock (d+1) after (.mk ss tail blockSpan) .bool .bool st →
      ∃ p, trBlockAt n Φ Δ c .bool ss tail = .ok p) :
    ∀ n Δ c, LocalBinders rs d before bs k base cx before ([],[]) bs n Φ Δ c →
      ∃ p, trQuant (n+1) Φ Δ c all bs ss tail = .ok p := by
  refine bindersInduction selected run (fun s a xs => ∀ n Δ c,
    LocalBinders rs d before bs k base cx s a xs n Φ Δ c →
    ∃ p, trQuant (n+1) Φ Δ c all xs ss tail = .ok p) ?_ ?_ ?_
  · intro n Δ c reached
    obtain ⟨p,h⟩ := body n Δ c reached checked
    exact ⟨p,quantNil all h⟩
  · intro s m a r p e pos rest head next spans ih n Δ c reached
    sorry -- expression domain: effective pattern type after notePat, then quantScope
  · intro s m a r p t pos rest head next spans decls ih n Δ c reached
    sorry -- type domain: same pattern law and substitution-stable type lookup

example (b : _root_.Surface.AnyBody) (selected : BodyLimits.roots st = .ok rs)
    (outer : LocalSteps rs (d+2) start state [] (.mk (.any bs b) sp) finish (k+3)
      Φ base cx τ ret alg out)
    (enter : Check.enter.run start = .ok ((),before))
    (run : (Check.bindersAt (d+1) bs false).run before = .ok (result,after))
    (checked : match b with
      | .block z => ∃ last, (Check.stepBlockAt (d+1) z state).run after = .ok ((),last)
      | .arms es => ∃ last, (branches (d+1) state es).run after = .ok ((),last))
    (block : ∀ stmts last pos n Δ c, b = .block (.mk stmts last pos) →
      LocalBinders rs d before bs k base cx after result [] n Φ Δ c →
      LocalHandles Φ Δ ret τ F alg out →
      ∀ z, (Check.stepBlockAt (d+1) (.mk stmts last pos) state).run after = .ok ((),z) →
      ∃ a, trBlockA n Φ Δ c F alg out stmts last = .ok a)
    (branch : ∀ es n Δ c, b = .arms es →
      LocalBinders rs d before bs k base cx after result [] n Φ Δ c →
      LocalHandles Φ Δ ret τ F alg out →
      ∀ s m e, e ∈ es → (Check.stepBranchAt (d+1) e state).run s = .ok ((),m) →
        BodyLimits.SpanInjective st → BodyLimits.Declaration.Distinct st →
        ∃ a, trA n Φ Δ c F alg out e = .ok a) :
    ∀ n Δ c, LocalBinders rs d before bs k base cx before ([],[]) bs n Φ Δ c →
      ∃ a, trAny (n+1) Φ Δ c F alg out bs b = .ok a := by
  refine bindersInduction selected run (fun s a xs => ∀ n Δ c,
    LocalBinders rs d before bs k base cx s a xs n Φ Δ c →
    ∃ v, trAny (n+1) Φ Δ c F alg out xs b = .ok v) ?_ ?_ ?_
  · intro n Δ c reached
    have handles := outer.handles Δ reached.environment
    cases b with
    | block z =>
      obtain ⟨stmts,last,pos⟩ := z
      obtain ⟨endState,hcheck⟩ := checked
      obtain ⟨v,h⟩ := block stmts last pos n Δ c rfl reached handles endState hcheck
      exact ⟨v,anyBlock pos h⟩
    | arms es =>
      obtain ⟨endState,hcheck⟩ := checked
      have eq := reached.reached.sameState
      subst st
      obtain ⟨as,_,h⟩ := anyArms (cx := c) (alg := alg) (out := out) (Γ := Δ) (k := n)
        selected hcheck (branch es n Δ c rfl reached handles)
      exact ⟨alg.any as,h⟩
  · intro s m a r p e pos rest head next spans ih n Δ c reached
    cases mapsBinder (.mk p (.in_ e) pos) with
    | none => sorry -- effective pattern type and binding projections for oneOf
    | some args => sorry -- maps identity and closed keys, including repeated value reads
  · intro s m a r p t pos rest head next spans decls ih n Δ c reached
    sorry -- effective pattern type and finite type under the original substitution

example (selected : BodyLimits.roots st = .ok rs)
    (value : SExpr) (filter : Option SExpr)
    (outer : LocalValue rs (d+2) start (.mk (.setOf value bs filter) sp) want raw mid
      (k+2) Φ base cx (.set τ))
    (enter : Check.enter.run start = .ok ((),before))
    (run : (Check.bindersAt (d+1) bs false).run before = .ok (result,after))
    (projection : ∃ m v z,
      (match filter with
       | none => m = after
       | some f => ∃ p, (Check.exprAt (d+1) f (some .bool)).run after = .ok (p,m)) ∧
      (Check.exprAt (d+1) value (match want with
        | some (.set t) => some t | _ => none)).run m = .ok (v,z) ∧
      raw.ty = .set v.ty ∧ Front.lay st Front.layDepth v.ty = some τ) :
    ∀ n Δ c, LocalBinders rs d before bs k base cx before ([],[]) bs n Φ Δ c →
      bs = [] ∨ ∃ t, trUnion (n+1) Φ Δ c τ bs value filter = .ok t := by
  refine bindersInduction selected run (fun s a xs => ∀ n Δ c,
    LocalBinders rs d before bs k base cx s a xs n Φ Δ c →
    xs = [] ∨ ∃ t, trUnion (n+1) Φ Δ c τ xs value filter = .ok t) ?_ ?_ ?_
  · exact fun _ _ _ _ => .inl rfl -- EmptySetOf
  · intro s m a r p e pos rest head next spans ih n Δ c reached
    right
    cases rest with
    | nil => sorry -- final pattern type, optional filter and projection
    | cons b bs => sorry -- effective pattern type and closedValues agreement or symbolic union
  · intro s m a r p t pos rest head next spans decls ih n Δ c reached
    right
    cases rest with
    | nil => sorry -- substituted type and final pattern type
    | cons b bs => sorry -- type enumeration agreement or symbolic fallback
end

section
variable {want : Option Check.Ty} {v : V} {τ : Ty} {ret : LocalReturn} {z : St}

example (items : List SExpr)
    (reached : LocalValue rs (d+1) before (.mk (.set items) sp) want v after k Φ Γ cx τ) :
    ∃ t, tr k Φ Γ cx (.mk (.set items) sp) = .ok ⟨τ,t⟩ := by
  cases items with
  | nil => sorry -- EmptyLiteralType excluded, effective set or map layout
  | cons e es => sorry -- common element type after sibling inference and narrowing

example (items : List (SExpr × SExpr))
    (reached : LocalValue rs (d+1) before (.mk (.map items) sp) want v after k Φ Γ cx τ) :
    ∃ t, tr k Φ Γ cx (.mk (.map items) sp) = .ok ⟨τ,t⟩ := by
  cases items with
  | nil => sorry -- effective contextual map layout
  | cons e es => sorry -- independent key and value joins and ordered entry writes

example (keys vals : SExpr) (id path call : Span)
    (run : (Check.callExprAt (d+1) (.mk (.path ⟨[⟨"maps",id⟩],path⟩) call)
      [.mk none keys,.mk none vals] want sp).run before = .ok (v,after))
    (reached : LocalValue rs (d+2) before (.mk (.call (.mk (.path ⟨[⟨"maps",id⟩],path⟩) call)
      [.mk none keys,.mk none vals]) sp) want v after k Φ Γ cx τ) :
    ∃ t, tr k Φ Γ cx (.mk (.call (.mk (.path ⟨[⟨"maps",id⟩],path⟩) call)
      [.mk none keys,.mk none vals]) sp) = .ok ⟨τ,t⟩ := by
  sorry -- intrinsic absence of a declaration write, key and value set layouts

example (q : _root_.Surface.Quant) (b : SBlock)
    (reached : LocalValue rs (d+1) before (.mk (.quant q bs b) sp) want v after k Φ Γ cx τ) :
    ∃ t, tr k Φ Γ cx (.mk (.quant q bs b) sp) = .ok ⟨τ,t⟩ := by
  cases q with
  | all => sorry -- effective coercion at the Boolean wrapper and the scoped block IH
  | exists_ => sorry -- same wrapper law, existential branch
  | choose => sorry -- QuantifierBinder excluded, head pattern type equals result type
  | sum => sorry -- QuantifierBinder and SequenceSum excluded, summand layout and enumeration

example (value : SExpr) (filter : Option SExpr)
    (reached : LocalValue rs (d+1) before (.mk (.setOf value bs filter) sp) want v after k Φ Γ cx τ) :
    ∃ t, tr k Φ Γ cx (.mk (.setOf value bs filter) sp) = .ok ⟨τ,t⟩ := by
  sorry -- effective result layout and coercion for trUnion, EmptySetOf excluded

example (key value : SExpr)
    (run : (Check.mapOfAt (d+1) key value bs want sp).run before = .ok (v,after))
    (reached : LocalValue rs (d+2) before (.mk (.mapOf key value bs) sp) want v after k Φ Γ cx τ) :
    BodyLimits.keyMatches key bs = false ∨ ∃ t, tr k Φ Γ cx (.mk (.mapOf key value bs) sp) = .ok ⟨τ,t⟩ := by
  cases h : BodyLimits.keyMatches key bs with
  | false => exact .inl rfl -- MapKey
  | true =>
    right
    by_cases one : bs.length = 1
    · sorry -- domainWant and the effective binder and result types
    · sorry -- tuple key and projection types across the two checker scopes

example (l r : SExpr)
    (run : (Check.binaryAt (d+1) .in_ l r want sp).run before = .ok (v,after))
    (reached : LocalValue rs (d+2) before (.mk (.binary .in_ l r) sp) want v after k Φ Γ cx τ) :
    ∃ t, tr k Φ Γ cx (.mk (.binary .in_ l r) sp) = .ok ⟨τ,t⟩ := by
  by_cases literal : Check.literalSet r = true
  · sorry -- effective fixed width or Int after the expectedV probe
  · by_cases infer : ∃ m, (Check.needsContextAt d r).run before = .ok (true,m)
    · sorry -- left-driven set element and coercion writes
    · by_cases range : ∃ lo hi inc, r.k = .range lo hi inc
      · sorry -- direct endpoint reads and absence of a fixed-width override
      · sorry -- right-driven element type, including the Nat probe

example (recv : SExpr) (m : _root_.Surface.Ident) (args : List SArg)
    (name : m.text = "contains" ∨ m.text = "contains_key")
    (run : (Check.methodExprAt (d+1) recv m args sp).run before = .ok (v,after))
    (reached : LocalValue rs (d+2) before (.mk (.method recv m args) sp) want v after k Φ Γ cx τ) :
    ∃ t, tr k Φ Γ cx (.mk (.method recv m args) sp) = .ok ⟨τ,t⟩ := by
  cases name with
  | inl h => sorry -- contains requires declared or pure method resolution in the checker
  | inr h => sorry -- contains_key dispatch, receiver owner and effective probe type

example (lo hi : SExpr) (inc : Bool)
    (reached : LocalValue rs (d+1) before (.mk (.range lo hi inc) sp) want v after k Φ Γ cx τ) :
    ∃ t, tr k Φ Γ cx (.mk (.range lo hi inc) sp) = .ok ⟨τ,t⟩ := by
  sorry -- effective endpoint and outer coercions for rangeValue

example (lo hi : SExpr) (inc : Bool) (l h : String)
    (reached : LocalReached rs before k Φ Γ cx)
    (run : (Check.tyAt (d+1) (.mk (.range lo hi inc) sp)).run before = .ok (.range l h,after))
    (bounds : ∃ m, (Check.boundConstAt d lo false).run before = .ok (l,m) ∧
      (Check.boundConstAt d hi (!inc)).run m = .ok (h,after)) :
    ∃ t, typeDom k Φ Γ cx (.range l h) = .ok ⟨.set .int,t⟩ := by
  sorry -- constant owner, normalized range equality and alias/const cache substitution

example (x : _root_.Surface.Ident) (set : SExpr) (b : SBlock)
    (run : (Check.stepAt (d+1) (.mk (.random x set b) sp) state).run before = .ok ((),after))
    (reached : LocalSteps rs (d+1) before state [] (.mk (.random x set b) sp) after
      (k+1) Φ Γ cx τ ret alg out) :
    ∃ a, trA k Φ Γ cx F alg out (.mk (.random x set b) sp) = .ok a := by
  sorry -- effective element type and block layout under the draw

example (pos : Span) (p : _root_.Surface.Pattern) (ann : Option _root_.Surface.TypeExpr)
    (path : _root_.Surface.Path) (callSite : Span) (arg : SExpr) (name : Check.pathText path = "one_of")
    (run : (Check.stepStmtAt (d+1) (.let_ p ann
      (.mk (.call (.mk (.path path) callSite) [.mk none arg]) sp) pos)).run before = .ok ((),after))
    (reached : LocalSteps rs (d+1) before state (.let_ p ann
      (.mk (.call (.mk (.path path) callSite) [.mk none arg]) sp) pos :: ss) tail z (k+1)
      Φ Γ cx τ ret alg out)
    (rest : (stepsFrom (d+1) state ss tail).run after = .ok ((),z))
    (suffix : ∀ Δ c, LocalSteps rs (d+1) after state ss tail z k Φ Δ c τ ret alg out →
      ∃ a, trBlockA k Φ Δ c F alg out ss tail = .ok a) :
    ∃ a, trBlockA (k+1) Φ Γ cx F alg out (.let_ p ann
      (.mk (.call (.mk (.path path) callSite) [.mk none arg]) sp) pos :: ss) tail = .ok a := by
  by_cases maps : ∃ i u v x y, arg.k = .call (.mk (.path ⟨[i],u⟩) v) [x,y] ∧ i.text = "maps"
  · sorry -- annotation in original scope, closed-key agreement and continuation after each pick
  · sorry -- annotation in original scope, element layout and suffix under the chosen name
end

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
