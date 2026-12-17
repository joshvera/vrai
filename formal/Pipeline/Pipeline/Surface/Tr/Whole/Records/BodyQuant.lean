import Pipeline.Surface.Tr.FragmentBlocks
import Pipeline.Surface.Tr.Whole.Records.BodyDomains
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

theorem noAnyFuel (body : AnyBody) :
    trAny 0 Φ Γ cx F alg out bs body = fuelErr := by rw [trAny.eq_def]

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

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
