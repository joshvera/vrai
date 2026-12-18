import Pipeline.Surface.Tr.Whole.Records.BodyStmtGuardCheck
import Pipeline.Surface.Tr.Whole.Records.BodyExprCases
import Pipeline.Surface.Tr.Whole.Records.BodySlot
import Pipeline.Surface.Tr.Whole.Records.BodySound

/-! F0019, #440. Connect the expression induction to the two statement
inductions. All three start at the same committed block. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodySound
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyLimits (RequestRoots)
open BodyStmt (StmtPath StmtReached ValueReached ActionReached)

variable {st b m z : St} {rs : RequestRoots st} {S : Ty} {Γ : TyEnv} {c : Cx}
  {step : Bool} {d n : Nat} {v : V} {e tail : SExpr} {ss : List SStmt} {s : Span}

/-- The checker modes used by the induction. BodyStmtFamily proves
these facts from the recording run and the successful statement heads. -/
structure Modes : Prop where
  recording : RecordingAtEntry
  ordinary : ∀ {g m st} {w : BodyHistory.History g m st} {i p},
    BodyHistory.At w i p → p.start.staticOnly = false
  head : ∀ {step : Bool} {d stmt b m},
    (if step then Check.stepStmtAt d stmt else BodyStmt.binding d stmt).run b = .ok ((),m) →
    b.staticOnly = false → m.staticOnly = false

theorem Modes.onPath (modes : Modes) (checked : ∃ g model, Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs)
    (path : StmtPath rs tail step d b ss n Γ c) : b.staticOnly = false := by
  induction path with
  | root entry _ =>
    obtain ⟨g,model,hc⟩ := checked
    obtain ⟨_,found,_⟩ := requestedArity entry.requested
    obtain ⟨_,_,_,visit,_,_,_,_,_,_,entered⟩ :=
      BodyRecords.committedVisit hc selected entry found
    cases entered
    exact modes.ordinary visit
  | suffix _ head _ ih => exact modes.head head ih

theorem Modes.expressionFrame (modes : Modes) (selected : BodyLimits.roots st = .ok rs)
    (site : StmtReached rs step d b ss tail n Γ c) : BodyExpr.Frame st b Γ c :=
  ⟨site.frame.scope,site.finalState,site.frame.unit,site.frame.owner,site.frame.recording,
    modes.onPath site.checked selected site.path⟩

/-- Only calls and methods can change the state during the action probe. -/
def CallForm (e : SExpr) : Prop :=
  match e.k with
  | .call .. | .method .. => True
  | _ => False

theorem plainProbe {result : Option Check.ActionCall}
    (direct : ¬ CallForm e) (probe : (Check.actionCallAt d e).run b = .ok (result,m)) :
    result = none ∧ m = b ∧ calledAction c e = none := by
  cases d with
  | zero => rw [Check.actionCallAt] at probe; contradiction
  | succ =>
    rw [Check.actionCallAt] at probe
    obtain ⟨kind,sp⟩ := e
    cases kind <;> first
      | exact False.elim (direct trivial)
      | change Except.ok (ε := Check.Diag) (none,b) = .ok (result,m) at probe
        cases probe
        exact ⟨rfl,rfl,rfl⟩

/-- The probe can update the recording. Subsequent checks start in its
output state and must see the same lexical bindings and dispatch owner. -/
structure Expressions (rs : RequestRoots st) : Prop where
  cases : ∀ {step d b ss tail n Γ c}, StmtReached rs step d b ss tail n Γ c → BodyExpr.Cases rs c
  probe : ∀ {d b e n Γ c u},
    StmtReached rs true (d+1) b [] e (n+1) Γ c → CallForm e →
    (Check.actionCallAt d e).run b = .ok (none,u) →
    BodyExpr.Preserves b u ∧ calledAction c e = none

theorem predicateTail (modes : Modes) (expr : Expressions rs) (selected : BodyLimits.roots st = .ok rs)
    (here : ValueReached rs d (some .bool) b [] e v z n Γ c .bool)
    (run : (Check.exprAt d e (some .bool)).run b = .ok (v,z)) :
    ∃ t, tr n .empty Γ c e = .ok ⟨.bool,t⟩ :=
  ((expr.cases here.site).atVisit selected here.site.scan (.predicate here.site)
    (modes.expressionFrame selected here.site) run here.result).1

/-- A successful Boolean check gives the actual source type required
by the next statement, even when the operand ignored the expectation. -/
theorem guardType (run : (Check.exprAt d e (some .bool)).run b = .ok (v,m)) : v.ty = .bool := by
  obtain ⟨_,raw,_,_,trace⟩ := BodyExpr.traceExpr run
  have ok := trace.accepts _ rfl
  have ty : raw.ty = .bool := by cases h : raw.ty <;> rw [h] at ok <;> first | rfl | contradiction
  rw [trace.resultEq]
  change (Check.coerce raw .bool).ty = _
  simp only [Check.coerce,ty,show Check.needsCoerce .bool .bool = false from rfl,
    Bool.not_false,↓reduceIte]

theorem guardTerm (modes : Modes) (expr : Expressions rs) (selected : BodyLimits.roots st = .ok rs)
    (site : StmtReached rs true (d+1) b (.require e s :: ss) tail n Γ c)
    (run : (Check.exprAt d e (some .bool)).run b = .ok (v,m)) :
    v.ty = .bool ∧ BodyStmt.Frame m Γ c ∧ ∃ t, trAt n .empty Γ c .bool e = .ok t := by
  cases n with
  | zero => have := site.budget; contradiction
  | succ n =>
    have ty := guardType run
    have laws := expr.cases site
    have path := BodyExpr.VisitPath.guard site
    have frame := modes.expressionFrame selected site
    have kept := frame.transport (laws.stable path run)
    exact ⟨ty,⟨kept.unit,kept.owner,site.frame.active,kept.recording,kept.scope⟩,
      (laws.atVisit selected site.scan path frame run (by rw [ty]; rfl)).2⟩

variable {F : TyEnv → Type} {alg : Alg .empty F} {out : Out .empty F}

/-- The ordinary return path uses exactly one unit for trA. The two
call forms must also agree with the negative action probe. -/
theorem resumeValue {t : STm .empty Γ} {a : F Γ}
    (ordinary : BodyExpr.Ordinary e) (negative : calledAction c e = none)
    (value : tr n .empty Γ c e = .ok t) (resume : out.k Γ t = .ok a) :
    trA (n+1) .empty Γ c F alg out e = .ok a := by
  rw [trA.eq_def]
  suffices (do let v ← tr n .empty Γ c e
               out.k Γ v) = .ok a by
    cases e with
    | mk kind sp =>
      cases kind <;> first | exact this | contradiction | simp only [negative]; exact this
  rw [value]
  exact resume

/-- Only branching step syntax and a successful action dispatch still
need action-specific child proofs. A negative probe cannot use this rule. -/
def PendingStep (d : Nat) (b : St) (e : SExpr) : Prop :=
  ¬ BodyExpr.Ordinary e ∨ ∃ call u, (Check.actionCallAt d e).run b = .ok (some call,u)

theorem actionTail (modes : Modes) (expr : Expressions rs) (selected : BodyLimits.roots st = .ok rs)
    (here : ActionReached rs (d+1) rs.state b [] e z n Γ c alg out)
    (run : (Check.stepAt (d+1) e rs.state).run b = .ok ((),z))
    (stepCase : PendingStep d b e → ∃ a, trA n .empty Γ c F alg out e = .ok a) :
    ∃ a, trA n .empty Γ c F alg out e = .ok a := by
  by_cases form : BodyExpr.Ordinary e
  case neg => exact stepCase (.inl form)
  rcases BodyExpr.stepValue run form with dispatch | ⟨u,v,probe,i,raw,mid,eq,trace⟩
  · exact stepCase (.inr dispatch)
  cases n with
  | zero => have := here.site.budget; contradiction
  | succ n =>
    have pair : BodyExpr.Preserves b u ∧ calledAction c e = none := by
      by_cases call : CallForm e
      · exact expr.probe here.site call probe
      · obtain ⟨_,rfl,negative⟩ := plainProbe (c := c) call probe
        exact ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,negative⟩
    obtain ⟨stable,negative⟩ := pair
    have frame := (modes.expressionFrame selected here.site).transport stable
    have path := BodyExpr.VisitPath.returned here.site form probe
    obtain ⟨σ,lay,handler⟩ := here.continuation
    obtain ⟨_,_,_,checked⟩ := trace.continuation
    rw [← eq] at checked
    obtain ⟨t,value⟩ := ((expr.cases here.site).atVisit selected here.site.scan path frame
      checked (trace.expectedLayout.trans lay)).1
    obtain ⟨a,resume⟩ := BodyStmt.handlesTerm handler t
    exact ⟨a,resumeValue form negative value resume⟩

/-- The pattern proof for a guard only needs the temporary that holds
the checked value. Its read is available even if the outer scope is empty. -/
def OtherPattern : _root_.Surface.Pattern → Ty → Prop
  | .mk .wild _, _ | .mk (.bool _) _, .bool
  | .mk (.int _) _, .int | .mk (.int _) _, .bv .. => False
  | _, _ => True

theorem guardPattern {p : _root_.Surface.Pattern} {σ : Ty} {t : Check.Ty} (x : Var)
    (fits : ∀ i sp sg w, p = .mk (.int i) sp → σ = .bv sg w → inBvBounds sg w i = true)
    (rest : OtherPattern p σ → BodyRecords.Matched (Γ.extend x σ) c (n+1) p t
      (fun _ => varAt (Φ := .empty) x σ)) :
    BodyRecords.Matched (Γ.extend x σ) c (n+1) p t (fun _ => varAt (Φ := .empty) x σ) := by
  obtain ⟨a,read⟩ := BodyRecords.freshRead (Φ := .empty) (Γ := Γ) (τ := σ) x
  obtain ⟨kind,sp⟩ := p
  cases kind with
  | wild => exact BodyRecords.wildcard
  | int i =>
    cases σ with
    | int => exact BodyRecords.intPattern (x := a) (by exact read) i
    | bv => exact BodyRecords.fixedPattern (x := a) (by exact read) i (fits i sp _ _ rfl rfl)
    | _ => exact rest trivial
  | bool b =>
    cases σ with
    | bool => exact BodyRecords.boolPattern (x := a) (by exact read) b
    | _ => exact rest trivial
  | _ => exact rest trivial

/-- Keep the post-pattern state from the checker's refutability test.
The record family gets the actual source path and its pattern run.
Neither rule asks for the translation of the scrutinee. -/
structure GuardCases (rs : RequestRoots st) : Prop where
  recorded : ∀ {d b p e s ss tail n Γ c v u},
    StmtReached rs true (d+1) b (.requireLet p e s :: ss) tail n Γ c →
    (Check.exprAt d e none).run b = .ok (v,u) → c.tyAtRec c.unit e.sp = some v.ty
  pattern : ∀ {d b p e s ss tail n Γ c v u pat a missing m σ},
    StmtReached rs true (d+1) b (.requireLet p e s :: ss) tail (n+1) Γ c →
    (Check.exprAt d e none).run b = .ok (v,u) →
    BodyRecords.PatternPath rs d u p v.ty →
    (Check.patternAt d p v.ty none).run u = .ok (pat,a) →
    (Check.missing v.ty [pat]).run a = .ok (some missing,m) →
    Front.lay st Front.layDepth v.ty = some σ →
    (OtherPattern p σ → BodyRecords.Matched (Γ.extend (c.temp "l") σ) c.deeper (n+1) p v.ty
      (fun _ => varAt (Φ := .empty) (c.temp "l") σ)) ∧
    ∀ {r : PRes .empty}, matchPat .testing (n+1) c.deeper p v.ty σ (fun _ => varAt (c.temp "l") σ) = .ok r →
      BodyStmt.Post st m (BodyStmt.letEnv r.lets (Γ.extend (c.temp "l") σ)) r.cx

theorem actionBindings (modes : Modes) (selected : BodyLimits.roots st = .ok rs)
    (expr : Expressions rs) (guards : GuardCases rs)
    (lets : ActionLets rs d rs.state tail z alg out) :
    ActionBindings rs d rs.state tail z alg out where
  toActionLets := lets
  matchRead := by
    intro b p e s ss n Γ c v u here run
    rw [Cx.checkTy,guards.recorded here.site run]
    rfl
  matchIH := by
    intro b m p e s ss n Γ c here head
    cases n with
    | zero => have := here.site.budget; contradiction
    | succ n =>
      cases BodyStmt.actionHead (here.site.plain selected) head with
      | matching rhs pattern missing =>
        have path := BodyExpr.VisitPath.guardLet here.site
        have laws := expr.cases here.site
        obtain ⟨σ,layout⟩ := BodyExpr.siteLayout (laws.budget path).1 (guards.recorded here.site rhs)
        rw [here.site.finalState] at layout
        obtain ⟨t,value⟩ := (laws.atVisit selected here.site.scan path
          (modes.expressionFrame selected here.site) rhs layout).1
        obtain ⟨rest,post⟩ := guards.pattern here.site rhs (.guard here.site rhs) pattern missing layout
        have fits : ∀ i sp sg w, p = .mk (.int i) sp → σ = .bv sg w → inBvBounds sg w i = true := by
          rintro i sp sg w rfl rfl
          cases d with
          | zero => rw [Check.patternAt] at pattern; contradiction
          | succ =>
            rcases (BodyStmt.Guard.intRun pattern layout).2 with bad | ⟨_,_,eq,bound⟩
            · contradiction
            cases eq
            exact bound
        obtain ⟨r,matched,ready,test⟩ := guardPattern (c.temp "l") fits rest
        exact ⟨_,_,σ,t,r,rhs,layout,value,matched,test,ready,post matched⟩

/-- Binding rules, remaining patterns and action forms which do not
return an ordinary checked value. -/
structure Remainder (rs : RequestRoots st) (S : Ty) : Prop where
  values : ∀ e v z, ValueBindings rs (checkDepth-1) (some .bool) e v z .empty .bool
  actions : ∀ e z, ActionLets rs (checkDepth-2) rs.state e z (Alg.act .empty S) (Out.top S)
  guards : GuardCases rs
  step : ∀ {b e z n Γ c},
    ActionReached rs (checkDepth-1) rs.state b [] e z n Γ c (Alg.act .empty S) (Out.top S) →
    PendingStep (checkDepth-2) b e →
    ∃ a, trA n .empty Γ c _ (Alg.act .empty S) (Out.top S) e = .ok a

theorem familyChildren (modes : Modes) (selected : BodyLimits.roots st = .ok rs)
    (expr : Expressions rs) (rest : Remainder rs S) : Children rs S where
  values e v z := ⟨rest.values e v z, fun _ _ _ _ => predicateTail modes expr selected⟩
  actions e z := by
    refine ⟨actionBindings modes selected expr rest.guards (rest.actions e z),?_,?_⟩
    · intro b n Γ c here run
      exact actionTail modes expr selected here run (rest.step here)
    · intro b m e s ss n Γ c v here run
      exact guardTerm modes expr selected here.site run

/-- Same source grammar as checkedSoundOf. The expression induction
now supplies the predicate tail, Boolean guard and ordinary step return. -/
theorem familySound {layout : Input → Prop} (modes : Modes)
    (layouts : ∀ {p}, layout p → ∃ gen, LayoutResult p gen)
    (families : ∀ {p : Input} {rs : RequestRoots p.st}, layout p → Selected p rs →
      Expressions rs ∧ Remainder rs p.S) : Sound (checkedBodies layout) := by
  apply checkedSoundOf modes.recording layouts
  intro p rs lay h
  obtain ⟨expr,rest⟩ := families lay h
  exact familyChildren modes h.selected expr rest

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodySound
