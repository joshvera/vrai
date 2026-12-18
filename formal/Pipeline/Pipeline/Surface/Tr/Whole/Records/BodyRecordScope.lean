import Pipeline.Surface.Tr.Whole.Records.BodyExprRestores
import Pipeline.Surface.Tr.Whole.Records.BodyRecordRows
import Pipeline.Surface.Tr.Whole.Records.BodyRecordRowChecks
import Pipeline.Surface.Tr.Whole.Records.BodyRecordPatternScope
import Pipeline.Surface.Tr.Whole.Records.BodyStmtGuard
import Pipeline.Surface.Tr.Whole.Records.BodyRecordOwner
import Pipeline.Surface.Tr.Whole.Records.BodyRecordPathScope
import Pipeline.Surface.Tr.Whole.Records.BodyRecordFieldScan
import Pipeline.Surface.Tr.Whole.Records.BodyRecordTupleScan

/-! F0019, #440. Preserve the lexical scope and callable owner
across checked tuple elements. Type recording can change the state. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyHistory (bindRun)

variable {b m z : St} {e : SExpr} {w : Option Check.Ty} {r v : V} {d : Nat}

private def Scope (b z : St) := z.body = b.body ∧ z.within = b.within

private theorem Scope.trans {u : St} (first : Scope b m) (later : Scope m u) : Scope b u :=
  ⟨later.1.trans first.1,later.2.trans first.2⟩

set_option maxHeartbeats 1000000 in
private theorem afterInner (body : (Check.exprBodyAt d e w).run b = .ok (r,m))
    (run : (Check.exprInnerAt (d+1) e w).run b = .ok (r,z)) : Scope m z := by
  rw [Check.exprInnerAt,StateT.run_bind,body,BodyHistory.okBind] at run
  cases active : m.record <;> cases mono : m.inMono <;> cases syn : m.synthetic
  all_goals
    repeat' first
      | simp only [StateT.run_bind,StateT.run_get,StateT.run_set,StateT.run_pure,
          pure_bind,Check.unit,mono,syn,active,Bool.not_false,Bool.not_true,
          Bool.true_or,Bool.false_or,Bool.true_and,Bool.false_and,Bool.false_eq_true,↓reduceIte] at run
      | split at run
      | cases run
  all_goals exact ⟨rfl,rfl⟩

set_option maxHeartbeats 1000000 in
private theorem afterExpected (run : (Check.expectedV e r w).run m = .ok (v,z)) :
    Scope m z := by
  cases w with
  | none => cases run; exact ⟨rfl,rfl⟩
  | some t =>
    have ok := (BodyExpr.expectedResult run).1 t rfl
    simp only [Check.expectedV,ok,Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte] at run
    simp only [Check.expectTy,ok,↓reduceIte,pure_bind] at run
    split at run <;> split at run <;> (try split at run)
    all_goals try solve | cases run
    all_goals
      obtain ⟨_,_,get,final⟩ := bindRun run
      cases get
      clear run
      repeat' first | cases final | split at final
    all_goals exact ⟨rfl,rfl⟩

private theorem coverageState {t ps sp} (run : (Check.exhaustive t ps sp).run b = .ok ((),z)) :
    z = b := by
  unfold Check.exhaustive at run
  obtain ⟨result,m,read,rest⟩ := bindRun run
  have same := BodyStmt.missingState read
  cases result with
  | some => contradiction
  | none => cases rest; exact same

/-- Syntax whose scope preservation follows directly from the
checker, even under expected types and with pending name lookups. -/
inductive ScopeValue : SExpr → Prop where
  | bool {x s} : ScopeValue (.mk (.bool x) s)
  | path {p s} : ScopeValue (.mk (.path p) s)
  | generic {p args member s} : ScopeValue (.mk (.genericPath p args member) s)
  | self {s} : ScopeValue (.mk .selfValue s)
  | field {e f s} : ScopeValue e → ScopeValue (.mk (.field e f) s)
  | component {e i pos s} : ScopeValue e → ScopeValue (.mk (.component e i pos) s)
  | tuple {xs s} : (∀ e ∈ xs, ScopeValue e) → ScopeValue (.mk (.tuple xs) s)
  | struct {p args gs base s} :
      (∀ {x e}, (x,some e) ∈ gs → ScopeValue e) →
      (∀ {e}, base = some e → ScopeValue e) →
      ScopeValue (.mk (.struct p args gs base) s)
  | match_ {e xs s} : ScopeValue e →
      (∀ {i : Nat} {p body pos}, xs[i]? = some (.mk p body pos) → ScopeValue body) →
      ScopeValue (.mk (.match_ e xs) s)

private theorem listScope {xs ws vs} (items : BodyExpr.Items d b xs ws z vs)
    (keep : ∀ e ∈ xs, ∀ {a t r y}, (Check.exprAt d e t).run a = .ok (r,y) → Scope a y) :
    Scope b z := by
  induction items with
  | nil => exact ⟨rfl,rfl⟩
  | cons expr _ ih =>
    exact (keep _ (by simp) expr).trans (ih (fun _ mem => keep _ (List.mem_cons_of_mem _ mem)))

private theorem scopeRun (shape : ScopeValue e)
    (expr : (Check.exprAt d e w).run b = .ok (v,z)) : Scope b z := by
  induction shape generalizing b d w v z
  all_goals
    obtain ⟨i,r,u,dep,trace⟩ := BodyExpr.traceExpr expr
    obtain ⟨state,inner,meet,actual⟩ := trace.continuation
    refine Scope.trans ?_ ((afterInner trace.body inner).trans (afterExpected meet))
    have run := trace.body
    have positive : i ≠ 0 := by
      intro eq
      rw [eq,Check.exprBodyAt] at run
      contradiction
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive
  case bool => rw [Check.exprBodyAt.eq_def] at run; cases run; exact ⟨rfl,rfl⟩
  case path =>
    rw [Check.exprBodyAt.eq_def] at run
    exact pathScope run
  case generic => exact genericScope run
  case self =>
    have yes := (BodyExpr.selfRun run).1
    rw [Check.exprBodyAt.eq_def] at run
    simp only [Expr.k,StateT.run_bind,StateT.run_get,pure_bind,yes] at run
    cases run
    exact ⟨rfl,rfl⟩
  case field ih =>
    obtain ⟨_,_,_,_,_,base,_,_,stored|derived⟩ := fieldRun run
    · obtain ⟨_,_,_,rfl⟩ := stored
      exact ih base
    · obtain ⟨_,_,_,note⟩ := derived
      exact (ih base).trans (noteScope note)
  case component ih =>
    obtain ⟨_,_,base,_,_⟩ := BodyExpr.componentRun run
    exact ih base
  case tuple ih =>
    obtain ⟨_,items,_⟩ := BodyExpr.tupleRun run
    exact listScope items (fun x mem => ih x mem)
  case struct values spread =>
    rw [Check.exprBodyAt.eq_def] at run
    dsimp only [Expr.k] at run
    cases i with
    | zero => rw [Check.structExprAt] at run; contradiction
    | succ d =>
      exact (structChecks run).1.scope (fun mem _ => values mem) (fun eq _ => spread eq)
  case match_ scrutinee arms =>
    obtain ⟨_,_,_,_,_,_,expr,picked,rows,cover,_⟩ := valueMatchTrace run
    rw [coverageState cover]
    rw [picked.state] at rows
    exact (scrutinee expr).trans (rows.scope (fun hit _ => arms hit))

/-- A checked visit ending in one of these forms preserves the
entire body and owner, including after the expected-type write. -/
theorem ScopeValue.preserves {st : St} {rs : BodyLimits.RequestRoots st} {Γ : TyEnv}
    {c : Cx} {τ : Ty} {fuel : Nat}
    (shape : ScopeValue e) (here : Visit rs d b e w r m v z fuel Γ c τ) :
    z.body = b.body ∧ z.within = b.within :=
  scopeRun shape here.effective

def PendingScope (e : SExpr) (a y : St) : Prop :=
  ¬ScopeValue e → y.body = a.body

theorem closePrefix {st : St} {rs : BodyLimits.RequestRoots st} {Γ : TyEnv}
    {c : Cx} {xs : List SExpr} {fuel : Nat}
    (other : PreservesTuplePrefix rs Γ c d b xs w fuel PendingScope) :
    PreservesTuplePrefix rs Γ c d b xs w fuel := by
  intro pre e t rest vs a i p m v y σ pos next checked dep visit
  by_cases form : ScopeValue e
  · exact form.preserves visit
  · exact ⟨other pos next checked dep visit form,
      congrArg BodyHistory.Slots.Mode.within (exprMode visit.effective)⟩

/-- The shared checker effect restores both lexical components at
every successful expression, including probes and conversions. -/
theorem expressionScope (d : Nat) (e : SExpr) (w : Option Check.Ty) :
    KeepsScope (Check.exprAt d e w) := by
  intro a val y run
  have effect := BodyExpr.exprPreserves run
  exact ⟨effect.1,effect.2.2.1⟩

theorem tuplePrefixScope {st : St} {rs : BodyLimits.RequestRoots st}
    {Γ : TyEnv} {c : Cx} {xs : List SExpr} {fuel : Nat} :
    PreservesTuplePrefix rs Γ c d b xs w fuel := by
  intro pre x t rest vs a i p u val y σ _ _ _ _ visit
  exact expressionScope _ _ _ visit.effective

theorem fieldScopes (d : Nat) (gs : Families.Records.Entries) : FieldScopes d gs :=
  fun _ _ => expressionScope _ _ _

theorem Construction.checkedScope {p args gs base}
    (run : Construction d b p args gs w base v z) :
    z.body = b.body ∧ z.within = b.within :=
  run.scope (fieldScopes d gs) (fun _ _ => expressionScope _ _ _)

theorem RowChecks.checkedLocalShort {p args a fs gs x} {f : Check.Field} {c : Cx} {τ : Ty}
    (rows : RowChecks d fs a gs m) (start : RowStart d p args b a)
    (first : fs.find? (·.name == f.name) = some f)
    (found : gs.find? (·.1.text == f.name) = some (x,none))
    (layout : c.lay f.ty = .ok τ) (direct : LocalShort b f) :
    Short b c x f τ :=
  rows.localShort start.scope.1 (fieldScopes d gs) first found layout direct

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
