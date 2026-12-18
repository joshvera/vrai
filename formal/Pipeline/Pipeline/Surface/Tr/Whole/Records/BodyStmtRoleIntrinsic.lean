import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleGeneric

/-! F0019, #440. The final type stamp and conversion keep both source
checks. Only the intrinsic expression needs a recursive role walk. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory (bindRun okBind)
open BodyHistory.RecordingFrame BodyHistory.Slots

variable {c : Cx} {sp : Span} {k : Focus} {d : Nat} {b a m z : St} {e : SExpr}
  {raw v : V} {w : Option Check.Ty}

private theorem Ready.same (src : Ready c k a)
    (names : z.names = a.names) (consts : z.consts = a.consts)
    (structs : z.genericStructs = a.genericStructs) (types : z.genericTypes = a.genericTypes)
    (impls : z.genericImpls = a.genericImpls) (builtin : z.builtinImpls = a.builtinImpls)
    (model : z.model = a.model) (specs : z.specs = a.specs)
    (calls : z.callables = a.callables) (units : z.units = a.units)
    (mode : Mode.ofState z = Mode.ofState a) : Ready c k z := by
  refine ⟨⟨src.1.sources.same names consts structs types impls builtin model specs calls units,
    mode.trans src.1.mode⟩,?_⟩
  intro pos h
  have q := src.2 pos h
  constructor
  · rw [names]; exact q.names
  · rw [consts]; exact q.consts
  · rw [structs]; exact q.structs
  · rw [types]; exact q.types
  · rw [impls]; exact q.impls
  · rw [builtin]; exact q.builtin
  · rw [model]; exact q.model
  · rw [specs]; exact q.specs
  · rw [calls]; exact q.calls
  · rw [units]; exact q.files

set_option maxHeartbeats 1200000 in
theorem Ready.stamp (src : Ready c k a)
    (body : (Check.exprBodyAt d e w).run b = .ok (raw,a))
    (run : (Check.exprInnerAt (d+1) e w).run b = .ok (raw,m)) : Ready c k m := by
  rw [Check.exprInnerAt,StateT.run_bind,body,okBind] at run
  repeat' first
    | simp only [StateT.run_bind,StateT.run_get,StateT.run_set,StateT.run_pure,
        pure_bind,Check.unit] at run
    | split at run
    | cases run
  all_goals exact src.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem Ready.expected (src : Ready c k m)
    (run : (Check.expectedV e raw w).run m = .ok (v,z)) : Ready c k z := by
  cases w with
  | none => cases run; exact src
  | some t =>
    have ok := (BodyExpr.expectedResult run).1 t rfl
    simp only [Check.expectedV,ok,Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte] at run
    simp only [Check.expectTy,ok,↓reduceIte,pure_bind] at run
    split at run <;> split at run <;> (try split at run)
    all_goals try solve | cases run
    all_goals
      obtain ⟨_,_,read,last⟩ := bindRun run
      cases read
      repeat' first | cases last | split at last
    all_goals exact src.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- Name resolution can set a clash flag and update ordinary or
specialized name tables. It cannot change a binding observation. -/
theorem SiteWalk.note (pos r) : SiteWalk c sp k (Check.noteRes pos r) := by
  intro b x z run src
  let save := { b with resAt := z.resAt, monoRes := z.monoRes, resClash := z.resClash }
  have same : save = z := by
    simp only [Check.noteRes,StateT.run_bind,StateT.run_get,pure_bind] at run
    repeat' first | split at run | (cases run; rfl)
  refine ⟨?_,unchanged run (by rw [← same])⟩
  rw [← same]
  exact src.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- A negative fixed-width literal can finish at the width probe.
All other successful unary operations visit the operand once. -/
theorem SiteWalk.unary {op loc} (operand : SiteWalk c sp k (Check.exprAt d e none)) :
    SiteWalk c sp k (Check.exprBodyAt (d+1) (.mk (.unary op e) loc) w) := by
  rw [Check.exprBodyAt.eq_def]
  dsimp only [_root_.Surface.Expr.k]
  split
  split
  apply SiteWalk.bind
  · apply atSite
    apply Walks.fromEmpty
    intro start
    exact Prefix.bvWant _ _ _
  intro opt
  cases opt
  case some => exact SiteWalk.ret _
  all_goals
    apply SiteWalk.bind operand
    intro _
    apply atSite
    apply Walks.fromEmpty
    intro start
    recording_pattern

/-- These forms inspect their context without entering a new expression,
pattern or declaration. Successful self reads still require the receiver. -/
def Recursive (kind : _root_.Surface.ExprKind) : Prop :=
  match kind with
  | .bool _ | .int _ | .floatLit _ | .charLit _ | .strLit _ | .bitVec _ | .hole | .selfValue => False
  | _ => True

theorem baseBody (simple : ¬ Recursive e.k) :
    SiteWalk c sp k (Check.exprBodyAt d e w) := by
  cases d with
  | zero => intro _ _ _ run; rw [Check.exprBodyAt.eq_def] at run; contradiction
  | succ d =>
    apply atSite
    apply Walks.fromEmpty
    intro start
    rw [Check.exprBodyAt.eq_def]
    dsimp only
    cases form : e.k <;> rw [form] at simple <;> try exact False.elim (simple trivial)
    all_goals dsimp only; recording_pattern

def Intrinsic (c : Cx) (sp : Span) (k : Focus) (d : Nat) (e : SExpr)
    (w : Option Check.Ty) : Prop :=
  Recursive e.k → ∀ i, d = i+2 → SiteWalk c sp k (Check.exprBodyAt i e w)

theorem Intrinsic.body {i} (calls : Intrinsic c sp k d e w) (eq : d = i+2) :
    SiteWalk c sp k (Check.exprBodyAt i e w) := by
  by_cases next : Recursive e.k
  · exact calls next i eq
  · exact baseBody next

theorem Intrinsic.inner (calls : Intrinsic c sp k (d+1) e w) :
    SiteWalk c sp k (Check.exprInnerAt d e w) := by
  intro b y z run start
  cases d with
  | zero => rw [Check.exprInnerAt] at run; contradiction
  | succ d =>
    obtain ⟨a,body⟩ := BodyExpr.innerRun run
    obtain ⟨src,pre⟩ := calls.body rfl body start
    exact ⟨src.stamp body run,.seq pre (stampInterval body run)⟩

theorem Intrinsic.walk (calls : Intrinsic c sp k d e w) :
    SiteWalk c sp k (Check.exprAt d e w) := by
  intro b v z run start
  obtain ⟨i,raw,a,eq,trace⟩ := BodyExpr.traceExpr run
  obtain ⟨m,inner,meet,_⟩ := trace.continuation
  obtain ⟨src,pre⟩ := calls.body eq trace.body start
  exact ⟨(src.stamp trace.body inner).expected meet,.seq pre (.finish trace inner meet trivial)⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed
