import Pipeline.Surface.Tr.Whole.Records.BodyEndpointGuardWrite

/-! F0019, #440. Classify the first write inside a successful expression
check before a translator environment or a selected scan exists. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Early
open _root_.Surface BodyHistory
open _root_.Surface.Check (St V)
open BodyHistory.Index (extent)

/-- Keep the actual exits of nested inputs, including type domains and
let annotations. The checker may also write when it joins an if-chain
or enters another declaration during lookup. -/
inductive BodyWrite (u : Nat) (t : Span) (d : Nat) (b z : St) : Expr → Prop where
  | inputs {e} (whereAt : BinderInput u t b z e) : BodyWrite u t d b z e
  | source {e} (visit : Source u t b d) : BodyWrite u t d b z e
  | register {e n} (lt : n < d) (visit : RegistrationWrite u t n b) : BodyWrite u t d b z e
  | fallback {e n} (lt : n < d) (visit : FallbackWrite u t n b) : BodyWrite u t d b z e
  | joined {e : Expr} {rows sites last} (unit : b.cur = u) (on : b.record = true)
      (plain : (b.inMono || b.synthetic) = false)
      (chain : Conditions.Chain e rows (e.sp :: sites) last) (nested : t ∈ sites) :
      BodyWrite u t d b z e
  | guarded {x rows s} (visit : GuardInput u t d b x rows) :
      BodyWrite u t d b z (.mk (.guardedMatch x rows) s)

variable {b a z : St} {u d n : Nat} {s sp t : Span} {e x f : Expr} {args : List Arg}
  {w : Option Check.Ty} {v : V} {p : _root_.Surface.Path}

theorem BodyWrite.child (visit : ChildWrite u t b z e x) : BodyWrite u t d b z e :=
  .inputs (.inl (.child visit))

private theorem probe (lt : n < d) (visit : ProbeWrite u t n b z e x) : BodyWrite u t d b z e := by
  rcases visit with src | reg | ⟨_,_,_,_,_,_,child⟩
  · exact .source (src.more (Nat.le_of_lt lt))
  · exact .register lt reg
  exact .child child

private theorem predicate (hit : Written u t b z) (valid : Valid b)
    (name : Check.pathText p = "enabled" ∨ Check.pathText p = "steps_to")
    (body : (Check.exprBodyAt (d+2) (.mk (.call (.mk (.path p) sp) args) s) w).run b = .ok (v,z)) :
    BodyWrite u t (d+1) b z (.mk (.call (.mk (.path p) sp) args) s) := by
  cases d with
  | zero =>
    rw [Check.exprBodyAt.eq_def] at body
    dsimp only [Expr.k] at body
    rcases name with enabled | steps
    · obtain ⟨_,_,_,_,_,call,_⟩ := ActionPredicate.enabled enabled body
      rw [Check.actionCallAt] at call; contradiction
    obtain ⟨_,_,_,_,_,_,_,_,_,call,_⟩ := ActionPredicate.steps steps body
    rw [Check.actionCallAt] at call; contradiction
  | succ d =>
    rcases name with enabled | steps
    · obtain ⟨_,_,_,visit⟩ := hit.enabledInputs valid enabled body
      exact probe (by omega) visit
    obtain ⟨_,_,_,_,_,visit | target⟩ := hit.stepsInputs valid steps body
    · exact probe (by omega) visit
    exact .child target

private theorem call (hit : Written u t b z) (valid : Valid b) (good : Index.Good (extent b) w)
    (body : (Check.exprBodyAt (d+1) (.mk (.call f args) s) w).run b = .ok (v,z)) :
    BodyWrite u t d b z (.mk (.call f args) s) := by
  cases d with
  | zero =>
    rw [Check.exprBodyAt.eq_def] at body
    dsimp only [Expr.k] at body
    rw [Check.callExprAt] at body; contradiction
  | succ d =>
    by_cases action : ActionPredicate.Form (.call f args)
    · cases action with
      | predicate name => exact predicate hit valid name body
    cases ValueRecording.callBodyForm body action with
    | ordinary enabled steps =>
      rcases hit.namedInputs valid good enabled steps body with ⟨_,le,alias⟩ | ⟨_,_,child⟩
      · exact .source ((alias.source (.refl b)).more (by omega))
      exact .child child
    | specialized =>
      rcases hit.genericInputs valid body with src | reg | ⟨_,_,child⟩
      · exact .source (src.more (Nat.le_succ _))
      · exact .register (Nat.lt_succ_self _) reg
      exact .child child

private theorem method {name} (hit : Written u t b z) (valid : Valid b)
    (body : (Check.exprBodyAt (d+1) (.mk (.method x name args) s) w).run b = .ok (v,z)) :
    BodyWrite u t d b z (.mk (.method x name args) s) := by
  cases d with
  | zero =>
    rw [Check.exprBodyAt.eq_def] at body
    dsimp only [Expr.k] at body
    rw [Check.methodExprAt] at body; contradiction
  | succ d =>
    rcases hit.methodInputs valid body with recv | reg | fallback | ⟨_,_,child⟩
    · exact .child recv
    · exact .register (Nat.lt_succ_self _) reg
    · exact .fallback (Nat.lt_succ_self _) fallback
    exact .child child

private theorem literal {kind xs} (hit : Written u t b z) (valid : Valid b)
    (good : Index.Good (extent b) w) (form : Operand.Elements kind xs)
    (body : (Check.exprBodyAt (d+1) (.mk kind s) w).run b = .ok (v,z)) :
    BodyWrite u t d b z (.mk kind s) := by
  obtain ⟨_,_,child⟩ := hit.literalInputs valid form good body
  exact .child child

private theorem scalarLeaf {kind} (hit : Written u t b z) (form : ScalarLeaf kind)
    (body : (Check.exprBodyAt (d+1) (.mk kind s) w).run b = .ok (v,z)) :
    BodyWrite u t d b z (.mk kind s) :=
  (hit.changed (form.unchanged body)).elim

/-- Dispatch on the checker body, before the expression wrapper writes
its own type. A standalone try is rejected even though an action let
can check its operand. Guarded matches can succeed outside actions. -/
theorem Written.bodyWrite (hit : Written u t b z) (valid : Valid b)
    (good : Index.Good (extent b) w)
    (body : (Check.exprBodyAt (d+1) e w).run b = .ok (v,z)) :
    BodyWrite u t d b z e := by
  cases e with | mk kind s =>
  cases kind with
  | bool => exact scalarLeaf hit .boolean body
  | int => exact scalarLeaf hit .integer body
  | floatLit => exact scalarLeaf hit .decimal body
  | charLit => exact scalarLeaf hit .character body
  | strLit => exact scalarLeaf hit .string body
  | bitVec => exact scalarLeaf hit .bits body
  | selfValue => exact scalarLeaf hit .receiver body
  | path => exact .source (hit.pathInputs valid (.refl _) good .plain body)
  | genericPath => exact .source (hit.pathInputs valid (.refl _) good .generic body)
  | tuple => exact literal hit valid good .tuple body
  | set => exact literal hit valid good .set body
  | seq => exact literal hit valid good .seq body
  | map => exact literal hit valid good .map body
  | setOf y bs g => exact .inputs (hit.collectionInputs (seq := false) (e := y) (bs := bs)
      (g := g) valid good body)
  | seqOf y bs g => exact .inputs (hit.collectionInputs (seq := true) (e := y) (bs := bs)
      (g := g) valid good body)
  | mapOf => exact .inputs (hit.mapInputs valid good body)
  | quant => exact .inputs (hit.quantifiedInputs valid body)
  | block => exact .inputs (.inl (hit.block valid good body))
  | if_ =>
    rcases hit.conditional valid good body with input | ⟨unit,on,plain,_,_,_,chain,nested⟩
    · exact .inputs (.inl input)
    exact .joined unit on plain chain nested
  | match_ =>
    rcases hit.matchInputs valid good body with scrut | ⟨_,_,_,_,child⟩ | ⟨_,le,alias⟩
    · exact .child scrut
    · exact .child child
    exact .source ((alias.source (.refl b)).more (by omega))
  | guardedMatch => exact .guarded (hit.guardedInputs valid good body)
  | struct =>
    rcases hit.recordInputs valid good body with src | ⟨_,_,child⟩
    · exact .source src
    exact .child child
  | call => exact call hit valid good body
  | method => exact method hit valid body
  | field => exact .child (hit.fieldInput valid body)
  | component => exact .child (hit.singleInput valid .component body)
  | unary => exact .child (hit.singleInput valid .unary body)
  | index => exact (hit.indexInputs valid body).elim BodyWrite.child BodyWrite.child
  | range => exact (hit.rangeInputs valid body).elim BodyWrite.child BodyWrite.child
  | binary =>
    obtain ⟨_,_,child⟩ := hit.binary valid good body
    exact .child child
  | hole => exact (NonValue.hole.bodyImpossible body).elim
  | any => exact (NonValue.any.bodyImpossible body).elim
  | random => exact (NonValue.random.bodyImpossible body).elim
  | within => exact (NonValue.within.bodyImpossible body).elim
  | closure => exact (NonValue.closure.bodyImpossible body).elim
  | lambda => exact (NonValue.lambda.bodyImpossible body).elim
  | try_ => rw [Check.exprBodyAt.eq_def] at body; contradiction

/-- The two declaration passes supply full checks. Nested visits can
also stop at the intrinsic result. Retain the body exit in either case. -/
def FirstWrite (u : Nat) (t : Span) (d : Nat) (b z : St) (e : Expr) (w : Option Check.Ty) : Prop :=
  ∃ raw a m, (Check.exprBodyAt (d+1) e w).run b = .ok (raw,a) ∧
    (Check.exprInnerAt (d+2) e w).run b = .ok (raw,m) ∧
    (m = z ∨ ∃ v, (Check.expectedV e raw w).run m = .ok (v,z)) ∧
    (RootWrite u t b a m e raw ∨ BodyWrite u t d b a e)

theorem Written.firstWrite (hit : Written u t b z) (valid : Valid b)
    (good : Index.Good (extent b) w) (run : ValueRun (d+1) b e w z) :
    FirstWrite u t d b z e w := by
  obtain ⟨_,_,_,body,inner,last,cut⟩ := hit.value run
  exact ⟨_,_,_,body,inner,last,cut.symm.imp_right (fun child => child.bodyWrite valid good body)⟩

theorem declarationFirstWrite {g m st} {hist : History g m st} {rs : BodyLimits.RequestRoots st}
    (phases : Phases hist) (selected : BodyLimits.roots st = .ok rs)
    (used : phases.declared.tyAt.get? (u,t.lo,t.hi) ≠ none) :
    ∃ d b z e w v, d+3 ≤ checkDepth ∧ Valid b ∧ Index.Good (extent b) w ∧
      (Check.exprAt (d+3) e w).run b = .ok (v,z) ∧ FirstWrite u t d b z e w := by
  obtain ⟨_,_,_,_,_,_,le,valid,good,run,hit⟩ := expressionWriter phases selected used
  obtain ⟨d,_,_,rfl,trace⟩ := BodyExpr.traceExpr run
  cases d with
  | zero =>
    have impossible := trace.body
    rw [Check.exprBodyAt] at impossible; contradiction
  | succ d =>
    exact ⟨d,_,_,_,_,_,le,valid,good,run,hit.firstWrite valid good ⟨_,.inl run⟩⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Early
