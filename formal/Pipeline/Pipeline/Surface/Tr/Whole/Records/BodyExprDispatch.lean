import Pipeline.Surface.Tr.Whole.Records.BodyRecordingIntrinsic
import Pipeline.Surface.Tr.Whole.Records.BodyValueTail

/-! F0019, #440. One induction over expression checker fuel for both
ordinary slots, including the checks entered from formula bodies. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr.Ordinary
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory BodyHistory.Slots BodyHistory.RecordingFrame

variable {pol : Policy} {a : Address} {k : Focus} {n : Nat}

private theorem impossibleValue {kind pos w} (form : BodyLayout.NonValue kind) :
    Walks pol k (Check.exprBodyAt n (.mk kind pos) w) := by
  intro _ _ _ run
  exact False.elim (form.bodyImpossible run)

theorem conditionalOperands {test yes other pos w}
    (ih : Below pol k.key n) (ok : Passive pol) (values : ValueRules pol k.key)
    (src : Good k (_root_.Surface.Expr.mk (.if_ test yes other) pos)) :
    Walks pol k (Check.exprBodyAt (n+1) (.mk (.if_ test yes other) pos) w) := by
  cases other with
  | none => exact impossibleValue .if_
  | some other =>
    rw [Check.exprBodyAt.eq_def]
    change Walks pol k (Check.ifExprAt n (.mk (.if_ test yes (some other)) pos) w)
    cases n with
    | zero => rw [Check.ifExprAt.eq_def]; exact Walks.failure _
    | succ d =>
      have calls := BlockCalls.ofBelow (k := k) ih ok values
      exact Walks.ifExprAt (calls.expr d (by omega))
        (calls.value ok (by omega)) values src.ofExpr

/-- The induction hypothesis ranges over all recording modes, so a
nested declaration can change the caller without changing the slot. -/
theorem intrinsic (ok : Passive pol) (values : ValueRules pol a) : Intrinsic pol a := by
  apply intrinsicOfStep
  rintro n _ ih mode ⟨kind,pos⟩ w src
  cases kind with
  | bool | int | floatLit | charLit | strLit | bitVec | selfValue =>
    apply Walks.fromEmpty
    intro s
    rw [Check.exprBodyAt.eq_def]
    dsimp only [_root_.Surface.Expr.k,_root_.Surface.Expr.sp]
    recording_pattern
  | hole => exact impossibleValue .hole
  | any => exact impossibleValue .any
  | random => exact impossibleValue .random
  | within => exact impossibleValue .within
  | lambda => exact impossibleValue .lambda
  | closure => exact impossibleValue .closure
  | try_ => rw [Check.exprBodyAt.eq_def]; exact Walks.failure _
  | genericPath => exact genericReference ih ok values src.ofExpr
  | path => exact pathReference ih ok values
  | tuple => exact tupleOperands ih values src
  | set => exact setOperands ih values src
  | seq => exact sequenceOperands ih values src
  | map => exact mapOperands ih values src
  | setOf e bs g => exact Walks.filtered false (value := e) (bs := bs) (filter := g) ih ok values src
  | seqOf e bs g => exact Walks.filtered true (value := e) (bs := bs) (filter := g) ih ok values src
  | mapOf => exact Walks.mapBody ih ok values src
  | struct => exact structOperands ih ok values src.ofExpr
  | call => exact callOperands ih ok values src.ofExpr
  | method => exact methodOperands ih ok values src.ofExpr
  | field => exact fieldReference ih ok values src
  | component => exact componentReference ih values src
  | index => exact indexReference ih values src
  | unary => exact unaryOperand ih values src
  | binary => exact binaryOperands ih values src
  | range => exact rangeOperands ih values src
  | if_ => exact conditionalOperands ih ok values src
  | match_ => exact plainMatchOperands ih ok values src
  | guardedMatch => exact guardedMatchOperands ih ok values src
  | quant => exact Walks.quantified ih ok values src
  | block b =>
    have calls := BlockCalls.ofBelow (k := ⟨a,mode⟩) ih ok values
    rw [Check.exprBodyAt.eq_def]
    exact calls.value ok (Nat.le_refl _) b w src.ofExpr.takeExprKind_block

/-- An overlapping formula-shaped queued method cannot supply an
ordinary recording at either protected address. -/
theorem absentFallback {st : St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    (selected : BodyLimits.roots st = .ok rs) (state : c.st = st) :
    SkippedWrites rs c ∧ BooleanFallback rs c := by
  have values := fun u sp => pairValues (a := ⟨u,none,sp,none,none⟩) rfl
  have bodies := fun u sp => intrinsic passive (values u sp)
  exact fallbackWrites selected state bodies fun u sp =>
    intrinsicBranches passive (values u sp) (bodies u sp)

/-- The coverage of reached sites is the same premise as for
range recording. Neither skipped prefix needs a separate write law. -/
theorem flatRecordings {st : St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    (selected : BodyLimits.roots st = .ok rs) (sites : VisitSites rs c) (state : c.st = st) :
    FlatBoolean rs c ∧ FlatArithmetic rs c := by
  obtain ⟨types,coercions⟩ := absentFallback selected state
  exact ⟨booleanOfWrites selected sites state coercions,flatOfWrites selected sites types⟩

/-- A typed fold skips both the effective type and coercion
recordings of each intermediate left node. -/
theorem typedRecordings {st : St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    (selected : BodyLimits.roots st = .ok rs) (sites : VisitSites rs c) (state : c.st = st) :
    FlatTyped rs c := by
  intro i b op l r sp w n v z path kind _
  have vacant := VisitSites.typed sites selected path kind
  have absent : c.tyAtRec c.unit sp = none := by
    apply vacant.untyped
    intro _ overlap
    rw [state] at overlap ⊢
    have frames := ordinaryFrames st fun u pos =>
      let values := pairValues (a := ⟨u,none,pos,none,none⟩) rfl
      RecordingFrame.Rules.ofIntrinsic passive values (intrinsic passive values)
    exact overlap.absent selected (.inl rfl) frames.1
  exact ⟨vacant.uncoerced absent,by rw [bvAt,absent]; rfl⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr.Ordinary
