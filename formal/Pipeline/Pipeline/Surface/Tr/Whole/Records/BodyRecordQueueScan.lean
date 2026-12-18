import Pipeline.Surface.Tr.Whole.Records.BodyRecordMatchScan
import Pipeline.Surface.Tr.Whole.Records.BodyRecordQueues

/-! F0019, #440. The ordered scan can stop after a wildcard or
a whole-value binder. The translator can only advance on an actual
conditional result, so it never skips past that stopping point. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open BodyLayout (ArmPlan PatternIssue PatternFields)
open BodyLimits (ScanCx)
open BodyStmt (scanCx)

variable {Φ : FnTyEnv} {σ : Ty} {input : Open Φ σ} {sc : ScanCx} {c cx : Cx}
  {t : Check.Ty} {s pos : Span} {k n : Nat} {xs queue rest : Arms} {p : Pattern} {body : SExpr}

private theorem conditionalCtor {path : Path} {r : PRes Φ}
    (hit : matchPat .testing k cx (.mk (.path path) pos) t σ input = .ok r)
    (test : r.isTrue = false) : (cx.lookupCtor t path).isNone = false := by
  cases found : cx.lookupCtor t path with
  | some => rfl
  | none =>
    cases k with
    | zero => rw [matchPat] at hit; contradiction
    | succ k =>
      simp only [matchPat,ctorOf,found,pure,Except.pure,Bind.bind,Except.bind] at hit
      split at hit <;> first | contradiction | cases hit; contradiction

private theorem orderedHead (sc : ScanCx) (s : Span) (t : Check.Ty) (k : Nat)
    (body : SExpr) (pos : Span) (rest : Arms) (single : ∀ ps z, p ≠ Pattern.mk (.or ps) z) :
    ∃ tail, ArmPlan.ordered sc s t (k+1) (.mk p body pos :: rest) =
      .test k p (.arm k body tail) := by
  obtain ⟨kind,z⟩ := p
  cases kind <;> first | exact False.elim (single _ _ rfl) | exact ⟨_,rfl⟩

private theorem orderedNext {r : PRes Φ} (s : Span) (body : SExpr) (pos : Span) (rest : Arms)
    (same : sc.toCx = scanCx cx) (single : ∀ ps z, p ≠ Pattern.mk (.or ps) z)
    (hit : matchPat .testing k cx p t σ input = .ok r) (test : r.isTrue = false) :
    ArmPlan.ordered sc s t (k+1) (.mk p body pos :: rest) =
      .test k p (.arm k body (ArmPlan.ordered sc s t k rest)) := by
  obtain ⟨kind,z⟩ := p
  cases kind <;> try rfl
  case or => exact False.elim (single _ _ rfl)
  case wild =>
    cases k <;> rw [matchPat] at hit
    · contradiction
    cases hit
    contradiction
  case path path =>
    have no : (sc.toCx.lookupCtor t path).isNone = false := by
      rw [same]
      exact conditionalCtor (cx := cx) hit test
    simp only [ArmPlan.ordered,no,Bool.and_false,Bool.false_eq_true,↓reduceIte]

/-- Expansion consumes fuel without a test. Moving to the next arm
requires a conditional translation of the current pattern. -/
private theorem QueueAt.lift (path : QueueAt cx t input n xs k queue)
    (same : sc.toCx = scanCx cx) (P : ArmPlan → Prop)
    (prior : ∀ m q e tail, P tail → P (.test m q (.arm m e tail)))
    (here : P (ArmPlan.ordered sc s t k queue)) :
    P (ArmPlan.ordered sc s t n xs) := by
  induction path with
  | start => exact here
  | expand _ ih => exact ih here
  | @next m q e z tail r _ single hit test ih =>
    apply ih
    rw [orderedNext s e z tail same single hit test]
    exact prior _ _ _ _ here

theorem QueueAt.reaches
    (path : QueueAt cx t input n xs (k+1) (.mk p body pos :: rest))
    (same : sc.toCx = scanCx cx) (single : ∀ ps z, p ≠ Pattern.mk (.or ps) z) :
    ArmPlan.Reaches (ArmPlan.ordered sc s t n xs) k body := by
  refine path.lift (s := s) same (fun a => ArmPlan.Reaches a k body)
    (fun _ _ _ _ more => .test (.arm more)) ?_
  obtain ⟨_,eq⟩ := orderedHead sc s t k body pos rest single
  rw [eq]
  exact .test .here

private theorem scannedFields {b : Bool} {kind : PatternKind} {pairs}
    (fs : PatternFields c b t kind k pairs) : PatternFields (scanCx c) b t kind k pairs := by
  cases fs with
  | bare found => exact .bare found
  | tuple => exact .tuple
  | positional found => exact .positional found
  | named found => exact .named found

private theorem scannedIssue {b : Bool} {loc reason}
    (why : PatternIssue c b k t p loc reason) : PatternIssue (scanCx c) b k t p loc reason := by
  induction why with
  | spent => exact .spent
  | bits => exact .bits
  | alternative => exact .alternative
  | binding binds => exact .binding binds
  | positional miss => exact .positional miss
  | named test miss => exact .named test miss
  | fields fs short => exact .fields (scannedFields fs) short
  | child fs hit _ ih => exact .child (scannedFields fs) hit ih

/-- Preserve the exact location and named limit of a failed pattern
or empty budget through earlier tests in the ordered plan. -/
theorem QueueLimit.issue {loc tag}
    (why : QueueLimit c s cx t input n xs loc tag)
    (source : sc.toCx = scanCx c) (same : sc.toCx = scanCx cx) :
    ArmPlan.Issue sc t (ArmPlan.ordered sc s t n xs) loc (.limit tag) := by
  cases why with
  | spent path =>
    exact path.lift (s := s) same (fun a => ArmPlan.Issue sc t a s (.limit .bodyFuel))
      (fun _ _ _ _ more => .test (.arm more)) .spent
  | @pattern m q e z tail problem loc tag path single _ _ _ problemAt =>
    refine path.lift (s := s) same (fun a => ArmPlan.Issue sc t a loc (.limit tag))
      (fun _ _ _ _ more => .test (.arm more)) ?_
    obtain ⟨_,eq⟩ := orderedHead sc s t m e z tail single
    rw [eq]
    exact .pattern (by rw [source]; exact scannedIssue problemAt)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
