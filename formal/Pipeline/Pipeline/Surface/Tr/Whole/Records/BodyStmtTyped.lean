import Pipeline.Surface.Tr.Whole.Records.BodyStmtOrder
import Pipeline.Surface.Tr.Whole.Records.BodyTypedChain

/-! F0019, #440. Subtraction, union, intersection and concatenation
preserve the left layout, including normalization of sibling types. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Binary
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyLimits (Scanned ScanCx)
open BodyLimits.Failure (visit expected charge valueSite)
open BodyLayout ValueOperands
open BodyExpr (NumericRead)
open BodyLayout.Operand.Chain (Typed)
open BodyHistory (bindRun)
open Front (lay layDepth)

variable {st b z u : St} {Γ : TyEnv} {c : Cx} {q : ScanCx} {d n i : Nat}
  {v y p h : V} {σ τ : Ty} {w : Option Check.Ty} {s : Span}
  {x l r : SExpr} {op : BinaryOp} {mark : Option (Nat × Nat × Nat)}

inductive Allowed : BinaryOp → Ty → Prop where
  | minus : Allowed .sub .int
  | diff : Allowed .sub (.set t)
  | union : Allowed .union (.set t)
  | intersect : Allowed .intersect (.set t)
  | append : Allowed .concat (.seq t)
  | bvSub : Allowed .sub (.bv sign width)
  | bvOr : Allowed .union (.bv sign width)
  | bvAnd : Allowed .intersect (.bv sign width)

set_option maxHeartbeats 1800000 in
theorem typedResult (kind : Typed op)
    (run : (Check.binaryValuesAt (d+1) op p h s).run b = .ok (v,z)) :
    z = b ∧ ∀ {st σ}, lay st layDepth v.ty = some σ →
      lay st layDepth p.ty = some σ ∧ Allowed op σ := by
  rw [Check.binaryValuesAt.eq_def] at run
  cases kind <;> cases ty : p.ty <;> rw [ty] at run
  all_goals
    simp only [Check.isBv,Check.isDecimal,Check.isInt,Check.bvBinary,
      Bool.false_eq_true,↓reduceIte,pure_bind] at run
  all_goals try
    obtain ⟨_,_,fail,_⟩ := bindRun run
    obtain ⟨_,_,_,bad⟩ := bindRun fail
    contradiction
  all_goals
    repeat' first | cases run | split at run
  all_goals
    refine ⟨rfl,?_⟩
    intro st σ layout
    dsimp only at layout
    try rw [BodyExpr.siblingLayout] at layout
    refine ⟨layout,?_⟩
    first
      | obtain ⟨_,rfl,_⟩ := BodyExpr.setLayout layout; constructor
      | obtain ⟨_,rfl,_⟩ := BodyExpr.seqLayout layout; constructor
      | obtain ⟨_,_,rfl⟩ := BodyExpr.bitsLayout layout rfl; constructor
      | cases layout <;> constructor

theorem inferred (kind : Typed op) : InferredLeft op := by
  cases kind <;> simp [InferredLeft]

/-- In a flattened chain only the right operand is guaranteed to have
a read. The translator falls through to it when the left slot is empty. -/
theorem scanBits (scanner : q.toCx = scanCx { c with met := none }) :
    bits q l r = (bvAt c l.sp <|> bvAt c r.sp).isSome := by
  have same : bits q l r = [l,r].any fun v => (bvAt c v.sp).isSome := by
    unfold bits
    rw [scanner]
    apply congrArg (List.any [l,r])
    funext v
    change (match c.tyAtRec c.unit v.sp >>= lay c.st layDepth with
      | some (.bv ..) => true | _ => false) = _
    unfold bvAt
    cases c.tyAtRec c.unit v.sp >>= lay c.st layDepth with
    | none => rfl
    | some τ => cases τ <;> rfl
  rw [same]
  simp only [List.any_cons,List.any_nil,Bool.or_false]
  cases bvAt c l.sp <;> rfl

private def widthOf : Ty → Option (Signedness × IntWidth)
  | .bv sign width => some (sign,width)
  | _ => none

theorem typedTerms (kind : Allowed op σ) (scanner : q.toCx = scanCx { c with met := none })
    (rl : NumericRead c l.sp σ ∨ bvAt c l.sp = none) (rr : NumericRead c r.sp σ)
    (left : OperandTerm (bits q l r) c Γ n l σ) (right : ∃ a, trAt n .empty Γ c σ r = .ok a) :
    ∃ a, trBinary (n+1) .empty Γ c op l r = .ok ⟨σ,a⟩ := by
  have pick : (bvAt c l.sp <|> bvAt c r.sp) =
      widthOf σ := by
    unfold NumericRead at rl rr
    rcases rl with read | off
    · simp only [bvAt,read,rr]; cases σ <;> rfl
    · rw [off,bvAt,rr]; cases σ <;> rfl
  rw [scanBits scanner,pick] at left
  obtain ⟨y,rhs⟩ := right
  cases kind <;> obtain ⟨x,lhs⟩ := left <;> rw [trBinary,pick] <;> simp only [widthOf]
  all_goals simp only [lhs,rhs,Bind.bind,Except.bind,setElem,STm.at,Tm.at?,Tm.cast,↓reduceDIte,pure,Except.pure]
  all_goals exact ⟨_,rfl⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Binary
