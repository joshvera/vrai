import Pipeline.Surface.Tr.Whole.Records.BodyExprConstantRegion
import Pipeline.Surface.Tr.Whole.Records.BodyExprImmediate
import Pipeline.Surface.Tr.Whole.Records.BodyExprIndices
import Pipeline.Surface.Tr.Whole.Records.BodyStmtEquality

/-! F0019, #440. Arithmetic constant operands use their actual checker
intervals, even when the first source operand was checked last. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots
open BodyLayout BodyLayout.Operand
open BodyLimits (ScanCx)

variable {q : ScanCx} {a b z : St} {d : Nat} {x l r : SExpr}
  {w : Option Check.Ty} {v : V} {s : Span} {op : _root_.Surface.BinaryOp} {τ : Ty} {t : Check.Ty}

local notation "walk" => BodyLimits.Occurrence.visit

/-- The occurrence walk remains in source order. Apply the right
interval before the protected left slot and the left interval after
the protected right slot. -/
theorem ConstantRegion.reverse {full} (reg : ConstantRegion q b z x full) (pair : Pair l r x)
    (first : Interval b a r) (last : Interval a z l) :
    ConstantRegion q a z l true ∧ ConstantRegion q b a r true := by
  obtain ⟨left,right⟩ := reg.slots.reverse pair first last
  refine ⟨⟨left,?_⟩,⟨right,?_⟩⟩
  · intro y cost _ keep
    have both : ∀ n, Cost y.sp (walk n (.expr l) >>= fun _ => walk n (.expr r)) 1 :=
      fun n => Cost.seq (cost n) growsVisit
    obtain ⟨whole,proper⟩ := pair.enclose (x := y) both
    apply reg.vacant (y := y) whole (fun _ => proper)
    rintro m (_|n) start room
    · obtain ⟨_,_,bad,_⟩ := room; contradiction
    rw [pair.walks] at room
    obtain ⟨here,away⟩ := (room.split growsAdd (both n)).2.split (cost n) growsVisit
    exact keep (first.safe (child.expr (d := n) fun _ => away.none growsVisit) start) here
  · intro y cost _ keep
    have both : ∀ n, Cost y.sp (walk n (.expr l) >>= fun _ => walk n (.expr r)) 1 :=
      fun n => Cost.seq growsVisit (cost n)
    obtain ⟨whole,proper⟩ := pair.enclose (x := y) both
    apply reg.vacant (y := y) whole (fun _ => proper)
    rintro m (_|n) start room
    · obtain ⟨_,_,bad,_⟩ := room; contradiction
    rw [pair.walks] at room
    obtain ⟨away,here⟩ := (room.split growsAdd (both n)).2.split growsVisit (cost n)
    exact last.safe (child.expr (d := n) fun _ => away.none growsVisit) (keep start here)

/-- A skipped arithmetic prefix contributes neither a width nor a
conversion. The enclosing operator can still read its right operand. -/
theorem ConstantRegion.arithmeticSkip (reg : ConstantRegion q b z (.mk (.binary op l r) s) true)
    (tree : ArithSpine op d t (d+4) b (.mk (.binary op l r) s) v z) :
    q.wantAtRec q.unit s = none ∧ bvAt q s = none := by
  have pos : ArithPrefix op (.mk (.binary op l r) s) (.mk (.binary op l r) s) :=
    .here (by cases op <;> rfl)
  obtain ⟨hit,plain⟩ := reg.vacant (y := .mk (.binary op l r) s) pos.cost (by simp)
    (fun h room => pos.preserve tree room h)
  simp only [_root_.Surface.Expr.sp] at hit
  exact ⟨plain,by rw [bvAt,hit]; rfl⟩

/-- The prefix interval uses the same expected type at each join.
It preserves any unrelated slot through both operand checks. -/
theorem TypedOp.Spine.interval (tree : TypedOp.Spine op d w b x v z)
    (good : Index.Good (Index.extent b) w) : Interval b z x :=
  ⟨tree.progress,fun state => (tree.indices ⟨state,good⟩).1,
    fun child => typedChildren tree child.ofExpr⟩

theorem ConstantRegion.typedSkip (reg : ConstantRegion q b z (.mk (.binary op l r) s) true)
    (tree : TypedOp.Spine op d w b (.mk (.binary op l r) s) v z) :
    q.wantAtRec q.unit s = none ∧ bvAt q s = none := by
  have pos : ArithPrefix op (.mk (.binary op l r) s) (.mk (.binary op l r) s) :=
    .here (by cases op <;> rfl)
  obtain ⟨hit,plain⟩ := reg.vacant (y := .mk (.binary op l r) s) pos.cost (by simp)
    (fun h room => pos.typed tree room h)
  simp only [_root_.Surface.Expr.sp] at hit
  exact ⟨plain,by rw [bvAt,hit]; rfl⟩

/-- A real visit has a layout even inside a flattened chain. In
contrast, a skipped prefix inherits its layout from the first leaf. -/
inductive ConstantNumber (q : ScanCx) : SExpr → Ty → Prop where
  | actual {d e w b z v τ} (run : (Check.exprAt d e w).run b = .ok (v,z))
      (good : Index.Good (Index.extent b) w) (reg : ConstantRegion q b z e true)
      (layout : RecordedLayout q e.sp τ) : ConstantNumber q e τ
  | flattened {op d t b l r sp v z τ} (kind : Arithmetic op)
      (tree : ArithSpine op d t (d+4) b (.mk (.binary op l r) sp) v z)
      (reg : ConstantRegion q b z (.mk (.binary op l r) sp) true)
      (layout : Front.lay q.st Front.layDepth t = some τ) :
      ConstantNumber q (.mk (.binary op l r) sp) τ

  | typedFold {op d w b l r sp v z τ} (kind : TypedOp op)
      (tree : TypedOp.Spine op d w b (.mk (.binary op l r) sp) v z)
      (good : Index.Good (Index.extent b) w)
      (infer : (w.map Check.isSetOrSeq).getD false ≠ true)
      (reg : ConstantRegion q b z (.mk (.binary op l r) sp) true)
      (layout : Front.lay q.st Front.layDepth v.ty = some τ) :
      ConstantNumber q (.mk (.binary op l r) sp) τ

theorem ConstantRegion.resultLayout (reg : ConstantRegion q b z x true)
    (run : (Check.exprAt d x w).run b = .ok (v,z))
    (lay : Front.lay q.st Front.layDepth v.ty = some τ) : RecordedLayout q x.sp τ := by
  obtain ⟨_,hit,ok⟩ := reg.read run
  unfold RecordedLayout
  rw [hit]
  exact (compatibleLayout ok).trans lay

theorem ConstantNumber.spine {full} (kind : Arithmetic op)
    (tree : ArithSpine op d t (d+4) b (.mk (.binary op l r) s) v z)
    (reg : ConstantRegion q b z (.mk (.binary op l r) s) full)
    (layout : Front.lay q.st Front.layDepth t = some τ) :
    (∃ u, scalar u = some t) ∧ ConstantNumber q l τ ∧ ConstantNumber q r τ ∧
    RecordedLayout q r.sp τ := by
  cases tree with
  | @branch _ _ a _ _ _ _ _ _ _ left right ty _ =>
    have good := wantScalar a ty
    obtain ⟨lhs,rhs⟩ := reg.split .binary (intervalSpine (arithmeticVisits left))
      (BodyLayout.Operand.interval right good)
    have hit := rhs.resultLayout right ((scalarLayout ty _).trans layout)
    refine ⟨⟨_,ty⟩,?_,.actual right good rhs hit,hit⟩
    cases left with
    | leaf _ run lt =>
      exact .actual run Index.Good.none lhs (lhs.resultLayout run ((scalarLayout lt _).trans layout))
    | branch prev run lt combine =>
      exact .flattened kind (.branch prev run lt combine) lhs layout

/-- Typed operators can also denote collection operations. Require a
scalar left operand before following the numeric result. -/
theorem TypedOp.scalarResult {p y : V} (kind : TypedOp op)
    (run : (Check.binaryValuesAt d op p y s).run b = .ok (v,z))
    (left : scalar p.ty = some t) : scalar v.ty = some t := by
  cases d with
  | zero => rw [Check.binaryValuesAt] at run; contradiction
  | succ d =>
    rw [Check.binaryValuesAt.eq_def] at run
    dsimp only at run
    cases kind <;> cases ty : p.ty <;> rw [ty] at left <;> try contradiction
    all_goals
      simp only [ty,Check.isBv,Check.bvBinary,Check.isDecimal,Check.isInt,
        Bool.false_eq_true,↓reduceIte,pure_bind] at run
      first
      | obtain ⟨_,_,fail,_⟩ := bindRun run
        obtain ⟨_,_,_,bad⟩ := bindRun fail
        contradiction
      | cases run
        first | exact left | cases left; rfl

/-- A typed operand may be visited in full or may be the
accumulator of the enclosing operator. -/
def NumericChecks (x : SExpr) : Prop :=
  ∀ {d w b v z}, (Check.exprAt d x w).run b = .ok (v,z) ∨
    (∃ op, TypedOp op ∧ TypedOp.Spine op d w b x v z) →
    ∃ t, scalar v.ty = some t

theorem NumericChecks.first {p y : V} (left : NumericChecks l)
    (pair : (TypedOp.first op d w l r).run b = .ok ((p,y),z)) :
    (w.map Check.isSetOrSeq).getD false ≠ true ∧ ∃ t, scalar p.ty = some t := by
  unfold TypedOp.first at pair
  split at pair
  · rename_i keep
    obtain ⟨_,_,lhs,_⟩ := bindRun pair
    obtain ⟨t,ty⟩ := left (.inl lhs)
    obtain ⟨_,_,_,_,trace⟩ := traceExpr lhs
    cases w with
    | none => contradiction
    | some u =>
      rw [trace.scalarExpected] at ty
      cases u <;> try contradiction
      all_goals
        rename_i elem
        cases op <;> try contradiction
        all_goals cases elem <;> contradiction
  · refine ⟨by assumption,?_⟩
    cases d with
    | zero => rw [Check.pairAt] at pair; contradiction
    | succ d => exact (pairOrder pair).scalarLeft fun h => left (.inl h)

theorem NumericChecks.spine (left : NumericChecks l) (kind : TypedOp op)
    (tree : TypedOp.Spine op d w b (.mk (.binary op l r) s) v z) :
    ∃ t, scalar v.ty = some t := by
  cases tree with
  | start _ pair combine =>
    obtain ⟨_,t,ty⟩ := left.first pair
    exact ⟨_,kind.scalarResult combine ty⟩
  | extend prev pair combine =>
    obtain ⟨t,ty⟩ := left (.inr ⟨_,kind,prev⟩)
    unfold TypedOp.next at pair
    split at pair
    · obtain ⟨_,_,_,done⟩ := bindRun pair
      cases done
      exact ⟨_,kind.scalarResult combine ty⟩
    · exact ⟨_,kind.scalarResult combine ((pairRhsScalar pair).symm.trans ty)⟩

theorem NumericChecks.typed (left : NumericChecks l) (kind : TypedOp op) :
    NumericChecks (.mk (.binary op l r) s) := by
  rintro d w b v z (run | tree)
  · obtain ⟨i,_,_,_,trace⟩ := traceExpr run
    rw [trace.scalarEq]
    have body := trace.body
    cases i with
    | zero => rw [Check.exprBodyAt] at body; contradiction
    | succ i =>
      obtain ⟨_,_,tree⟩ := TypedOp.recover kind body
      exact left.spine kind tree
  · obtain ⟨other,_,tree⟩ := tree
    have same : other = op := by cases tree <;> rfl
    subst other
    exact left.spine kind tree

/-- XOR and the two shifts have a fixed-width result of the same
source type as both operands, in either checker order. -/
theorem ScalarOp.bitsRun (kind : ScalarOp op false)
    (body : (Check.exprBodyAt (d+1) (.mk (.binary op l r) s) w).run b = .ok (v,z)) :
    ∃ i, d = i+3 ∧ (∃ sign width, v.ty = .bv sign width) ∧ CheckedPair i b l r v.ty := by
  obtain ⟨i,t,depth,out,pair⟩ := scalarRun kind body
  change Check.isBv t = true ∧ v.ty = t at out
  obtain ⟨bits,rfl⟩ := out
  refine ⟨i,depth,?_,pair⟩
  cases eq : v.ty <;> rw [eq] at bits <;> first | contradiction | exact ⟨_,_,rfl⟩

/-- Numeric literal trees, including typed subtraction. -/
inductive ConstantArithmeticChain : SExpr → Prop where
  | digits {kind sp} (lit : ScanLiteral kind) : ConstantArithmeticChain (.mk kind sp)
  | suffix {text sp} : ConstantArithmeticChain (.mk (.bitVec text) sp)
  | minusSuffix {text p sp} :
      ConstantArithmeticChain (.mk (.unary .neg (.mk (.bitVec text) p)) sp)
  | binary {op l r sp} (kind : Arithmetic op) (left : ConstantArithmeticChain l)
      (right : ConstantArithmeticChain r) : ConstantArithmeticChain (.mk (.binary op l r) sp)
  | bitwise {op l r sp} (kind : ScalarOp op false) (left : ConstantArithmeticChain l)
      (right : ConstantArithmeticChain r) : ConstantArithmeticChain (.mk (.binary op l r) sp)
  | mask {op l r sp} (kind : op = .union ∨ op = .intersect) (left : ConstantArithmeticChain l)
      (right : ConstantArithmeticChain r) : ConstantArithmeticChain (.mk (.binary op l r) sp)
  | sub {l r sp} (left : ConstantArithmeticChain l) (right : ConstantArithmeticChain r) :
      ConstantArithmeticChain (.mk (.binary .sub l r) sp)

private theorem numericFull
    (single : ∀ {op}, TypedOp op → sameLeft op x ≠ true)
    (numeric : ∀ {d w b v z}, (Check.exprBodyAt (d+1) x w).run b = .ok (v,z) →
      ∃ t, scalar v.ty = some t) : NumericChecks x := by
  rintro d w b v z (run | tree)
  · obtain ⟨i,_,_,_,trace⟩ := traceExpr run
    rw [trace.scalarEq]
    have body := trace.body
    cases i with
    | zero => rw [Check.exprBodyAt] at body; contradiction
    | succ i => exact numeric body
  · obtain ⟨_,kind,tree⟩ := tree
    exact (single kind (spineSame tree)).elim

/-- For a typed chain, the left operand may itself be a skipped
prefix. All other numeric constructors require a full check. -/
theorem ConstantArithmeticChain.checks (chain : ConstantArithmeticChain x) : NumericChecks x := by
  induction chain with
  | sub _ _ il _ => exact il.typed .sub
  | mask kind _ _ il _ => exact il.typed (by rcases kind with rfl | rfl <;> constructor)
  | digits lit =>
    apply numericFull (by intro op k; cases lit <;> intro h <;> contradiction)
    exact fun run => numericScalar (by cases lit <;> trivial) run
  | suffix | minusSuffix =>
    apply numericFull (by intro op k h; contradiction)
    exact fun run => numericScalar (by trivial) run
  | binary kind _ _ _ _ =>
    apply numericFull (by intro op k; cases k <;> cases kind <;> intro h <;> contradiction)
    intro _ _ _ _ _ run
    obtain ⟨_,ty,_⟩ := arithmeticRun kind run
    exact ⟨_,ty⟩
  | bitwise kind _ _ _ _ =>
    apply numericFull (by intro op k; cases k <;> cases kind <;> intro h <;> contradiction)
    intro _ _ _ _ _ run
    obtain ⟨_,_,⟨_,_,ty⟩,_⟩ := kind.bitsRun run
    rw [ty]
    exact ⟨_,rfl⟩

/-- Equality and less-or-equal allow nonscalar inputs in general.
Recover the scalar type from the checked left operand itself. -/
theorem ConstantArithmeticChain.numeric (chain : ConstantArithmeticChain x)
    (run : (Check.exprAt d x w).run b = .ok (v,z)) : ∃ t, scalar v.ty = some t :=
  chain.checks (.inl run)

/-- A comparison has a Boolean result, so its parent layout cannot
supply the operand type. Retain the checked slot before choosing a
layout from either the parent (arithmetic) or a child site (comparison). -/
def ScalarOperand (q : ScanCx) (x : SExpr) (t : Check.Ty) : Prop :=
  ∃ d w b v z, (Check.exprAt d x w).run b = .ok (v,z) ∧
    Index.Good (Index.extent b) w ∧ ConstantRegion q b z x true ∧ scalar v.ty = some t

theorem ScalarOperand.layout (operand : ScalarOperand q x t)
    (site : BodyLimits.site q x.sp = .ok ()) :
    ∃ τ, Front.lay q.st Front.layDepth t = some τ := by
  obtain ⟨_,_,_,_,_,run,_,reg,ty⟩ := operand
  obtain ⟨_,hit,ok⟩ := reg.read run
  obtain ⟨τ,lay⟩ := siteLayout site hit
  exact ⟨τ,(scalarLayout ty _).symm.trans ((compatibleLayout ok).symm.trans lay)⟩

theorem ScalarOperand.number (operand : ScalarOperand q x t)
    (lay : Front.lay q.st Front.layDepth t = some τ) :
    ConstantNumber q x τ ∧ RecordedLayout q x.sp τ := by
  obtain ⟨_,_,_,_,_,run,good,reg,ty⟩ := operand
  have read := reg.resultLayout run ((scalarLayout ty _).trans lay)
  exact ⟨.actual run good reg read,read⟩

/-- Preserve the checker order and exit while keeping the results in
source order. The sibling may have a reconstructed full check provided
it ends at the actual exit of the pair. -/
inductive PairRuns (d : Nat) (b : St) (l r : SExpr) (lv rv : V) (z : St) : Prop where
  | left {a : St} (order : LeftFirst b l r)
      (lhs : (Check.exprAt d l none).run b = .ok (lv,a))
      (rhs : (Check.exprAt d r (some (Check.siblingTy lv.ty))).run a = .ok (rv,z))
  | right {a : St} {w : Option Check.Ty} (order : RightFirst b l r rv w)
      (rhs : (Check.exprAt d r none).run b = .ok (rv,a))
      (lhs : (Check.exprAt d l w).run a = .ok (lv,z))

/-- Reconcile the scalar operand checks with the real exit state.
On the left-first path the inner RHS check has no additional writes
from the reconstructed expected-value wrapper or the pair join. -/
theorem CheckedPair.atExit {p y}
    (check : CheckedPair d b l r t) (order : PairOrder d b l r p y z) :
    ∃ lv rv, PairRuns d b l r lv rv z ∧ scalar lv.ty = some t ∧ scalar rv.ty = some t := by
  cases check with
  | left first lhs inner rhs lt rt =>
    obtain ⟨_,_,left,tail⟩ := order.leftRuns first
    rw [lhs] at left
    cases left
    cases d with
    | zero => rw [Check.pairRhsAt] at tail; contradiction
    | succ d =>
      rw [Check.pairRhsAt.eq_def] at tail
      obtain ⟨_,_,run,post⟩ := bindRun tail
      rw [show d+1-1 = d from rfl] at inner
      rw [inner] at run
      cases run
      cases joinedState post
      exact ⟨_,_,.left first lhs rhs,lt,rt⟩
  | right first rhs lhs lt rt =>
    obtain ⟨_,left⟩ := order.rightRun first rhs
    rw [lhs] at left
    cases left
    exact ⟨_,_,.right first rhs lhs,lt,rt⟩

theorem ConstantNumber.paired {lv rv full}
    (runs : PairRuns d b l r lv rv z) (lt : scalar lv.ty = some t) (rt : scalar rv.ty = some t)
    (reg : ConstantRegion q b z (.mk (.binary op l r) s) full) :
    ScalarOperand q l t ∧ ScalarOperand q r t := by
  cases runs with
  | left first lhs rhs =>
    have good := (PairPosition.sibling first lhs).indices reg.slots.valid
    obtain ⟨one,two⟩ := reg.split .binary (BodyLayout.Operand.interval lhs Index.Good.none)
      (BodyLayout.Operand.interval rhs good.2)
    exact ⟨⟨_,_,_,_,_,lhs,Index.Good.none,one,lt⟩,⟨_,_,_,_,_,rhs,good.2,two,rt⟩⟩
  | right first rhs lhs =>
    have good := (PairPosition.inferred first rhs).indices reg.slots.valid
    obtain ⟨one,two⟩ := reg.reverse .binary (BodyLayout.Operand.interval rhs Index.Good.none)
      (BodyLayout.Operand.interval lhs good.2)
    exact ⟨⟨_,_,_,_,_,lhs,good.2,one,lt⟩,⟨_,_,_,_,_,rhs,Index.Good.none,two,rt⟩⟩

/-- A numeric sibling join leaves the state of its inner check.
The reconstructed expected-value check therefore has the same exit. -/
theorem scalarRhsExit {p y : V}
    (run : (Check.pairRhsAt d v x).run b = .ok ((p,y),z))
    (ty : scalar p.ty = some t) :
    scalar v.ty = some t ∧ ∃ u,
      (Check.exprAt d x (some (Check.siblingTy v.ty))).run b = .ok (u,z) ∧
      scalar u.ty = some t := by
  obtain ⟨left,_,_,inner,rhs,right⟩ := scalarRhs run ty
  cases d with
  | zero => rw [Check.pairRhsAt] at run; contradiction
  | succ d =>
    rw [Check.pairRhsAt.eq_def] at run
    obtain ⟨_,_,checked,post⟩ := bindRun run
    rw [show d+1-1 = d from rfl] at inner
    rw [inner] at checked
    cases checked
    cases joinedState post
    exact ⟨left,_,rhs,right⟩

/-- Split a longer typed chain at its final right operand. The
accumulator has a typed check but no expression wrapper of its own. -/
theorem ConstantRegion.typedNext {p y : V} {full}
    (reg : ConstantRegion q b z (.mk (.binary op l r) s) full)
    (tree : TypedOp.Spine op d w b l v a)
    (good : Index.Good (Index.extent b) w)
    (infer : (w.map Check.isSetOrSeq).getD false ≠ true)
    (pair : (TypedOp.next op d w v r).run a = .ok ((p,y),z))
    (ty : scalar p.ty = some t) :
    scalar v.ty = some t ∧ ConstantRegion q b a l true ∧ ScalarOperand q r t := by
  simp only [TypedOp.next,infer] at pair
  obtain ⟨left,_,rhs,right⟩ := scalarRhsExit pair ty
  have hint := (TypedOp.Sibling.later (r := r) infer tree).indices ⟨reg.slots.valid,good⟩
  obtain ⟨one,two⟩ := reg.split .binary (tree.interval good)
    (BodyLayout.Operand.interval rhs hint.2)
  exact ⟨left,one,_,_,_,_,_,rhs,hint.2,two,right⟩

theorem ConstantNumber.width (step : ConstantNumber q x τ) :
    RecordedLayout q x.sp τ ∨ bvAt q x.sp = none := by
  cases step with
  | actual _ _ _ hit => exact .inl hit
  | flattened _ tree reg _ => exact .inr (reg.arithmeticSkip tree).2
  | typedFold _ tree _ _ reg _ => exact .inr (reg.typedSkip tree).2

/-- A checked node has a scalar source for any conversion. The
flattened alternative pays no conversion charge at its own span. -/
theorem ConstantNumber.binary (step : ConstantNumber q (.mk (.binary op l r) s) τ)
    (kind : Arithmetic op) :
    ∃ t, (∃ u, scalar u = some t) ∧ Front.lay q.st Front.layDepth t = some τ ∧
      (q.wantAtRec q.unit s = none ∨ ∃ src, q.tyAtRec q.unit s = some src ∧ scalar src = some t) ∧
      ConstantNumber q l τ ∧ ConstantNumber q r τ ∧ RecordedLayout q r.sp τ := by
  cases step with
  | typedFold h => cases h <;> cases kind
  | flattened _ tree reg layout =>
    obtain ⟨source,both⟩ := spine kind tree reg layout
    exact ⟨_,source,layout,.inl (reg.arithmeticSkip tree).1,both⟩
  | actual run _ reg read =>
    obtain ⟨i,raw,_,_,trace⟩ := traceExpr run
    have body := trace.body
    cases i with
    | zero => rw [Check.exprBodyAt] at body; contradiction
    | succ i =>
      obtain ⟨t,ty,checks⟩ := arithmeticRun kind body
      obtain ⟨src,hit,ok⟩ := reg.read run
      have scalarSrc := (trace.scalarSource ok).trans ty
      have layout : Front.lay q.st Front.layDepth t = some τ := by
        unfold RecordedLayout at read
        rw [hit] at read
        exact (scalarLayout scalarSrc _).symm.trans read
      refine ⟨_,⟨_,ty⟩,layout,.inr ⟨_,hit,scalarSrc⟩,?_⟩
      rcases checks with ⟨single,j,rfl,pair⟩ | ⟨_,_,_,tree⟩
      · obtain ⟨_,_,_,both,post⟩ := UsesPair.body (.inl (.inr ⟨kind,single⟩)) body
        cases (arithmeticValues kind post).1
        obtain ⟨_,_,runs,lt,rt⟩ := pair.atExit (pairOrder both)
        obtain ⟨lhs,rhs⟩ := paired runs lt rt (reg.body trace)
        exact ⟨(lhs.number layout).1,rhs.number layout⟩
      · exact (spine kind tree (reg.body trace) layout).2

/-- Recover the actual first pair or the previous typed accumulator.
Only the right operand must have a recording in both cases. -/
theorem ConstantNumber.typedSpine {full} (kind : TypedOp op)
    (tree : TypedOp.Spine op d w b (.mk (.binary op l r) s) v z)
    (good : Index.Good (Index.extent b) w)
    (infer : (w.map Check.isSetOrSeq).getD false ≠ true)
    (reg : ConstantRegion q b z (.mk (.binary op l r) s) full)
    (layout : Front.lay q.st Front.layDepth v.ty = some τ)
    (left : NumericChecks l) :
    TypedOp.Form op τ ∧ ConstantNumber q l τ ∧ ConstantNumber q r τ ∧ RecordedLayout q r.sp τ := by
  cases tree with
  | start _ pair combine =>
    obtain ⟨rfl,same,form⟩ := kind.values combine
    rw [same] at layout
    obtain ⟨_,t,ty⟩ := left.first pair
    simp only [TypedOp.first,infer] at pair
    cases d with
    | zero => rw [Check.pairAt] at pair; contradiction
    | succ d =>
      obtain ⟨_,_,runs,lt,rt⟩ := (pairRun pair ty).atExit (pairOrder pair)
      obtain ⟨lhs,rhs⟩ := paired runs lt rt reg
      have lay := (scalarLayout ty _).symm.trans layout
      exact ⟨form _ _ layout,(lhs.number lay).1,rhs.number lay⟩
  | extend prev pair combine =>
    obtain ⟨rfl,same,form⟩ := kind.values combine
    rw [same] at layout
    obtain ⟨t,val⟩ := left (.inr ⟨_,kind,prev⟩)
    have rhs := pair
    simp only [TypedOp.next,infer] at rhs
    have ty := (pairRhsScalar rhs).symm.trans val
    obtain ⟨_,one,two⟩ := reg.typedNext prev good infer pair ty
    have lay := (scalarLayout ty _).symm.trans layout
    refine ⟨form _ _ layout,?_,two.number lay⟩
    obtain ⟨l',r',s',rfl⟩ : ∃ l' r' s', l = .mk (.binary op l' r') s' := by
      cases prev <;> exact ⟨_,_,_,rfl⟩
    exact .typedFold kind prev good infer one ((scalarLayout val _).trans lay)

theorem ConstantNumber.typedOperands (kind : TypedOp op)
    (step : ConstantNumber q (.mk (.binary op l r) s) τ) (left : NumericChecks l) :
    (q.wantAtRec q.unit s = none ∨ ∃ src t, q.tyAtRec q.unit s = some src ∧
      scalar src = some t ∧ Front.lay q.st Front.layDepth t = some τ) ∧
    TypedOp.Form op τ ∧ ConstantNumber q l τ ∧ ConstantNumber q r τ ∧ RecordedLayout q r.sp τ := by
  cases step with
  | flattened ar => cases ar <;> cases kind
  | typedFold _ tree good infer reg layout =>
    exact ⟨.inl (reg.typedSkip tree).1,typedSpine kind tree good infer reg layout left⟩
  | @actual _ _ w _ _ _ _ run good reg read =>
    obtain ⟨i,raw,_,_,trace⟩ := traceExpr run
    have body := trace.body
    cases i with
    | zero => rw [Check.exprBodyAt] at body; contradiction
    | succ i =>
      obtain ⟨_,_,tree⟩ := kind.recover body
      obtain ⟨t,ty⟩ := left.spine kind tree
      obtain ⟨src,hit,ok⟩ := reg.read run
      have source := (trace.scalarSource ok).trans ty
      unfold RecordedLayout at read
      rw [hit] at read
      have layout := (scalarLayout source _).symm.trans read
      refine ⟨.inr ⟨_,_,hit,source,layout⟩,
        typedSpine kind tree good ?_ (reg.body trace) ((scalarLayout ty _).trans layout) left⟩
      cases w with
      | none => decide
      | some u =>
        have scalarU := trace.scalarExpected.symm.trans (trace.scalarEq.trans ty)
        cases u <;> intro h <;> contradiction

open BodyLimits.Failure (visit expected immediate valueSite charge)
open ValueOperands
variable {j m n : Nat} {Φ : FnTyEnv} {Γ : TyEnv} {c : Cx}

/-- Unlike Boolean operands, an arithmetic operand may be an immediate
bit-vector literal. Keep the expected-type scans, including at fuel one. -/
theorem ConstantNumber.scan (kind : BodyStmt.Binary.Both op)
    (passed : visit (j+1) q n (.value (.mk (.binary op l r) s)) = .ok ()) :
    ∃ k, n = charge q s + (k+3) ∧
      expected j q (k+1) l = .ok () ∧ expected j q (k+1) r = .ok () := by
  obtain ⟨pos,left,right⟩ := BodyStmt.Binary.operands kind passed
  obtain ⟨k,budget⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  rw [budget] at left right
  exact ⟨k,by omega,left,right⟩

/-- A fixed-width operand can be an immediate literal. Both arguments
use trAt even when the scan leaves no fuel for a separate value visit. -/
theorem bitwiseAt {sign width k} {a b : Tm Φ Γ (.bv sign width)}
    (kind : ScalarOp op false) (plain : c.wantAtRec c.unit s = none)
    (read : RecordedLayout c l.sp (.bv sign width))
    (lhs : trAt (k+1) Φ Γ c (.bv sign width) l = .ok a)
    (rhs : trAt (k+1) Φ Γ c (.bv sign width) r = .ok b) :
    Ready (k+3) Φ Γ c (.mk (.binary op l r) s) (.bv sign width) := by
  apply readyOfValue (by simp [_root_.Surface.Expr.k])
  have bits : (bvAt c l.sp <|> bvAt c r.sp) = some (sign,width) := by
    unfold RecordedLayout at read
    rw [bvAt,read]; rfl
  cases kind <;> rw [tr,plain,trBinary] <;>
    simp only [bits,lhs,rhs] <;> exact ⟨_,rfl⟩

theorem ConstantNumber.argument (step : ConstantNumber q x τ)
    (passed : expected j q (n+1) x = .ok ())
    (child : immediate q x = false → visit j q n (.value x) = .ok () → Ready m Φ Γ c x τ) :
    ∃ a, trAt (m+1) Φ Γ c τ x = .ok a := by
  cases imm : immediate q x with
  | false =>
    rw [BodyLimits.Failure.expectedSucc,imm] at passed
    exact (child imm passed).2
  | true =>
    cases step with
    | actual _ _ _ read =>
      obtain ⟨lit,fits⟩ := immediateBits passed imm read
      exact lit.argument fits
    | flattened | typedFold =>
      unfold immediate at imm
      simp only [_root_.Surface.Expr.k] at imm
      split at imm <;> contradiction

/-- The scan pays for a recorded conversion even when the inherited
marker suppresses it. In that case the operator gets one extra unit.
Pass the exact budget to its operands in either translation context. -/
theorem constantArithmeticValue {k}
    (room : charge c s + (k+3) ≤ n)
    (convert : ∀ dst, c.wantAtRec c.unit s = some dst →
      dst = .nat ∧ τ = .int ∧ ∃ src, c.tyAtRec c.unit s = some src)
    (terms : ∀ mark m, k ≤ m →
      ∃ a, trBinary (m+2) Φ Γ {c with met := mark} op l r = .ok ⟨τ,a⟩) :
    Ready n Φ Γ c (.mk (.binary op l r) s) τ := by
  apply readyOfValue (by simp [_root_.Surface.Expr.k])
  cases want : c.wantAtRec c.unit s with
  | none =>
    obtain ⟨m,rfl⟩ : ∃ m, n = m+3 := ⟨n-3,by omega⟩
    rw [tr, want]
    exact terms c.met m (by omega)
  | some dst =>
    obtain ⟨rfl,rfl,src,hit⟩ := convert dst want
    simp [charge,want] at room
    obtain ⟨m,rfl⟩ : ∃ m, n = m+4 := ⟨n-4,by omega⟩
    cases mark : c.met != some (c.unit,s.lo,s.hi) with
    | false =>
      rw [tr.eq_def]
      simp only [want,mark,Bool.false_eq_true,↓reduceIte]
      exact terms c.met (m+1) (by omega)
    | true =>
      let here := some (c.unit,s.lo,s.hi)
      let marked := {c with met := here}
      have raw : ∃ a, tr (m+3) Φ Γ marked (.mk (.binary op l r) s) = .ok ⟨.int,a⟩ := by
        have saved : marked.wantAtRec marked.unit s = some .nat := want
        have met : (marked.met != some (marked.unit,s.lo,s.hi)) = false := by simp [marked,here]
        rw [tr.eq_def]
        simp only [saved,met,Bool.false_eq_true,↓reduceIte]
        exact terms here m (by omega)
      obtain ⟨a,raw⟩ := raw
      obtain ⟨b,converted⟩ := toNatTerm (c.temp "n") a
      rw [tr.eq_def]
      simp only [want,mark,hit,↓reduceIte]
      dsimp only [marked,here] at raw
      exact ⟨b,by simp [raw,converted,Tm.at?,Tm.cast,Bind.bind,Except.bind,pure,Except.pure]⟩

/-- The result computation follows the pair. Carry the protected
slot across that computation before splitting the two checks. -/
theorem ConstantRegion.beforeBinary {p y}
    (reg : ConstantRegion q b z x false)
    (post : (Check.binaryValuesAt d op p y s).run a = .ok (v,z)) :
    ConstantRegion q b a x false := by
  refine ⟨reg.slots.before post ((Pass.step d).binaryValuesAt _ _ _ _)
    (fun _ => (Slots.step d).binaryValuesAt _ _ _ _),?_⟩
  intro child cost proper keep
  exact reg.vacant (y := child) cost proper fun h room =>
    ((Slots.step d).binaryValuesAt _ _ _ _ (keep h room) post).1

/-- The operator has a real recording even inside arithmetic or
typed chains. Keep the actual order and exit of the paired checks. -/
theorem ConstantNumber.bitwise (step : ConstantNumber q (.mk (.binary op l r) s) τ)
    (kind : ScalarOp op false) :
    (∃ sign width, τ = .bv sign width) ∧ RecordedLayout q s τ ∧
    ConstantNumber q l τ ∧ RecordedLayout q l.sp τ ∧ ConstantNumber q r τ := by
  cases step with
  | flattened ar => cases ar <;> cases kind
  | typedFold h => cases h <;> cases kind
  | actual run _ reg read =>
    obtain ⟨i,raw,_,_,trace⟩ := traceExpr run
    have body := trace.body
    cases i with
    | zero => rw [Check.exprBodyAt] at body; contradiction
    | succ i =>
      obtain ⟨_,rfl,⟨_,_,ty⟩,checked⟩ := kind.bitsRun body
      obtain ⟨_,_,_,pair,post⟩ := UsesPair.body (.inl (.inl ⟨_,kind⟩)) body
      obtain ⟨_,_,runs,lt,rt⟩ := checked.atExit (pairOrder pair)
      obtain ⟨lhs,rhs⟩ := paired runs lt rt ((reg.body trace).beforeBinary post)
      obtain ⟨src,hit,ok⟩ := reg.read run
      have layout : Front.lay q.st Front.layDepth raw.ty = some τ := by
        unfold RecordedLayout at read
        rw [hit] at read
        exact trace.intrinsicLayout.trans ((compatibleLayout ok).symm.trans read)
      obtain ⟨left,rl⟩ := lhs.number layout
      exact ⟨bitsLayout layout ty,read,left,rl,(rhs.number layout).1⟩

/-- Only the first operand is checked without a hint in all orders.
A Boolean result for that visit fixes the other operand's layout. -/
def BoolCheck (x : SExpr) : Prop :=
  ∀ {d b v z}, (Check.exprAt d x none).run b = .ok (v,z) → v.ty = .bool

def BooleanOperand (q : ScanCx) (x : SExpr) : Prop :=
  ConstantBoolRun q x .bool ∧ RecordedLayout q x.sp .bool

theorem ConstantRegion.boolean (reg : ConstantRegion q b z x true)
    (run : (Check.exprAt d x w).run b = .ok (v,z))
    (good : Index.Good (Index.extent b) w)
    (layout : Front.lay q.st Front.layDepth v.ty = some .bool) : BooleanOperand q x := by
  have hit := reg.resultLayout run layout
  exact ⟨.actual run good reg hit,hit⟩

theorem ConstantBoolRun.paired {p y}
    (order : PairOrder d b l r p y z)
    (reg : ConstantRegion q b z (.mk (.binary op l r) s) false)
    (left : BoolCheck l) (right : BoolCheck r) :
    BooleanOperand q l ∧ BooleanOperand q r := by
  cases order with
  | left _ lhs rest =>
    have ty := left lhs
    obtain ⟨_,rhs⟩ := booleanRhs rest ty
    obtain ⟨one,two⟩ := reg.split .binary (BodyLayout.Operand.interval lhs Index.Good.none)
      (BodyLayout.Operand.interval rhs (wantBool _))
    obtain ⟨_,_,_,_,trace⟩ := traceExpr rhs
    exact ⟨one.boolean lhs Index.Good.none (by rw [ty]; rfl),
      two.boolean rhs (wantBool _) trace.boolLayout⟩
  | inferred _ rhs lhs =>
    have ty := right rhs
    rw [ty] at lhs
    obtain ⟨one,two⟩ := reg.reverse .binary (BodyLayout.Operand.interval rhs Index.Good.none)
      (BodyLayout.Operand.interval lhs (wantBool _))
    obtain ⟨_,_,_,_,trace⟩ := traceExpr lhs
    exact ⟨one.boolean lhs (wantBool _) trace.boolLayout,
      two.boolean rhs Index.Good.none (by rw [ty]; rfl)⟩
  | literal _ rhs lhs join =>
    cases joinedState join
    obtain ⟨one,two⟩ := reg.reverse .binary (BodyLayout.Operand.interval rhs Index.Good.none)
      (BodyLayout.Operand.interval lhs Index.Good.none)
    exact ⟨one.boolean lhs Index.Good.none (by rw [left lhs]; rfl),
      two.boolean rhs Index.Good.none (by rw [right rhs]; rfl)⟩

/-- Equality yields Bool regardless of operand type. Use the Boolean
checks separately for the two operands, at the recorded pair exit. -/
theorem ConstantBoolRun.equality
    (step : ConstantBoolRun q (.mk (.binary op l r) s) τ)
    (kind : EqualityOp op) (left : BoolCheck l) (right : BoolCheck r) :
    τ = .bool ∧ RecordedLayout q s .bool ∧ BooleanOperand q l ∧ BooleanOperand q r := by
  cases step with
  | flattened flat => rcases flat with rfl | rfl <;> cases kind
  | actual run _ reg read =>
    obtain ⟨i,raw,_,_,trace⟩ := traceExpr run
    have body := trace.body
    cases i with
    | zero => rw [Check.exprBodyAt] at body; contradiction
    | succ i =>
      have eq : BodyStmt.Binary.Equality op := by cases kind <;> simp [BodyStmt.Binary.Equality]
      obtain ⟨_,_,_,_,ty,pair⟩ := BodyStmt.Binary.equalityRun eq body
      obtain ⟨_,hit,ok⟩ := reg.read run
      have lay : Front.lay q.st Front.layDepth raw.ty = some τ := by
        unfold RecordedLayout at read
        rw [hit] at read
        exact trace.intrinsicLayout.trans ((compatibleLayout ok).symm.trans read)
      rw [ty] at lay
      cases (Option.some.inj (show some Ty.bool = some τ from lay))
      exact ⟨rfl,read,paired (pairOrder pair) (reg.body trace) left right⟩

theorem ConstantBoolRun.comparison
    (step : ConstantBoolRun q (.mk (.binary op l r) s) τ)
    (kind : NumericComparison op) (numeric : ConstantArithmeticChain l) :
    τ = .bool ∧ RecordedLayout q s .bool ∧
      ∃ t, (∃ src, scalar src = some t) ∧ ScalarOperand q l t ∧ ScalarOperand q r t := by
  cases step with
  | flattened flat =>
    rcases flat with rfl | rfl <;> rcases kind with h | h | h <;> cases h
  | actual run _ reg read =>
    obtain ⟨i,raw,_,_,trace⟩ := traceExpr run
    have body := trace.body
    cases i with
    | zero => rw [Check.exprBodyAt] at body; contradiction
    | succ i =>
      obtain ⟨result,_,_,_,_,pair,post⟩ := kind.body body
      obtain ⟨_,hit,ok⟩ := reg.read run
      have layout : Front.lay q.st Front.layDepth raw.ty = some τ := by
        unfold RecordedLayout at read
        rw [hit] at read
        exact trace.intrinsicLayout.trans ((compatibleLayout ok).symm.trans read)
      rw [result] at layout
      cases (Option.some.inj (show some Ty.bool = some τ from layout))
      have order := pairOrder pair
      obtain ⟨_,ty⟩ := order.scalarLeft (fun run => numeric.numeric run)
      obtain ⟨_,_,runs,lt,rt⟩ := (pairRun pair ty).atExit order
      exact ⟨rfl,read,_,⟨_,ty⟩,ConstantNumber.paired runs lt rt
        ((reg.body trace).beforeBinary post)⟩

theorem NumericComparison.scan (kind : NumericComparison op)
    (plain : q.wantAtRec q.unit s = none)
    (passed : visit (j+1) q n (.value (.mk (.binary op l r) s)) = .ok ()) :
    ∃ k, n = k+3 ∧
      (ValueOperands.input q (comparisonExpected op (bits q l r)) (k+1) l).run j = .ok () ∧
      expected j q (k+1) r = .ok () := by
  have children : 0 < n - charge q s - 2 ∧
      (ValueOperands.input q (comparisonExpected op (bits q l r)) (n - charge q s - 2) l).run j = .ok () ∧
      expected j q (n - charge q s - 2) r = .ok () := by
    rcases kind with scalarOp | equal | rfl
    · have both := BodyStmt.Binary.operands (.inr (.inl ⟨_,scalarOp⟩)) passed
      cases scalarOp <;> exact both
    · have flag : BodyStmt.Binary.Equality op := by cases equal <;> simp [BodyStmt.Binary.Equality]
      have both := BodyStmt.Binary.inferredScan (.inl flag) passed
      cases equal <;> exact both
    · have form : Form (.binary .le l r) := .binary (by decide)
      have left : expected j q (n - charge q s - 2) l = .ok () :=
        Edge.passes (child := .expected q (n - charge q s - 2) l) form (.left (atType := true)) passed
      exact ⟨BodyStmt.Binary.expectedRoom left,left,
        Edge.passes (child := .expected q (n - charge q s - 2) r) form .right passed⟩
  obtain ⟨pos,left,right⟩ := children
  obtain ⟨k,budget⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  rw [budget] at left right
  exact ⟨k,by simp [charge,plain] at budget; omega,left,right⟩

/-- A typed operator infers its left operand unless either side carries
a bit-vector width. The scan still pays the outer conversion charge. -/
theorem typedScan (kind : TypedOp op)
    (passed : visit (j+1) q n (.value (.mk (.binary op l r) s)) = .ok ()) :
    ∃ k, n = charge q s + (k+3) ∧
      (input q (bits q l r) (k+1) l).run j = .ok () ∧ expected j q (k+1) r = .ok () := by
  have infer : BodyStmt.Binary.InferredLeft op := by
    cases kind <;> simp [BodyStmt.Binary.InferredLeft]
  obtain ⟨pos,left,right⟩ := BodyStmt.Binary.inferredScan infer passed
  obtain ⟨k,budget⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  rw [budget] at left right
  exact ⟨k,by omega,left,right⟩

theorem typedAt {fixed : Bool} {k} {u : Tm Φ Γ τ}
    (form : TypedOp.Form op τ)
    (left : RecordedLayout c l.sp τ ∨ bvAt c l.sp = none)
    (right : RecordedLayout c r.sp τ)
    (width : fixed = (bvAt c l.sp <|> bvAt c r.sp).isSome)
    (lhs : ComparisonArgument fixed (k+1) Φ Γ c l τ)
    (rhs : trAt (k+1) Φ Γ c τ r = .ok u) :
    ∃ a, trBinary (k+2) Φ Γ c op l r = .ok ⟨τ,a⟩ := by
  subst fixed
  have dispatch : (bvAt c l.sp <|> bvAt c r.sp) =
      (match (generalizing := false) τ with | .bv sign width => some (sign,width) | _ => none) := by
    unfold RecordedLayout at left right
    rcases left with hit | skip
    · rw [bvAt,bvAt,hit,right]; cases τ <;> rfl
    · rw [skip,bvAt,right]; cases τ <;> rfl
  rw [dispatch] at lhs
  cases form
  all_goals
    simp only [ComparisonArgument,Option.isSome,Bool.false_eq_true,↓reduceIte] at lhs
    obtain ⟨_,value⟩ := lhs
    rw [trBinary]
    simp [dispatch,value,rhs,setElem,STm.at,Tm.at?,Tm.cast,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem comparisonWidth (q : ScanCx) (l r : SExpr) :
    bits q l r = (bvAt q l.sp <|> bvAt q r.sp).isSome := by
  have one (x : SExpr) :
      ((BodyLimits.typed q x.sp >>= Front.lay q.st Front.layDepth) matches some (.bv ..)) =
        (bvAt q x.sp).isSome := by
    unfold BodyLimits.typed bvAt
    cases q.tyAtRec q.unit x.sp >>= Front.lay q.st Front.layDepth with
    | none => rfl
    | some u => cases u <;> rfl
  simp only [bits,List.any_cons,List.any_nil,Bool.or_false]
  rw [← show ((bvAt q l.sp).isSome || (bvAt q r.sp).isSome) =
    (bvAt q l.sp <|> bvAt q r.sp).isSome by cases bvAt q l.sp <;> rfl,← one,← one]
  rfl

/-- A left value scan is possible only when neither operand supplies
a bit-vector width. In particular the source is not an immediate
unsuffixed bit-vector literal. -/
theorem comparisonRegular
    (read : RecordedLayout q l.sp τ)
    (value : comparisonExpected op (bits q l r) = false) : immediate q l = false := by
  have no : bits q l r = false := by cases op <;> first | exact value | contradiction
  unfold immediate
  split <;> try rfl
  all_goals
    rename_i hit _
    change (BodyLimits.typed q l.sp >>= Front.lay q.st Front.layDepth) = some τ at read
    simp only [bits,List.any_cons,read] at no
    rw [hit] at read
    obtain ⟨_,_,rfl⟩ := bitsLayout read rfl
    contradiction

theorem ConstantNumber.regularLeft (step : ConstantNumber q l τ)
    (value : bits q l r = false) : immediate q l = false := by
  cases step with
  | actual _ _ _ read => exact comparisonRegular (op := .eq) read value
  | flattened | typedFold =>
    unfold immediate
    simp only [_root_.Surface.Expr.k]
    split <;> first | rfl | contradiction

private theorem booleanNoWidth (left : RecordedLayout c l.sp .bool)
    (right : RecordedLayout c r.sp .bool) : (bvAt c l.sp <|> bvAt c r.sp) = none := by
  unfold RecordedLayout at left right
  rw [bvAt,bvAt,left,right]
  rfl

/-- Boolean equality infers the left value and checks the right at an
expected type. The left visit has one more unit of fuel. -/
theorem booleanEqualityScan (kind : EqualityOp op)
    (plain : q.wantAtRec q.unit s = none)
    (left : RecordedLayout q l.sp .bool) (right : RecordedLayout q r.sp .bool)
    (regular : immediate q r = false)
    (passed : visit (j+1) q n (.value (.mk (.binary op l r) s)) = .ok ()) :
    ∃ k, n = k+3 ∧ visit j q (k+1) (.value l) = .ok () ∧
      visit j q k (.value r) = .ok () := by
  obtain ⟨k,rfl,ls,rs⟩ := NumericComparison.scan (.inr (.inl kind)) plain passed
  have width := comparisonWidth q l r
  rw [booleanNoWidth left right] at width
  have direct : comparisonExpected op (bits q l r) = false := by
    rw [width]
    cases kind <;> rfl
  rw [direct] at ls
  rw [BodyLimits.Failure.expectedSucc,regular] at rs
  exact ⟨k,rfl,ls,rs⟩

theorem booleanEqualityTerm {k} (kind : EqualityOp op)
    (plain : c.wantAtRec c.unit s = none)
    (left : RecordedLayout c l.sp .bool) (right : RecordedLayout c r.sp .bool)
    (lhs : Ready (k+1) Φ Γ c l .bool) (rhs : Ready k Φ Γ c r .bool) :
    Ready (k+3) Φ Γ c (.mk (.binary op l r) s) .bool := by
  apply readyOfValue (by simp [_root_.Surface.Expr.k])
  refine equalityBinary kind plain ⟨left,?_⟩ ⟨right,rhs⟩
  simp only [equalityFuel,booleanNoWidth left right]
  exact lhs

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
