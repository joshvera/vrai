import Pipeline.Surface.Tr.Whole.Records.BodyStmtTypedFold

/-! F0019, #440. Typed prefixes are translated at the scanner's left budget.
A fixed-width right operand selects trAt even if the prefix has no slot. -/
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

variable {st b z u : St} {Γ : TyEnv} {c : Cx} {q : ScanCx} {depth d n i : Nat}
  {v y p h : V} {σ τ : Ty} {w : Option Check.Ty} {s : Span}
  {x l r : SExpr} {op : BinaryOp} {mark : Option (Nat × Nat × Nat)}

namespace Fold

variable {k : Bool}

def NextChild (c : Cx) (Γ : TyEnv) (i n d : Nat) (op : BinaryOp) (w : Option Check.Ty)
    (b : St) (v : V) (r : SExpr) (z : St) : Prop :=
  let j := if keeps w then d else d-1
  let t := if keeps w then Check.operandTy op v.ty else Check.siblingTy v.ty
  ∀ {y}, (if keeps w then Check.exprAt j r (some t) else Check.exprInnerAt j r (some t)).run b =
    .ok (y,z) → OperandChild c Γ i n j b r (some t) y z .right

theorem nextTerm (kind : Typed op) (run : (nextPair d op w v r).run b = .ok ((p,h),z))
    (scanner : q.toCx = scanCx { c with met := none })
    (right : expected i q n r = .ok ()) (layout : lay c.st layDepth p.ty = some σ)
    (child : NextChild c Γ i n d op w b v r z) :
    lay c.st layDepth v.ty = some σ ∧ (BodyExpr.Frame c.st b Γ c →
      BodyExpr.Frame c.st z Γ c ∧ NumericRead c r.sp σ ∧ ∃ a, trAt n .empty Γ c σ r = .ok a) := by
  unfold nextPair at run
  cases keep : keeps w <;> simp only [NextChild,keep,Bool.false_eq_true,↓reduceIte] at child run
  · cases d with
    | zero => rw [Check.pairRhsAt] at run; contradiction
    | succ d =>
      rw [Check.pairRhsAt.eq_def] at run
      obtain ⟨y,_,rhs,done⟩ := bindRun run
      obtain ⟨ok,rfl,ty⟩ := pairCompatible done
      have input := (ty _ _).trans layout
      refine ⟨input,fun frame => ?_⟩
      obtain ⟨_,actual,read,term⟩ := operandTerm (side := .right) (i := i) (n := n)
        frame (.inner rhs) scanner right (child rhs)
      rw [BodyExpr.compatibleLayout ok,BodyExpr.siblingLayout,input] at actual
      cases actual
      exact ⟨frame.transport (BodyExpr.innerPreserves rhs),read,term⟩
  · obtain ⟨y,_,rhs,done⟩ := bindRun run
    cases done
    refine ⟨layout,fun frame => ?_⟩
    obtain ⟨_,actual,read,term⟩ := operandTerm (side := .right) (i := i) (n := n)
      frame (.full rhs) scanner right (child rhs)
    obtain ⟨_,_,_,_,trace⟩ := BodyExpr.traceExpr rhs
    rw [trace.expectedLayout,operandLayout kind,layout] at actual
    cases actual
    exact ⟨frame.transport (BodyExpr.exprPreserves rhs),read,term⟩

def budget (k : Bool) (n : Nat) := if k then n-1 else n

private theorem prefixScan (tree : Spine d op w b x v z)
    (scan : (input q k n x).run i = .ok ()) :
    visit i q (budget k n) (.value x) = .ok () := by
  cases k with
  | false => exact scan
  | true =>
    change expected i q n x = .ok () at scan
    cases n with
    | zero => exact False.elim ((Nat.lt_irrefl _) (expectedRoom scan))
    | succ n =>
      rw [BodyLimits.Failure.expectedSucc] at scan
      have slow : BodyLimits.Failure.immediate q x = false := by
        cases tree <;> unfold BodyLimits.Failure.immediate <;>
          split <;> first | rfl | contradiction
      rw [slow] at scan
      exact scan

private theorem prefixTerm (tree : Spine d op w b x v z)
    (scan : (input q k n x).run i = .ok ())
    (term : ∃ a, tr (budget k n) .empty Γ c x = .ok ⟨σ,a⟩) : OperandTerm k c Γ n x σ := by
  cases k with
  | false => exact term
  | true =>
    change expected i q n x = .ok () at scan
    cases n with
    | zero => exact False.elim ((Nat.lt_irrefl _) (expectedRoom scan))
    | succ n =>
      obtain ⟨a,ok⟩ := term
      change tr n .empty Γ c x = .ok ⟨σ,a⟩ at ok
      change ∃ a, trAt (n+1) .empty Γ c σ x = .ok a
      cases tree <;> cases σ <;>
        simp [trAt.eq_def,ok,STm.at,Tm.at?,Tm.cast,Bind.bind,Except.bind,pure,Except.pure]

/-- Each recursive edge goes to an intermediate binary prefix without
an independent exprAt. Its two recording exclusions stay explicit. -/
def Children (c : Cx) (Γ : TyEnv) (d : Nat) (op : BinaryOp) (w : Option Check.Ty)
    (b : St) : Nat → Nat → SExpr → V → St → Prop
  | 0, _, _, _, _ => True
  | i+1, n, x, v, z =>
    ∀ {l r s}, x = .mk (.binary op l r) s →
      (BodyExpr.sameLeft op l ≠ true → DirectChildren c Γ i (n-2) d op w b l r) ∧
      ∀ {y a p h u}, Spine d op w b l y a →
        (nextPair d op w y r).run a = .ok ((p,h),u) →
        (Check.binaryValuesAt d op p h s).run u = .ok (v,z) →
        c.wantAtRec c.unit l.sp = none ∧ bvAt c l.sp = none ∧
        NextChild c Γ i (n-2) d op w a y r u ∧
        Children c Γ d op w b i (budget (bvAt c r.sp).isSome (n-2)) l y a

theorem terms (kind : Typed op) (tree : Spine d op w b x v z)
    (frame : BodyExpr.Frame c.st b Γ c) (scanner : q.toCx = scanCx { c with met := none })
    (ok : visit i q n (.value x) = .ok ()) (layout : lay c.st layDepth v.ty = some σ)
    (skip : c.wantAtRec c.unit x.sp = none ∨ c.met = some (c.unit,x.sp.lo,x.sp.hi))
    (children : Children c Γ d op w b i (n - charge q x.sp) x v z) :
    BodyExpr.Frame c.st z Γ c ∧ ∃ a, tr (n - charge q x.sp) .empty Γ c x = .ok ⟨σ,a⟩ := by
  induction tree generalizing i n σ with
  | @first l r s v z single run =>
    cases i with
    | zero => contradiction
    | succ i =>
      have lex := ((BodyExpr.Lexical.step (d+1)).defaultBinaryAt _ _ _ _ _).run run
      have eff := ((BodyHistory.Pass.step (d+1)).defaultBinaryAt _ _ _ _ _).run (b := true) run
      obtain ⟨room,left,right⟩ := inferredScan (inferred kind) ok
      rw [Children] at children
      exact ⟨frame.transport ⟨lex.1,eff.cur,lex.2,eff.record,eff.staticOnly⟩,
        wrap skip room (directTerms kind run frame scanner left right layout
          ((children rfl).1 single))⟩
  | @step l r s y a p h u v z tree next last ih =>
    cases i with
    | zero => contradiction
    | succ i =>
      obtain ⟨room,left,right⟩ := inferredScan (inferred kind) ok
      rw [Children] at children
      obtain ⟨plain,noBits,child,prior⟩ := (children rfl).2 tree next last
      have free : charge q l.sp = 0 := by
        rw [scanner]; change charge c _ = _; simp [charge,plain]
      have flag : bits q l r = (bvAt c r.sp).isSome := by
        rw [scanBits scanner,noBits]; rfl
      rw [← flag] at prior
      cases d with
      | zero => rw [Check.binaryValuesAt] at last; contradiction
      | succ d =>
        obtain ⟨rfl,output⟩ := typedResult kind last
        obtain ⟨ty,allowed⟩ := output layout
        obtain ⟨input,finish⟩ := nextTerm kind next scanner right ty child
        obtain ⟨mid,term⟩ := ih (prefixScan tree left) input (.inl plain)
          (by rw [free,Nat.sub_zero]; exact prior)
        rw [free,Nat.sub_zero] at term
        obtain ⟨final,rr,rhs⟩ := finish mid
        exact ⟨final,wrap skip room (typedTerms allowed scanner (.inr noBits) rr
          (prefixTerm tree left term) rhs)⟩

def TypedChildren (depth : Nat) (c : Cx) (Γ : TyEnv) (n d : Nat) (op : BinaryOp) (w : Option Check.Ty)
    (b : St) (l r : SExpr) (s : Span) : Prop :=
  if BodyExpr.sameLeft op l then
    ∀ {v z}, (Check.typedChainAt (d+1) op l r w s).run b = .ok (v,z) →
      Children c Γ d op w b (depth+1) n (.mk (.binary op l r) s) v z
  else DirectChildren c Γ depth (n-2) d op w b l r

theorem rhsTyped (kind : Typed op) (fresh : c.met = none)
    (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi))
    (run : (Check.exprAt d (.mk (.binary op l r) s) w).run b = .ok (v,z))
    (frame : BodyExpr.Frame st b Γ c)
    (seen : Scanned (depth+1) (scanCx c) n (.value (.mk (.binary op l r) s)))
    (layout : lay st layDepth v.ty = some σ)
    (children : TypedChildren depth { c with met := mark } Γ (n - charge c s) (d-5) op w b l r s) :
    ∃ t, tr (n - charge c s) .empty Γ { c with met := mark }
      (.mk (.binary op l r) s) = .ok ⟨σ,t⟩ := by
  unfold TypedChildren at children
  split at children
  case isFalse single => exact rhsDirect kind single fresh skip run frame seen layout children
  rename_i same
  let a := { c with met := mark }
  obtain ⟨caller,_,q,scanner,_,ok⟩ := operandScan mark fresh frame seen
  have cost : charge q s = charge c s := by rw [scanner]; rfl
  obtain ⟨i,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
  have body := trace.body
  have intrinsic := trace.intrinsicLayout.trans layout
  rw [← frame.finalState] at intrinsic
  cases i with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ i =>
    obtain ⟨j,rfl,eq⟩ := typedRun kind body
    rw [ite_eq_left same] at eq
    have term := terms (c := a) (i := (depth+1)) kind (spine kind eq) caller scanner ok intrinsic skip
      (by change Children a Γ j op w b (depth+1) (n - charge q s) _ raw mid
          rw [cost]
          exact children eq)
    simpa only [_root_.Surface.Expr.sp,cost] using term.2

end Fold

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Binary
