import Pipeline.Surface.Tr.Whole.Records.BodyStmtChains

/-! F0019, #440. Recover both orders of pairAt without assuming a scalar
type. The sibling on the right goes through exprInnerAt directly. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Binary
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyLimits (Scanned ScanCx)
open BodyLimits.Failure (visit expected charge valueSite)
open BodyLayout ValueOperands
open BodyExpr (NumericRead)
open BodyHistory (bindRun)
open Front (lay layDepth)

variable {st b z u : St} {Γ : TyEnv} {c : Cx} {q : ScanCx} {d n i : Nat}
  {v y p h : V} {σ τ : Ty} {w : Option Check.Ty} {s : Span}
  {x l r : SExpr} {op : BinaryOp} {mark : Option (Nat × Nat × Nat)}

theorem contextUnchanged {test} (run : (Check.needsContext x).run b = .ok (test,z)) : z = b := by
  have one : (BodyExpr.seedIndex [x] [0]).run b =
      .ok (if test then none else some 0,z) := by
    unfold BodyExpr.seedIndex
    rw [List.findM?,StateT.run_bind]
    simp only [show [x][0]! = x from rfl,
      StateT.run_bind,run,BodyHistory.okBind]
    cases test <;> rfl
  exact (BodyExpr.seedIndexRun one).1

private theorem erased (v : V) (st : St) (n : Nat) :
    lay st n (Check.coerce v (Check.erase v.ty)).ty = lay st n v.ty := by
  have eq := BodyExpr.eraseLayout (st := st) (n := n) (t := v.ty)
  have no : Check.narrowsToNat v.ty (Check.erase v.ty) = false := by
    cases v.ty <;> simp only [Check.erase] <;> rfl
  simp only [Check.coerce,no,Bool.false_eq_true,↓reduceIte,Check.coerceTy]
  repeat' first | rfl | exact eq | split

theorem pairCompatible (run : (Check.pairCheckedV v y s).run b = .ok ((p,h),z)) :
    Check.compatible y.ty (Check.siblingTy v.ty) = true ∧ z = b ∧
      ∀ st n, lay st n v.ty = lay st n p.ty := by
  unfold Check.pairCheckedV at run
  obtain ⟨⟨⟩,_,ok,done⟩ := bindRun run
  unfold Check.expectTy at ok
  split at ok
  · cases ok
    split at done <;> cases done
    · exact ⟨by assumption,rfl,fun st n => (erased v st n).symm⟩
    · exact ⟨by assumption,rfl,fun _ _ => rfl⟩
  · obtain ⟨_,_,_,rest⟩ := bindRun ok
    obtain ⟨_,_,_,bad⟩ := bindRun rest
    contradiction

inductive Siblings (d : Nat) (b : St) (l r : SExpr) (z : St) (t : Check.Ty) : Prop where
  | left {v y : V} {u : St} (order : BodyExpr.LeftFirst b l r)
      (lhs : (Check.exprAt d l none).run b = .ok (v,u))
      (rhs : (Check.exprInnerAt (d-1) r (some (Check.siblingTy v.ty))).run u = .ok (y,z))
      (same : Check.compatible y.ty (Check.siblingTy v.ty) = true)
      (inferred : ∀ st n, lay st n v.ty = lay st n t)
  | right {v y : V} {u : St} {w} (order : BodyExpr.RightFirst b l r y w)
      (rhs : (Check.exprAt d r none).run b = .ok (y,u))
      (lhs : (Check.exprAt d l w).run u = .ok (v,z))
      (same : ∀ st n, lay st n v.ty = lay st n y.ty)
      (inferred : ∀ st n, lay st n v.ty = lay st n t)

private theorem hinted (order : BodyExpr.RightFirst b l r y (some y.ty))
    (rhs : (Check.exprAt d r none).run b = .ok (y,u))
    (lhs : (Check.exprAt d l (some y.ty)).run u = .ok (v,z)) : Siblings d b l r z v.ty := by
  obtain ⟨_,_,_,_,trace⟩ := BodyExpr.traceExpr lhs
  exact .right order rhs lhs (fun _ _ => trace.expectedLayout) (fun _ _ => rfl)

theorem siblings (run : (Check.pairAt (d+1) l r).run b = .ok ((p,h),z)) :
    Siblings d b l r z p.ty := by
  rw [Check.pairAt.eq_def] at run
  dsimp only at run
  obtain ⟨_,_,first,more⟩ := bindRun run
  cases contextUnchanged first
  split at more
  · rename_i lit
    obtain ⟨_,_,rhs,more⟩ := bindRun more
    split at more
    · rename_i has
      obtain ⟨_,_,lhs,done⟩ := bindRun more
      cases done
      exact hinted (.literal first lit (by rw [ite_eq_left has])) rhs lhs
    · rename_i no
      obtain ⟨_,_,lhs,done⟩ := bindRun more
      obtain ⟨ok,rfl,layout⟩ := pairCompatible done
      exact .right (.literal first lit (by rw [ite_eq_right no])) rhs lhs
        (fun _ _ => ((BodyExpr.compatibleLayout ok).trans BodyExpr.siblingLayout).symm) layout
  · rename_i other
    obtain ⟨_,_,a,more⟩ := bindRun more
    cases contextUnchanged a
    obtain ⟨_,_,again,more⟩ := bindRun more
    cases contextUnchanged again
    rw [first] at again
    cases again
    split at more
    · rename_i ctx
      obtain ⟨_,_,rhs,more⟩ := bindRun more
      obtain ⟨_,_,lhs,done⟩ := bindRun more
      cases done
      exact hinted (.context a first other ctx) rhs lhs
    · rename_i no
      obtain ⟨_,_,lhs,more⟩ := bindRun more
      cases d with
      | zero => rw [Check.pairRhsAt] at more; contradiction
      | succ d =>
        rw [Check.pairRhsAt.eq_def] at more
        obtain ⟨_,_,rhs,done⟩ := bindRun more
        obtain ⟨ok,rfl,layout⟩ := pairCompatible done
        exact .left ⟨_,_,a,first,other,no⟩ lhs rhs ok layout

theorem innerRead (run : (Check.exprInnerAt d x w).run b = .ok (v,z))
    (active : b.record = true) (slot : TypeWrite.Survives c z x.sp) :
    c.tyAtRec c.unit x.sp = some v.ty := by
  cases d with
  | zero => rw [Check.exprInnerAt] at run; contradiction
  | succ d =>
    obtain ⟨_,body⟩ := BodyExpr.innerRun run
    have record := (((BodyHistory.Pass.step (d+1)).exprInnerAt x w).run (b := true) run).record
    exact slot.2.trans (TypeWrite.inner body run _ (record.trans active) slot.1)

/-- Plain comparison translates the left operand without a target.
The fixed-width path supplies a target to both operands. -/
def OperandTerm (atType : Bool) (c : Cx) (Γ : TyEnv) (n : Nat) (x : SExpr) (σ : Ty) : Prop :=
  if atType then ∃ a, trAt n .empty Γ c σ x = .ok a
  else ∃ a, tr n .empty Γ c x = .ok ⟨σ,a⟩

/-- The subset translation suspends the left set under a let binding
for the right set. All other left operands stay in the caller scope. -/
inductive Side where
  | inferred (r : SExpr)
  | ordered
  | right

def Side.scan (side : Side) (q : ScanCx) (x : SExpr) : Bool :=
  match side with
  | .inferred r => bits q x r
  | _ => true

def Side.term (side : Side) (q : ScanCx) (c : Cx) (Γ : TyEnv) (n : Nat) (x : SExpr) (σ : Ty) : Prop :=
  match side, σ with
  | .ordered, .set t =>
    ∃ a, trAt n .empty (Γ.extend (c.temp "subsetS") (.set t)) c.deeper (.set t) x = .ok a
  | _, _ => OperandTerm (side.scan q x) c Γ n x σ

inductive CheckChild (d : Nat) (b : St) (x : SExpr) (w : Option Check.Ty) (v : V) (z : St) : Prop where
  | full (run : (Check.exprAt d x w).run b = .ok (v,z))
  | inner (run : (Check.exprInnerAt d x w).run b = .ok (v,z))

def OperandChild (c : Cx) (Γ : TyEnv) (i n d : Nat) (b : St) (x : SExpr)
    (w : Option Check.Ty) (v : V) (z : St) (side : Side) : Prop :=
  ∀ {q}, BodyExpr.Frame c.st b Γ c → CheckChild d b x w v z →
    ScanCx.toCx q = scanCx { c with met := none } → (input q (side.scan q x) n x).run i = .ok () →
    TypeWrite.Survives c z x.sp ∧
    ∀ {σ}, lay c.st layDepth v.ty = some σ → side.term q c Γ n x σ

theorem operandTerm {side : Side} (frame : BodyExpr.Frame c.st b Γ c) (check : CheckChild d b x w v z)
    (scanner : q.toCx = scanCx { c with met := none })
    (scan : (input q (side.scan q x) n x).run i = .ok ())
    (child : OperandChild c Γ i n d b x w v z side) :
    ∃ σ, lay c.st layDepth v.ty = some σ ∧ NumericRead c x.sp σ ∧ side.term q c Γ n x σ := by
  obtain ⟨slot,terms⟩ := child frame check scanner scan
  have site : BodyLimits.site q x.sp = .ok () := by
    cases bit : side.scan q x <;> rw [bit] at scan
    · cases i with
      | zero => contradiction
      | succ i => exact (valueSite (d := i) (n := n) scan).1
    · exact expectedSite (i := i) (n := n) scan
  rw [scanner] at site
  have read : ∃ t, c.tyAtRec c.unit x.sp = some t ∧ Check.compatible t v.ty = true := by
    cases check with
    | full run =>
      obtain ⟨t,look,ok,_⟩ := TypeWrite.agreement run frame.recording slot
      exact ⟨t,look,ok⟩
    | inner run => exact ⟨_,innerRead run frame.recording slot,TypeWrite.compatibleSelf _⟩
  obtain ⟨t,look,ok⟩ := read
  obtain ⟨σ,seen⟩ := BodyExpr.siteLayout (c := scanCx { c with met := none }) site look
  change lay c.st layDepth t = some σ at seen
  have layout := (BodyExpr.compatibleLayout ok).symm.trans seen
  refine ⟨σ,layout,?_,terms layout⟩
  unfold NumericRead
  rw [look]
  exact seen

def SiblingChildren (side : Side) (c : Cx) (Γ : TyEnv) (i n d : Nat) (b : St) (l r : SExpr) (z : St) : Prop :=
  (∀ {v y u}, BodyExpr.LeftFirst b l r →
    (Check.exprAt d l none).run b = .ok (v,u) →
    (Check.exprInnerAt (d-1) r (some (Check.siblingTy v.ty))).run u = .ok (y,z) →
    OperandChild c Γ i n d b l none v u side ∧
    OperandChild c Γ i n (d-1) u r (some (Check.siblingTy v.ty)) y z .right) ∧
  (∀ {v y u w}, BodyExpr.RightFirst b l r y w →
    (Check.exprAt d r none).run b = .ok (y,u) →
    (Check.exprAt d l w).run u = .ok (v,z) →
    OperandChild c Γ i n d b r none y u .right ∧
    OperandChild c Γ i n d u l w v z side)

theorem siblingTerms {t} {side : Side} (tree : Siblings d b l r z t) (frame : BodyExpr.Frame c.st b Γ c)
    (scanner : q.toCx = scanCx { c with met := none })
    (left : (input q (side.scan q l) n l).run i = .ok ()) (right : expected i q n r = .ok ())
    (children : SiblingChildren side c Γ i n d b l r z) :
    ∃ σ, lay c.st layDepth t = some σ ∧ NumericRead c l.sp σ ∧ NumericRead c r.sp σ ∧
      side.term q c Γ n l σ ∧ ∃ a, trAt n .empty Γ c σ r = .ok a := by
  cases tree with
  | left order lhs rhs same inferred =>
    obtain ⟨a,h⟩ := children.1 order lhs rhs
    obtain ⟨σ,lt,rl,tl⟩ := operandTerm frame (.full lhs) scanner left a
    obtain ⟨τ,rt,rr,tr⟩ := operandTerm (side := .right) (i := i) (n := n)
      (frame.transport (BodyExpr.exprPreserves lhs))
      (.inner rhs) scanner right h
    rw [BodyExpr.compatibleLayout same,BodyExpr.siblingLayout,lt] at rt
    cases rt
    exact ⟨_,(inferred _ _).symm.trans lt,rl,rr,tl,tr⟩
  | right order rhs lhs same inferred =>
    obtain ⟨h,a⟩ := children.2 order rhs lhs
    obtain ⟨τ,rt,rr,tr⟩ := operandTerm (side := .right) (i := i) (n := n)
      frame (.full rhs) scanner right h
    obtain ⟨σ,lt,rl,tl⟩ := operandTerm (frame.transport (BodyExpr.exprPreserves rhs))
      (.full lhs) scanner left a
    have eq := lt.symm.trans ((same _ _).trans rt)
    cases eq
    exact ⟨_,(inferred _ _).symm.trans lt,rl,rr,tl,tr⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Binary
