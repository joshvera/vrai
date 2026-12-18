import Pipeline.Surface.Tr.Whole.Records.BodyStmtRanges
import Pipeline.Surface.Tr.Whole.Records.BodyStmtRhsSlots

/-! F0019, #440. Unary initializer checks use an unannotated operand.
Only a bit-vector operand of not needs recording survival to rule out
the scanner's bitNot limit. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyLimits (Scanned ScanCx typed)
open BodyLimits.Failure (visit expected charge valueSite)
open BodyLayout ValueOperands
open Front (lay layDepth)

variable {st b z : St} {Γ : TyEnv} {c : Cx} {depth d n : Nat} {x : SExpr}
  {v : V} {σ : Ty} {w : Option Check.Ty} {s : Span}
  {mark : Option (Nat × Nat × Nat)}

/-- Neither a bit-vector result nor the Boolean operand check changes
the state after the child has been checked. -/
theorem notOperandRun {arg : V} {u : St}
    (body : (Check.exprBodyAt (d+1) (.mk (.unary .not x) s) w).run b = .ok (v,z))
    (child : (Check.exprAt d x none).run b = .ok (arg,u)) : u = z := by
  rw [Check.exprBodyAt.eq_def] at body
  simp only [_root_.Surface.Expr.k,show (UnaryOp.not == .neg) = false from rfl,
    Bool.false_eq_true,Bool.false_and,Bool.or_false,↓reduceIte] at body
  obtain ⟨_,_,argRun,last⟩ := BodyHistory.bindRun body
  rw [child] at argRun
  cases argRun
  split at last
  · cases last; rfl
  obtain ⟨_,_,ok,done⟩ := BodyHistory.bindRun last
  unfold Check.expectTy at ok
  split at ok
  · cases ok; cases done; rfl
  · obtain ⟨_,_,_,rest⟩ := BodyHistory.bindRun ok
    obtain ⟨_,_,_,bad⟩ := BodyHistory.bindRun rest
    contradiction

theorem rhsNot (fresh : c.met = none)
    (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi))
    (run : (Check.exprAt d (.mk (.unary .not x) s) w).run b = .ok (v,z))
    (frame : BodyExpr.Frame st b Γ c)
    (slots : RhsSlots c b z (.mk (.unary .not x) s))
    (seen : Scanned (depth+1) (scanCx c) n (.value (.mk (.unary .not x) s)))
    (layout : lay st layDepth v.ty = some σ)
    (children : EntryChild { c with met := mark } Γ (n - charge c s - 1) (d-3) b x none depth) :
    ∃ t, tr (n - charge c s) .empty Γ { c with met := mark }
      (.mk (.unary .not x) s) = .ok ⟨σ,t⟩ := by
  let a := { c with met := mark }
  obtain ⟨caller,room,q,scanner,budget,ok⟩ := operandScan mark fresh frame seen
  have plain : (typed q x.sp).any Check.isBv = false := by
    apply Bool.eq_false_iff.mpr
    intro bv
    exact Fault.rejects (d := depth) .unary (.invert bv) ok
  have visitChild : expected depth q (valueBudget q n s) x = .ok () :=
    Edge.passes (d := depth) (child := .expected q (valueBudget q n s) x)
      .unary (.invert plain) ok
  rw [budget] at visitChild
  obtain ⟨i,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
  have body := trace.body
  have intrinsic := trace.intrinsicLayout.trans layout
  cases i with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ i =>
    obtain ⟨arg,u,child,bits | ⟨input,result⟩⟩ := BodyExpr.notRun body
    · have same := notOperandRun body child
      subst u
      have slot := slots.onlyChild trivial run body
        (fun _ => by rw [BodyLimits.Occurrence.visit.eq_def]; rfl) (.here child)
      obtain ⟨t,read,_,eq⟩ := TypeWrite.agreement child frame.recording slot
      rw [eq rfl] at read
      rw [scanner] at plain
      change (c.tyAtRec c.unit x.sp).any Check.isBv = false at plain
      rw [read,Option.any_some,bits] at plain
      contradiction
    rw [result] at intrinsic
    cases intrinsic
    obtain ⟨_,term⟩ := children (σ := .bool) caller child scanner visitChild (by rw [input]; rfl)
    change trAt _ .empty Γ a .bool x = .ok _ at term
    change ∃ t, tr _ .empty Γ a _ = .ok ⟨_,t⟩
    have bypass : a.wantAtRec a.unit s = none ∨
        ∃ dst, a.wantAtRec a.unit s = some dst ∧ (a.met != some (a.unit,s.lo,s.hi)) = false :=
      skipMeeting skip
    rw [show n - charge c s = (n - charge c s - 1)+1 by omega]
    rcases bypass with eq | ⟨_,eq,off⟩ <;>
      simp only [tr, *, Bool.false_eq_true,↓reduceIte,Bind.bind,Except.bind] <;> exact ⟨_,rfl⟩

/-- The translator folds integer and suffixed literals directly.
All other operands are visited at the checked numeric layout. -/
def MinusOperand (depth : Nat) (a : Cx) (Γ : TyEnv) (n d : Nat) (b : St) (x : SExpr) : Prop :=
  (∀ i, x.k ≠ .int i) → (∀ raw, x.k ≠ .bitVec raw) → EntryChild a Γ n d b x none depth

theorem minusScan {q : ScanCx}
    (ok : visit (depth+1) q n (.value (.mk (.unary .neg x) s)) = .ok ())
    (ordinary : ∀ i, x.k ≠ .int i) (unsuffixed : ∀ raw, x.k ≠ .bitVec raw) :
    expected depth q (valueBudget q n s) x = .ok () := by
  apply Edge.passes (d := depth) (child := .expected q (valueBudget q n s) x) .unary _ ok
  simp only [plan]
  exact .one (atType := true)

private theorem minusDigits {q : ScanCx} {p : Span} {raw : String}
    (ok : visit (depth+1) q n (.value (.mk (.unary .neg (.mk (.bitVec raw) p)) s)) = .ok ()) :
    BodyLimits.validLiteral q p (.bitVec raw) = true := by
  have seen : visit depth q (valueBudget q n s) (.value (.mk (.bitVec raw) p)) = .ok () :=
    Edge.passes (d := depth) (child := .job q (valueBudget q n s) (.value (.mk (.bitVec raw) p)))
      .unary (.one (atType := false)) ok
  cases depth with
  | zero => contradiction
  | succ i =>
    apply Classical.byContradiction
    intro bad
    exact Fault.rejects (d := i) (k := .bitVec raw) .digits (.literal (Bool.eq_false_iff.mpr bad)) seen

/-- Outside the signed integer shortcut, minus checks the child
without a hint. Both numeric branches leave its exit state intact. -/
theorem minusOperandRun {arg : V} {u : St}
    (ordinary : ∀ i, x.k ≠ .int i)
    (body : (Check.exprBodyAt (d+1) (.mk (.unary .neg x) s) w).run b = .ok (v,z))
    (child : (Check.exprAt d x none).run b = .ok (arg,u)) : u = z := by
  rw [Check.exprBodyAt.eq_def] at body
  simp only [_root_.Surface.Expr.k,show (UnaryOp.neg == .neg) = true from rfl,
    Bool.true_and,↓reduceIte] at body
  split at body
  · rename_i i h
    exact (ordinary i h).elim
  obtain ⟨_,_,argRun,last⟩ := BodyHistory.bindRun body
  rw [child] at argRun
  cases argRun
  split at last
  · cases last; rfl
  obtain ⟨_,_,ok,done⟩ := BodyHistory.bindRun last
  unfold Check.expectTy at ok
  split at ok
  · cases ok; cases done; rfl
  · obtain ⟨_,_,_,rest⟩ := BodyHistory.bindRun ok
    obtain ⟨_,_,_,bad⟩ := BodyHistory.bindRun rest
    contradiction

/-- A suffixed operand is checked separately, then folded at the
outer width. Only the recorded operand and its digit check are needed,
so the same proof applies in an assignment without a callable owner. -/
theorem minusSuffixTerm {q : ScanCx} {pos : Span} {text : String} {outer} {j : Nat}
    (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi))
    (run : (Check.exprAt d (.mk (.unary .neg (.mk (.bitVec text) pos)) s) w).run b =
      .ok (v,z))
    (active : b.record = true)
    (slots : RhsSlots c b z (.mk (.unary .neg (.mk (.bitVec text) pos)) s))
    (read : BodyExpr.NumericRead c s σ)
    (layout : lay c.st layDepth v.ty = some σ)
    (scanner : q.toCx = scanCx { c with met := outer })
    (ok : visit (depth+1) q n (.value (.mk (.unary .neg (.mk (.bitVec text) pos)) s)) = .ok ()) :
    ∃ t, tr (j+1) .empty Γ { c with met := mark }
      (.mk (.unary .neg (.mk (.bitVec text) pos)) s) = .ok ⟨σ,t⟩ := by
  obtain ⟨i,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
  have body := trace.body
  cases i with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ i =>
    have intrinsic := trace.intrinsicLayout.trans layout
    obtain ⟨_,arg⟩ := BodyExpr.negativeLayout (BodyExpr.negativeRun body) intrinsic
    obtain ⟨_,_,child,input⟩ := arg (fun _ h => nomatch h)
    obtain ⟨_,_,_,_,digitsTrace⟩ := BodyExpr.traceExpr child
    obtain ⟨sign,width,rfl⟩ := digitsTrace.bitLayout input
    cases minusOperandRun (x := .mk (.bitVec text) pos) (fun _ h => nomatch h) body child
    have slot := slots.onlyChild trivial run body
      (fun _ => by rw [BodyLimits.Occurrence.visit.eq_def]; rfl) (.here child)
    obtain ⟨_,typed,_,eq⟩ := TypeWrite.agreement child active slot
    cases eq rfl
    have valid := minusDigits ok
    rw [scanner] at valid
    simp only [Expr.sp] at typed
    have bits : bvAt c pos = some (sign,width) := by
      have childLayout : (c.tyAtRec c.unit pos >>= lay c.st layDepth) = some (.bv sign width) := by
        rw [typed]; exact input
      rw [bvAt,childLayout]
    obtain ⟨_,digits⟩ := BodyExpr.parsedMagnitude (c := c) bits valid
    let a := { c with met := mark }
    have bypass : a.wantAtRec a.unit s = none ∨
        ∃ dst, a.wantAtRec a.unit s = some dst ∧ (a.met != some (a.unit,s.lo,s.hi)) = false :=
      skipMeeting skip
    change (a.tyAtRec a.unit s >>= lay a.st layDepth) = some _ at read
    change ∃ t, tr _ .empty Γ a _ = .ok ⟨_,t⟩
    rcases bypass with eq | ⟨_,eq,off⟩ <;>
      simp only [tr, *,bvAt,Bool.false_eq_true,↓reduceIte] <;>
      simp only [Bind.bind,Except.bind] <;> split <;> exact ⟨_,rfl⟩

/-- After the literal shortcuts, the translator reads the result
width at the sign and translates the operand at that same layout. -/
theorem computedMinus
    (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi))
    (ordinary : ∀ i, x.k ≠ .int i) (unsuffixed : ∀ raw, x.k ≠ .bitVec raw)
    (read : BodyExpr.NumericRead c s σ)
    (shape : σ = .int ∨ ∃ sign width, σ = .bv sign width)
    {child} (term : trAt n .empty Γ { c with met := mark } σ x = .ok child) :
    ∃ t, tr (n+1) .empty Γ { c with met := mark }
      (.mk (.unary .neg x) s) = .ok ⟨σ,t⟩ := by
  let a := { c with met := mark }
  have bypass : a.wantAtRec a.unit s = none ∨
      ∃ dst, a.wantAtRec a.unit s = some dst ∧ (a.met != some (a.unit,s.lo,s.hi)) = false :=
    skipMeeting skip
  change (a.tyAtRec a.unit s >>= lay a.st layDepth) = some σ at read
  change trAt n .empty Γ a σ x = .ok _ at term
  change ∃ t, tr _ .empty Γ a _ = .ok ⟨_,t⟩
  rcases shape with rfl | ⟨_,_,rfl⟩ <;>
    rcases bypass with eq | ⟨_,eq,off⟩ <;>
    rw [tr.eq_def] <;> simp only [*,bvAt,Bool.false_eq_true,↓reduceIte] <;> split
  all_goals first
    | exact (ordinary _ rfl).elim
    | exact (unsuffixed _ rfl).elim
    | exact ⟨_,rfl⟩

theorem rhsMinus (fresh : c.met = none)
    (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi))
    (run : (Check.exprAt d (.mk (.unary .neg x) s) w).run b = .ok (v,z))
    (frame : BodyExpr.Frame st b Γ c)
    (slots : RhsSlots c b z (.mk (.unary .neg x) s))
    (read : BodyExpr.NumericRead c s σ)
    (seen : Scanned (depth+1) (scanCx c) n (.value (.mk (.unary .neg x) s)))
    (layout : lay st layDepth v.ty = some σ)
    (children : MinusOperand depth { c with met := mark } Γ (n - charge c s - 1) (d-3) b x) :
    ∃ t, tr (n - charge c s) .empty Γ { c with met := mark }
      (.mk (.unary .neg x) s) = .ok ⟨σ,t⟩ := by
  let a := { c with met := mark }
  obtain ⟨caller,room,q,scanner,budget,ok⟩ := operandScan mark fresh frame seen
  have bypass : a.wantAtRec a.unit s = none ∨
      ∃ dst, a.wantAtRec a.unit s = some dst ∧ (a.met != some (a.unit,s.lo,s.hi)) = false :=
    skipMeeting skip
  change (a.tyAtRec a.unit s >>= lay a.st layDepth) = some σ at read
  change ∃ t, tr _ .empty Γ a _ = .ok ⟨_,t⟩
  rw [show n - charge c s = (n - charge c s - 1)+1 by omega]
  obtain ⟨i,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
  have body := trace.body
  have intrinsic := trace.intrinsicLayout.trans layout
  cases i with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ i =>
    obtain ⟨shape,arg⟩ := BodyExpr.negativeLayout (BodyExpr.negativeRun body) intrinsic
    by_cases literal : ∃ j, x.k = .int j
    · obtain ⟨k,p⟩ := x
      obtain ⟨j,h⟩ := literal
      cases h
      rcases shape with rfl | ⟨_,_,rfl⟩
      · rcases bypass with eq | ⟨_,eq,off⟩ <;>
          simp only [tr, *,bvAt,Bool.false_eq_true,↓reduceIte] <;> exact ⟨_,rfl⟩
      have valid : BodyLimits.validLiteral q s (.unary .neg (.mk (.int j) p)) = true := by
        apply Classical.byContradiction
        intro bad
        exact Fault.rejects (d := depth) .unary (.literal (Bool.eq_false_iff.mpr bad)) ok
      rw [scanner] at valid
      change BodyLimits.validLiteral a s (.unary .neg (.mk (.int j) p)) = true at valid
      simp only [BodyLimits.validLiteral,BodyLimits.fitsMagnitude,bvAt,read,
        Bool.and_eq_true,↓reduceIte] at valid
      rcases bypass with eq | ⟨_,eq,off⟩ <;>
        simp only [tr, *,bvAt,Bool.false_eq_true,↓reduceIte] <;>
        simp [bvLitAt,checkedBvLit,valid.1,valid.2,Bind.bind,Except.bind,pure,Except.pure]
    have ordinary := not_exists.mp literal
    obtain ⟨_,_,child,input⟩ := arg ordinary
    by_cases fixed : ∃ text, x.k = .bitVec text
    · obtain ⟨k,p⟩ := x
      obtain ⟨text,h⟩ := fixed
      cases h
      rw [← frame.finalState] at layout
      exact minusSuffixTerm (c := c) (outer := none) skip run frame.recording
        slots read layout scanner ok
    have unsuffixed := not_exists.mp fixed
    have checked := minusScan ok ordinary unsuffixed
    rw [budget] at checked
    rw [← frame.finalState] at input
    obtain ⟨_,term⟩ := children ordinary unsuffixed caller child scanner checked input
    change trAt _ .empty Γ a σ x = .ok _ at term
    exact computedMinus (c := c) (mark := mark) skip ordinary unsuffixed read shape term

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
