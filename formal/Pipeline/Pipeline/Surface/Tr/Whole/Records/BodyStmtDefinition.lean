import Pipeline.Surface.Tr.Whole.Records.BodyExprResolution
import Pipeline.Surface.Tr.Whole.Records.BodyRecordReceiver
import Pipeline.Surface.Tr.Whole.Records.BodyStmtTuples
import Pipeline.Surface.Tr.Whole.Records.BodyStmtDefinitionIf
import Pipeline.Surface.Tr.Whole.Records.BodyStmtAtomRows
import Pipeline.Surface.Tr.Whole.Records.BodyRecordLocalScan
import Pipeline.Surface.Tr.Whole.Records.BodyExprIfRows

/-! F0019, #440. A constant definition has an ordinary assignment
visit even when a specialized caller reads the constant. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA
open _root_.Surface.Check (St)
open BodyHistory
open BodyLimits (ScanCx)
open BodyLimits.Failure (expected destination)
open BodyLayout.PathVisit (home)
open Front (lay layDepth)

variable {st b : St} {d n depth : Nat} {Γ : TyEnv} {c : Cx} {σ : Ty}
  {q : ScanCx} {t src : Check.Ty} {e : SExpr} {s : Span}
  {p : _root_.Surface.Path} {mark : Option (Nat × Nat × Nat)}

theorem StmtPath.definitionCaller {rs : BodyLimits.RequestRoots st} {tail step xs g model}
    (history : History g model st) (selected : BodyLimits.roots st = .ok rs)
    (path : StmtPath rs tail step d b xs n Γ c) :
    ∃ i block, At history i block ∧ c.key = block.key := by
  induction path with
  | root entry _ =>
    obtain ⟨i,block,atJob,_,_,_,_,_,_,key⟩ := RhsSlots.selectedEntry history selected entry
    exact ⟨i,block,atJob,key⟩
  | suffix _ _ move ih =>
    obtain ⟨i,block,atJob,key⟩ := ih
    exact ⟨i,block,atJob,(congrArg Cx.key (moveCaller move)).trans key⟩

namespace Paths

/-- The definition scan uses the path's declared destination and
the assignment's own source slot. Its at-type budget is one smaller. -/
theorem definitionDest {outer : Option (Nat × Nat × Nat)} (same : q.toCx = scanCx { c with met := outer })
    (scan : destination depth q n t e = .ok ())
    (read : c.tyAtRec c.unit e.sp = some src)
    (layout : lay c.st layDepth t = some σ)
    (child : ∀ k, n = k+2 → expected depth q (k+1) e = .ok () →
      ∃ a, trAt (k+1) .empty Γ c σ e = .ok a) :
    ∃ a, trDest n .empty Γ c t σ e = .ok a := by
  have pass := BodyRecords.destinationExpected scan
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := by
    have room : n-1 ≠ 0 := by
      intro exhausted
      obtain ⟨_,err⟩ := BodyLimits.Failure.expectedZero (d := depth) (c := q) (e := e)
      rw [exhausted,err] at pass
      contradiction
    exact ⟨n-2,by omega⟩
  obtain ⟨a,atTy⟩ := child k rfl pass
  rw [trDest]
  by_cases met : (c.wantAtRec c.unit e.sp).isSome
  · simp only [met,↓reduceIte,atTy]; exact ⟨_,rfl⟩
  have plain : c.wantAtRec c.unit e.sp = none := by
    cases h : c.wantAtRec c.unit e.sp <;> simp_all only [Option.isSome_some,not_true_eq_false]
  simp only [plain,Option.isSome_none,Bool.false_eq_true,↓reduceIte]
  by_cases nested : natNested t
  · have conversion : BodyLimits.conversion q e.sp 64 src t = .ok () := by
      rw [BodyLimits.Failure.destinationRun] at scan
      have typed : BodyLimits.typed q e.sp = some src := by rw [same]; exact read
      have noWant : q.wantAtRec q.unit e.sp = none := by rw [same]; exact plain
      simp only [nested,noWant,Option.isNone_none,Bool.and_self,typed,↓reduceIte] at scan
      exact (BodyLimits.splitRun scan).choose_spec.1
    obtain ⟨term,ok⟩ := Destination.natMeetTerm conversion layout a
    exact ⟨term,by simp [nested,read,atTy,ok,Bind.bind,Except.bind,pure,Except.pure,Tm.at?,Tm.cast]⟩
  by_cases scalar : t == .nat
  · cases eq_of_beq scalar
    change some Ty.int = some σ at layout
    cases layout
    obtain ⟨term,ok⟩ := BodyExpr.toNatTerm (c.temp "n") a
    exact ⟨term,by simp [natNested,natDest,atTy,ok,Bind.bind,Except.bind,pure,Except.pure,Tm.at?,Tm.cast]⟩
  exact ⟨a,by simp [nested,natDest,scalar,atTy,Bind.bind,Except.bind,pure,Except.pure]⟩

/-- Ordinary scalar definitions which need no recursive value. The
integer case excludes a fixed-width read at the assignment site. -/
inductive DirectDefinition (c : Cx) : SExpr → Ty → Prop where
  | boolean {s flag} :
      DirectDefinition c (.mk (.bool flag) s) .bool
  | integer {s i}
      (ordinary : BodyExpr.NumericRead c s .int) :
      DirectDefinition c (.mk (.int i) s) .int
  | negative {s i pos}
      (ordinary : BodyExpr.NumericRead c s .int) :
      DirectDefinition c (.mk (.unary .neg (.mk (.int i) pos)) s) .int
  | suffixed {s raw sign width}
      (digits : BodyExpr.NumericRead c s (.bv sign width)) :
      DirectDefinition c (.mk (.bitVec raw) s) (.bv sign width)
  | minusSuffix {s raw pos sign width}
      (digits : BodyExpr.NumericRead c s (.bv sign width)) :
      DirectDefinition c (.mk (.unary .neg (.mk (.bitVec raw) pos)) s) (.bv sign width)

/-- The ordinary Boolean case needs only its syntax. Recover the
source layout from the actual assignment before using the conversion. -/
theorem DirectDefinition.source (direct : DirectDefinition c e σ)
    {w z v} (run : (Check.exprAt d e w).run b = .ok (v,z))
    (read : c.tyAtRec c.unit e.sp = some src) (ok : Check.compatible src v.ty = true) :
    BodyExpr.NumericRead c e.sp σ := by
  cases direct with
  | integer numeric | negative numeric | suffixed numeric | minusSuffix numeric => exact numeric
  | boolean =>
    obtain ⟨i,raw,mid,_,trace⟩ := BodyExpr.traceExpr run
    have checked := trace.body
    have layout : lay c.st layDepth src = lay c.st layDepth raw.ty :=
      (BodyExpr.compatibleLayout ok).trans trace.intrinsicLayout.symm
    cases i with
    | zero => rw [Check.exprBodyAt] at checked; contradiction
    | succ i =>
      rw [Check.exprBodyAt.eq_def] at checked
      simp only [Expr.k] at checked
      cases checked
      exact Option.bind_eq_some_iff.mpr ⟨_,read,layout⟩

/-- Recover the assignment result's layout without requiring the
checker to preserve its type syntactically across coercion. -/
theorem resultLayout {u : Check.Ty}
    (read : c.tyAtRec c.unit s = some src) (ok : Check.compatible src u = true)
    (numeric : BodyExpr.NumericRead c s σ) : lay c.st layDepth u = some σ := by
  rw [← BodyExpr.compatibleLayout ok]
  obtain ⟨_,hit,ly⟩ := Option.bind_eq_some_iff.mp numeric
  cases Option.some.inj (hit.symm.trans read)
  exact ly

theorem DirectDefinition.term (direct : DirectDefinition c e σ)
    {w z v} (run : (Check.exprAt d e w).run b = .ok (v,z))
    (active : b.record = true) (slots : RhsSlots c b z e)
    (ok : Check.compatible src v.ty = true)
    {outer : Option (Nat × Nat × Nat)} (same : q.toCx = scanCx { c with met := outer })
    (read : c.tyAtRec c.unit e.sp = some src) (pass : expected depth q (n+1) e = .ok ())
    (target : ∀ dst, c.wantAtRec c.unit e.sp = some dst → lay c.st layDepth dst = some σ) :
    ∃ a, trAt (n+1) .empty Γ c σ e = .ok a := by
  have regular : BodyLimits.Failure.immediate q e = false := by
    rw [same]
    cases direct with
    | boolean | suffixed | minusSuffix =>
      simp only [BodyLimits.Failure.immediate,Expr.k]
      split <;> first | rfl | (rename_i bad; exact nomatch bad)
    | @integer s i ordinary | @negative s i _ ordinary =>
      simp only [BodyLimits.Failure.immediate,Expr.k,Expr.sp]
      split <;> first | rfl | contradiction | skip
      · rename_i hit _
        change c.tyAtRec c.unit s = some _ at hit
        obtain ⟨t,read,ly⟩ := Option.bind_eq_some_iff.mp ordinary
        obtain ⟨_,_,impossible⟩ := BodyExpr.bitsLayout ly (Option.some.inj (read.symm.trans hit))
        contradiction
  rw [BodyLimits.Failure.expectedSucc,regular] at pass
  cases depth with
  | zero => contradiction
  | succ depth =>
    have room := (BodyLimits.Failure.valueSite pass).2
    rw [same] at room
    change BodyLimits.Failure.charge c e.sp < n at room
    apply (BodyExpr.readyOfValue ?_ ?_).2
    · cases direct <;> simp [Expr.k]
    · refine visitedValue (c := { c with met := outer }) (m := c.met) same pass read target ?_
      intro j m enough _ skip
      change n - BodyLimits.Failure.charge c e.sp ≤ j at enough
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      change c.wantAtRec c.unit e.sp = none ∨ m = some (c.unit,e.sp.lo,e.sp.hi) at skip
      let inner := { c with met := m }
      have bypass : inner.wantAtRec inner.unit e.sp = none ∨
          (∃ dst, inner.wantAtRec inner.unit e.sp = some dst ∧
            (inner.met != some (inner.unit,e.sp.lo,e.sp.hi)) = false) := by
        rcases skip with plain | rfl
        · exact .inl plain
        cases h : inner.wantAtRec inner.unit e.sp with
        | none => exact .inl rfl
        | some dst => exact .inr ⟨dst,rfl,by simp [inner]⟩
      change ∃ a, tr (i+1) .empty Γ inner e = .ok ⟨σ,a⟩
      cases direct with
      | boolean =>
        simp only [Expr.sp] at bypass
        rcases bypass with eq | ⟨_,eq,off⟩ <;>
          simp only [tr, *, Bool.false_eq_true,↓reduceIte] <;> exact ⟨_,rfl⟩
      | @minusSuffix s raw pos sign width numeric =>
        exact minusSuffixTerm (c := c) (s := s) (mark := m) (outer := outer)
          skip run active slots numeric (resultLayout read ok numeric) same pass
      | @suffixed s raw sign width numeric =>
        have digits : bvAt inner s = some (sign,width) := by
          change bvAt c s = _
          unfold BodyExpr.NumericRead at numeric
          rw [bvAt,numeric]
        have leaf : RhsLeaf (.mk (.bitVec raw) s) := .inr ⟨_,rfl⟩
        have valid := (leaf.visited (depth := depth) same pass).2.2
        obtain ⟨_,parsed⟩ := BodyExpr.parsedMagnitude (c := inner) digits valid
        simp only [Expr.sp] at bypass
        rcases bypass with eq | ⟨_,eq,off⟩ <;>
          simp only [tr, *, Bool.false_eq_true,↓reduceIte] <;> exact ⟨_,rfl⟩
      | @integer s _ ordinary | @negative s _ _ ordinary =>
        have digits : bvAt inner s = none := by
          unfold BodyExpr.NumericRead at ordinary
          change bvAt c s = none
          rw [bvAt,ordinary]
        simp only [Expr.sp] at bypass
        rcases bypass with eq | ⟨_,eq,off⟩ <;>
          simp only [tr, *, Bool.false_eq_true,↓reduceIte] <;> exact ⟨_,rfl⟩

/-- A fixed-width integer may be consumed by the expected-type
shortcut or visited as a value. Either scan validates the magnitude. -/
theorem ImmediateDefinition.term (literal : BodyExpr.BVLiteral σ e)
    (numeric : BodyExpr.NumericRead q e.sp σ)
    (pass : expected depth q (n+1) e = .ok ()) :
    ∃ a, trAt (n+1) .empty Γ c σ e = .ok a := by
  rw [BodyLimits.Failure.expectedSucc] at pass
  have check : BodyLimits.literalCheck q e.sp e.k = .ok () := by
    split at pass
    · exact (BodyLimits.splitRun pass).choose_spec.2
    cases depth with
    | zero => contradiction
    | succ depth =>
      have leaf : BodyLimits.Failure.Leaf e.k none := by
        cases literal
        · exact .integer
        · exact .negative
      obtain ⟨clean,room⟩ := BodyLimits.Failure.valueSite pass
      rw [BodyLimits.Failure.leafRun (d := depth) (e := e) leaf clean room] at pass
      exact pass
  have valid : BodyLimits.validLiteral q e.sp e.k = true := by
    cases ok : BodyLimits.validLiteral q e.sp e.k with
    | false => rw [BodyLimits.literalCheck,ok] at check; contradiction
    | true => rfl
  apply literal.argument
  unfold BodyExpr.NumericRead at numeric
  cases literal <;> simp only [BodyLimits.validLiteral,BodyLimits.fitsMagnitude,bvAt,
    Expr.k,numeric,Bool.and_eq_true,Bool.false_eq_true,↓reduceIte] at valid <;> exact valid

/-- The grammar of scalar constant definitions with unary operators.
The checker determines the layout at each operand. -/
inductive ScalarDefinition : SExpr → Prop where
  | literal {s flag} : ScalarDefinition (.mk (.bool flag) s)
  | integer {s i} : ScalarDefinition (.mk (.int i) s)
  | digits {s text} : ScalarDefinition (.mk (.bitVec text) s)
  | invert {s x} : ScalarDefinition x → ScalarDefinition (.mk (.unary .not x) s)
  | minus {s x} : ScalarDefinition x → ScalarDefinition (.mk (.unary .neg x) s)

private theorem operandBudget {j outer}
    (same : q.toCx = scanCx { c with met := outer })
    (enough : n - BodyLimits.Failure.charge c s ≤ j) :
    BodyLayout.valueBudget q n s ≤ j-1 := by
  unfold BodyLayout.valueBudget
  rw [same]
  exact Nat.sub_le_sub_right enough 1

/-- A unary operator or projection finishes checking its body at the operand exit.
The conversion marker
may change, but a local operand still has the parent's lexical environment. -/
def SingleChild (q : ScanCx) (c : Cx) (Γ : TyEnv) (d : Nat) (b : St) (w : Option Check.Ty)
    (parent x : SExpr) (σ : Ty) : Prop :=
  ∀ {i m u arg k h}, (Check.exprAt i x none).run b = .ok (arg,u) → DefinitionSites q b u x →
    (∀ {stop}, BodyExpr.ExitInterval stop d b parent w → Pass.During u stop) →
    expected h q k x = .ok () → lay c.st layDepth arg.ty = some σ →
    ∃ t, trAt k .empty Γ { c with met := m } σ x = .ok t

open BodyLayout ValueOperands in
/-- A Boolean negation checks its operand without a hint. The scan
excludes bitwise negation at the recorded operand slot. -/
theorem invertValue {z v w outer x pos}
    (run : (Check.exprAt d (.mk (.unary .not x) pos) w).run b = .ok (v,z))
    (active : b.record = true) (sites : DefinitionSites q b z (.mk (.unary .not x) pos))
    (same : q.toCx = scanCx { c with met := outer })
    (pass : BodyLimits.Failure.visit depth q n (.value (.mk (.unary .not x) pos)) = .ok ())
    (layout : lay c.st layDepth v.ty = some σ)
    (operand : SingleChild q c Γ d b w (.mk (.unary .not x) pos) x .bool) :
    ∃ t, tr n .empty Γ c (.mk (.unary .not x) pos) = .ok ⟨σ,t⟩ := by
  cases depth with
  | zero => contradiction
  | succ depth =>
    obtain ⟨site,room⟩ := BodyLimits.Failure.valueSite pass
    obtain ⟨_,read,_,_,target⟩ :=
      DefinitionSites.root (c := c) sites run active same site layout
    rw [same] at room
    change BodyLimits.Failure.charge c pos < n at room
    have plain : (BodyLimits.typed q x.sp).any Check.isBv = false := by
      apply Bool.eq_false_iff.mpr
      intro bv
      exact Fault.rejects (d := depth) .unary (.invert bv) pass
    have next : expected depth q (valueBudget q n pos) x = .ok () :=
      Edge.passes (d := depth) (child := .expected q (valueBudget q n pos) x)
        .unary (.invert plain) pass
    obtain ⟨i,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
    have body := trace.body
    have intrinsic := trace.intrinsicLayout.trans layout
    cases i with
    | zero => rw [Check.exprBodyAt] at body; contradiction
    | succ i =>
      obtain ⟨arg,u,child,kind⟩ := BodyExpr.notRun body
      obtain rfl := notOperandRun body child
      have sub : DefinitionSites q b u x := DefinitionSites.single .unary sites run body
      rcases kind with bits | ⟨input,result⟩
      · obtain ⟨_,slot,_,eq⟩ := TypeWrite.agreement child active (sub.checked (.here child)).1
        rw [eq rfl] at slot
        unfold BodyLimits.typed at plain
        rw [slot,Option.any_some,bits] at plain
        contradiction
      rw [result] at intrinsic
      cases intrinsic
      refine visitedValue (c := { c with met := outer }) (m := c.met) same pass read target ?_
      intro j m enough _ skip
      change n - BodyLimits.Failure.charge c pos ≤ j at enough
      let a := { c with met := m }
      obtain ⟨_,term⟩ := operand (m := m) child sub
        (fun later => later.after rfl body) next (by rw [input]; rfl)
      have bound := operandBudget (c := c) same enough
      have operand := Fuel.atType bound term
      change trAt (j-1) .empty Γ a .bool x = .ok _ at operand
      have bypass : a.wantAtRec a.unit pos = none ∨
          ∃ dst, a.wantAtRec a.unit pos = some dst ∧
            (a.met != some (a.unit,pos.lo,pos.hi)) = false :=
        skipMeeting (c := c) (s := pos) (mark := m) skip
      change ∃ t, tr j .empty Γ a _ = .ok ⟨_,t⟩
      rw [show j = j-1+1 by omega]
      rcases bypass with eq | ⟨_,eq,off⟩ <;>
        simp only [tr, *, Bool.false_eq_true,↓reduceIte,Bind.bind,Except.bind] <;> exact ⟨_,rfl⟩

private theorem minusRegular {x : SExpr} (ordinary : ∀ i, x.k ≠ .int i) :
    BodyLimits.Failure.immediate q (.mk (.unary .neg x) s) = false := by
  obtain ⟨k,p⟩ := x
  simp only [BodyLimits.Failure.immediate,Expr.k]
  split <;> first | rfl | contradiction | (rename_i bad; cases bad; exact (ordinary _ rfl).elim)

open BodyLayout ValueOperands in
/-- Outside the literal shortcuts the operand gets its own visit at
the result layout, including for computations at a fixed width. -/
theorem computedValue {z v w outer x pos}
    (ordinary : ∀ i, Expr.k x ≠ .int i) (unsuffixed : ∀ raw, Expr.k x ≠ .bitVec raw)
    (run : (Check.exprAt d (.mk (.unary .neg x) pos) w).run b = .ok (v,z))
    (active : b.record = true) (sites : DefinitionSites q b z (.mk (.unary .neg x) pos))
    (same : q.toCx = scanCx { c with met := outer })
    (pass : BodyLimits.Failure.visit depth q n (.value (.mk (.unary .neg x) pos)) = .ok ())
    (layout : lay c.st layDepth v.ty = some σ)
    (operand : SingleChild q c Γ d b w (.mk (.unary .neg x) pos) x σ) :
    ∃ t, tr n .empty Γ c (.mk (.unary .neg x) pos) = .ok ⟨σ,t⟩ := by
  cases depth with
  | zero => contradiction
  | succ depth =>
    obtain ⟨site,room⟩ := BodyLimits.Failure.valueSite pass
    obtain ⟨_,read,_,numeric,target⟩ :=
      DefinitionSites.root (c := c) sites run active same site layout
    rw [same] at room
    change BodyLimits.Failure.charge c pos < n at room
    have next := minusScan (depth := depth) pass ordinary unsuffixed
    obtain ⟨i,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
    have body := trace.body
    cases i with
    | zero => rw [Check.exprBodyAt] at body; contradiction
    | succ i =>
      obtain ⟨shape,arg⟩ := BodyExpr.negativeLayout (BodyExpr.negativeRun body)
        (trace.intrinsicLayout.trans layout)
      obtain ⟨_,u,child,input⟩ := arg ordinary
      obtain rfl := minusOperandRun ordinary body child
      have sub : DefinitionSites q b u x := DefinitionSites.single .unary sites run body
      refine visitedValue (c := { c with met := outer }) (m := c.met) same pass read target ?_
      intro j m enough _ skip
      change n - BodyLimits.Failure.charge c pos ≤ j at enough
      obtain ⟨_,term⟩ := operand (m := m) child sub
        (fun later => later.after rfl body) next input
      have bound := operandBudget (c := c) same enough
      rw [show j = j-1+1 by omega]
      exact computedMinus (c := c) (mark := m) skip ordinary unsuffixed numeric shape
        (Fuel.atType bound term)

open BodyLayout ValueOperands in
theorem ScalarDefinition.term {z v w outer} (form : ScalarDefinition e)
    (run : (Check.exprAt d e w).run b = .ok (v,z))
    (active : b.record = true) (sites : DefinitionSites q b z e)
    (same : q.toCx = scanCx { c with met := outer })
    (pass : expected depth q n e = .ok ())
    (layout : lay c.st layDepth v.ty = some σ) :
    ∃ a, trAt n .empty Γ c σ e = .ok a := by
  induction form generalizing d n depth w v z c σ
  all_goals
    cases n
    · rw [BodyLimits.Failure.expectedZero.choose_spec] at pass
      contradiction
  all_goals
    obtain ⟨src,read,ok,numeric,target⟩ :=
      DefinitionSites.root (c := c) sites run active same (expectedSite pass) layout
    have slots : RhsSlots c b z _ := fun _ {_ _} child => by
      have keep := (sites.checked child).1
      rw [same] at keep
      exact keep
  case literal.succ s flag n =>
    have direct := DirectDefinition.boolean (c := c) (s := s) (flag := flag)
    have source := direct.source run read ok
    have eq : σ = .bool := Option.some.inj (layout.symm.trans (resultLayout read ok source))
    subst σ
    exact direct.term run active slots ok same read pass target
  case integer.succ pos value n =>
    obtain ⟨i,_,_,_,trace⟩ := BodyExpr.traceExpr run
    have body := trace.body
    have intrinsic := trace.intrinsicLayout.trans layout
    cases i with
    | zero => rw [Check.exprBodyAt] at body; contradiction
    | succ i =>
      rcases BodyExpr.intRun body with ty | ⟨_,_,ty,_⟩
      · rw [ty] at intrinsic
        cases intrinsic
        exact (DirectDefinition.integer numeric).term run active slots ok same read pass target
      obtain ⟨_,_,rfl⟩ := BodyExpr.bitsLayout intrinsic ty
      exact ImmediateDefinition.term .pos (by rw [same]; exact numeric) pass
  case digits.succ pos text n =>
    obtain ⟨i,_,_,_,trace⟩ := BodyExpr.traceExpr run
    have body := trace.body
    cases i with
    | zero => rw [Check.exprBodyAt] at body; contradiction
    | succ i =>
      obtain ⟨_,_,ty⟩ := BodyExpr.bitRun body
      obtain ⟨_,_,rfl⟩ := BodyExpr.bitsLayout (trace.intrinsicLayout.trans layout) ty
      exact (DirectDefinition.suffixed numeric).term run active slots ok same read pass target
  case minus.succ pos x form ih n =>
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
        · exact (DirectDefinition.negative numeric).term run active slots ok same read pass target
        exact ImmediateDefinition.term .neg (by rw [same]; exact numeric) pass
      have ordinary := not_exists.mp literal
      obtain ⟨_,u,child,input⟩ := arg ordinary
      by_cases fixed : ∃ text, x.k = .bitVec text
      · obtain ⟨k,p⟩ := x
        obtain ⟨text,h⟩ := fixed
        cases h
        obtain ⟨_,_,_,_,digitsTrace⟩ := BodyExpr.traceExpr child
        obtain ⟨_,_,rfl⟩ := digitsTrace.bitLayout input
        exact (DirectDefinition.minusSuffix numeric).term run active slots ok same read pass target
      have unsuffixed := not_exists.mp fixed
      rw [BodyLimits.Failure.expectedSucc,minusRegular ordinary] at pass
      apply (BodyExpr.readyOfValue (by simp [Expr.k]) ?_).2
      refine computedValue ordinary unsuffixed run active sites same pass layout ?_
      intro d m u arg k h child sub _ next ty
      exact ih (c := { c with met := m }) child sub same next ty
  case invert.succ pos x form ih n =>
    rw [BodyLimits.Failure.expectedSucc,show BodyLimits.Failure.immediate q
      (.mk (.unary .not x) pos) = false by
        simp only [BodyLimits.Failure.immediate,Expr.k]
        split <;> first | rfl | (rename_i bad; exact nomatch bad)] at pass
    apply (BodyExpr.readyOfValue (by simp [Expr.k]) ?_).2
    refine invertValue run active sites same pass layout ?_
    intro i m u arg k h child sub _ next ty
    exact ih (c := { c with met := m }) child sub same next ty

/-- Away from the two literal shortcuts the successful at-type
translation already contains a successful value at the lower fuel. -/
private theorem valueFromTerm {a}
    (plain : ¬ BodyExpr.BVLiteral σ e) (other : ¬ ∃ es, e.k = .set es)
    (term : trAt (n+1) .empty Γ c σ e = .ok a) :
    ∃ t, tr n .empty Γ c e = .ok ⟨σ,t⟩ := by
  simp only [trAt.eq_def] at term
  split at term
  · exact (plain .pos).elim
  · exact (plain .neg).elim
  · exact (other ⟨_,rfl⟩).elim
  cases result : tr n .empty Γ c e with
  | error => rw [result] at term; contradiction
  | ok out =>
    obtain ⟨ty,t⟩ := out
    rw [result] at term
    change Tm.at? t σ "an expression" = .ok a at term
    unfold Tm.at? at term
    split at term
    · rename_i eq
      subst ty
      exact ⟨_,rfl⟩
    contradiction

/-- Tuple positions ask for values. An unsuffixed bit-vector literal
there consumes a value visit, including its conversion charge. -/
theorem ScalarDefinition.value {z v w outer} (form : ScalarDefinition e)
    (run : (Check.exprAt d e w).run b = .ok (v,z))
    (active : b.record = true) (sites : DefinitionSites q b z e)
    (same : q.toCx = scanCx { c with met := outer })
    (pass : BodyLimits.Failure.visit depth q n (.value e) = .ok ())
    (layout : lay c.st layDepth v.ty = some σ) :
    ∃ t, tr n .empty Γ c e = .ok ⟨σ,t⟩ := by
  cases depth with
  | zero => contradiction
  | succ depth =>
    obtain ⟨site,room⟩ := BodyLimits.Failure.valueSite pass
    obtain ⟨_,read,_,numeric,target⟩ :=
      DefinitionSites.root (c := c) sites run active same site layout
    by_cases literal : BodyExpr.BVLiteral σ e
    · have leaf : RhsLeaf e := by
        cases literal
        · exact .inl ⟨none,.integer⟩
        · exact .inl ⟨none,.negative⟩
      obtain ⟨kind,pos⟩ := e
      have valid := (leaf.visited (depth := depth) same pass).2.2
      rw [same] at room
      change BodyLimits.Failure.charge c pos < n at room
      refine visitedValue (c := { c with met := outer }) (m := c.met) same pass read target ?_
      intro j m enough _ skip
      change n - BodyLimits.Failure.charge c pos ≤ j at enough
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      let a := { c with met := m }
      have bypass : a.wantAtRec a.unit pos = none ∨
          ∃ dst, a.wantAtRec a.unit pos = some dst ∧
            (a.met != some (a.unit,pos.lo,pos.hi)) = false :=
        skipMeeting (c := c) (s := pos) (mark := m) skip
      change (a.tyAtRec a.unit pos >>= lay a.st layDepth) = some σ at numeric
      change BodyLimits.validLiteral a pos kind = true at valid
      change ∃ t, tr (i+1) .empty Γ a _ = .ok ⟨_,t⟩
      cases literal <;>
        simp only [BodyLimits.validLiteral,BodyLimits.fitsMagnitude,bvAt,numeric,
          Bool.and_eq_true,Bool.false_eq_true,↓reduceIte] at valid <;>
        rcases bypass with eq | ⟨_,eq,off⟩ <;>
        simp only [tr, *,bvAt,Bool.false_eq_true,↓reduceIte] <;>
        simp [bvLitAt,checkedBvLit,valid.1,valid.2,Bind.bind,Except.bind,pure,Except.pure]
    have regular : BodyLimits.Failure.immediate q e = false := by
      obtain ⟨kind,pos⟩ := e
      rw [same]
      simp only [BodyLimits.Failure.immediate,Expr.k,Expr.sp]
      split <;> first | rfl | skip
      all_goals
        rename_i hit
        change c.tyAtRec c.unit pos = some _ at hit
        obtain ⟨t,slot,ly⟩ := Option.bind_eq_some_iff.mp numeric
        obtain ⟨_,_,rfl⟩ := BodyExpr.bitsLayout ly (Option.some.inj (slot.symm.trans hit))
        first | exact (literal .pos).elim | exact (literal .neg).elim
    have seen : expected (depth+1) q (n+1) e = .ok () := by
      rw [BodyLimits.Failure.expectedSucc,regular]
      exact pass
    obtain ⟨_,term⟩ := form.term (c := c) run active sites same seen layout
    exact valueFromTerm literal (by cases form <;> simp [Expr.k]) term

/-- Empty collections pay for their terminator even when their
element type is fixed by the assignment. Empty bit-vector sets take
the ordinary translation path too. -/
theorem emptyReady {kind w z v outer}
    (empty : EmptyRhs kind)
    (run : (Check.exprAt d (.mk kind s) w).run b = .ok (v,z))
    (active : b.record = true) (sites : DefinitionSites q b z (.mk kind s))
    (same : q.toCx = scanCx { c with met := outer })
    (pass : BodyLimits.Failure.visit depth q n (.value (.mk kind s)) = .ok ())
    (layout : lay c.st layDepth v.ty = some σ) :
    BodyExpr.Ready n .empty Γ c (.mk kind s) σ := by
  cases depth with
  | zero => contradiction
  | succ depth =>
    obtain ⟨_,read,_,numeric,target⟩ :=
      DefinitionSites.root (c := c) sites run active same (BodyLimits.Failure.valueSite pass).1 layout
    have value : ∃ a, tr n .empty Γ c (.mk kind s) = .ok ⟨σ,a⟩ := by
      refine visitedValue (c := { c with met := outer }) (m := c.met) same pass read target ?_
      intro j inner enough _ skip
      exact visitedEmpty (c := { c with met := outer }) (m := inner) empty skip run
        numeric same pass layout enough
    by_cases isSet : ∃ xs, kind = .set xs
    · obtain ⟨xs,rfl⟩ := isSet
      cases empty
      exact BodyExpr.setReady value (fun _ _ _ nonempty => (nonempty rfl).elim)
    exact BodyExpr.readyOfValue (e := .mk kind s) isSet value

open BodyLayout BodyLimits.Failure in
/-- Use the same element translations for the ordinary value path
and the direct bit-vector set path. Their conversion markers and
available list budgets can differ. -/
theorem collectionReady {seq xs w z mid raw ty hint τ outer}
    (run : ValueRun (d+2) b (.mk (listShape seq xs) s) w z)
    (body : (Check.exprBodyAt (d+2) (.mk (listShape seq xs) s) w).run b = .ok (raw,mid))
    (schedule : BodyExpr.Schedule d xs b ty mid hint)
    (active : b.record = true) (sites : DefinitionSites q b z (.mk (listShape seq xs) s))
    (same : q.toCx = scanCx { c with met := outer })
    (pass : visit (depth+1) q n (.value (.mk (listShape seq xs) s)) = .ok ())
    (read : BodyExpr.NumericRead c s σ)
    (target : ∀ dst, c.wantAtRec c.unit s = some dst → lay c.st layDepth dst = some σ)
    (shape : σ = if seq then .seq τ else .set τ)
    (elem : lay c.st layDepth ty = some τ)
    (child : ∀ {x a t v u k m}, x ∈ xs → (Check.exprAt d x t).run a = .ok (v,u) →
      a.record = true → DefinitionSites q a u x →
      expected depth q (k+1) x = .ok () → lay c.st layDepth v.ty = some τ →
      ∃ r, trAt (k+1) .empty Γ { c with met := m } τ x = .ok r) :
    BodyExpr.Ready n .empty Γ c (.mk (listShape seq xs) s) σ := by
  have form : Operand.Elements (listShape seq xs) xs := by
    cases seq
    · exact .set
    · exact .seq
  have seen : xs.length < valueBudget q n s ∧ ∀ {x i}, (x,i) ∈ xs.zipIdx →
      expected depth q (valueBudget q n s - 1 - i) x = .ok () := by
    cases seq with
    | false =>
      exact ⟨Nat.lt_of_not_ge fun h => (CollectionLiteral.Issue.spent
        (a := .values .set xs) h).rejects (d := depth) (s := s) pass,
        fun mem => CollectionLiteral.Entry.passes (a := .values .set xs) (s := s) (.item mem) pass⟩
    | true =>
      exact ⟨Nat.lt_of_not_ge fun h => (CollectionLiteral.Issue.spent
        (a := .values .seq xs) h).rejects (d := depth) (s := s) pass,
        fun mem => CollectionLiteral.Entry.passes (a := .values .seq xs) (s := s) (.item mem) pass⟩
  have terms {m k} (le : valueBudget q n s ≤ k) :
      ∃ ts, trListAt k .empty Γ { c with met := m } τ xs = .ok ts := by
    apply BodyExpr.listAtOfIndices (Nat.lt_of_lt_of_le seen.1 le)
    intro i hit
    have lt := List.mem_range.mp hit
    have row : (xs[i]!,i) ∈ xs.zipIdx := by
      apply List.mem_zipIdx_iff_getElem?.mpr
      rw [getElem!_pos xs i lt,List.getElem?_eq_getElem lt]
    have mem : xs[i]! ∈ xs := by rw [getElem!_pos xs i lt]; exact List.getElem_mem _
    obtain ⟨_,_,_,_,check,layout,flag,sub⟩ :=
      DefinitionSites.collection sites run body form schedule mem
    have scan := seen.2 row
    obtain ⟨j,eq⟩ : ∃ j, valueBudget q n s - 1 - i = j+1 := by
      have := seen.1
      exact ⟨valueBudget q n s - 1 - i - 1,by omega⟩
    rw [eq] at scan
    obtain ⟨r,done⟩ := child (m := m) mem check (flag.trans active) sub scan ((layout _ _).trans elem)
    exact ⟨r,Fuel.atType (by omega) done⟩
  have cost : valueBudget q n s = n - charge c s - 1 := by
    unfold valueBudget
    rw [same]
    rfl
  have value : ∃ a, tr n .empty Γ c (.mk (listShape seq xs) s) = .ok ⟨σ,a⟩ := by
    obtain ⟨src,slot,_⟩ := Option.bind_eq_some_iff.mp read
    refine visitedValue (c := { c with met := outer }) (m := c.met) same pass slot target ?_
    intro j m room _ skip
    change n - charge c s ≤ j at room
    have paid := seen.1
    let a := { c with met := m }
    have typed : a.tyAt s = .ok σ := markedRead read
    have bypass : a.wantAtRec a.unit s = none ∨
        ∃ dst, a.wantAtRec a.unit s = some dst ∧ (a.met != some (a.unit,s.lo,s.hi)) = false :=
      skipMeeting (c := c) (mark := m) (s := s) skip
    obtain ⟨_,list⟩ := terms (m := m) (k := j-1) (by omega)
    change trListAt _ .empty Γ a τ xs = .ok _ at list
    change ∃ r, tr j .empty Γ a _ = .ok ⟨σ,r⟩
    rw [show j = j-1+1 by omega]
    subst σ
    cases seq <;> rcases bypass with eq | ⟨_,eq,off⟩ <;>
      simp only [listShape,Bool.false_eq_true,↓reduceIte,tr, *,Bind.bind,Except.bind] <;>
      exact ⟨_,rfl⟩
  cases seq with
  | true => exact BodyExpr.readyOfValue (by simp [listShape,Expr.k]) value
  | false =>
    apply BodyExpr.setReady value
    intro sign width bits _
    change σ = .set τ at shape
    cases shape.symm.trans bits
    exact terms (m := c.met) (by omega)

open BodyLayout BodyLimits.Failure in
/-- The checker visits both sides before proceeding to the next row.
A duplicate-key guard can change the value's target environment but
uses the same recorded slots and source budget. -/
theorem mapReady {xs w z v outer}
    (run : (Check.exprAt (d+3) (.mk (.map xs) s) w).run b = .ok (v,z))
    (active : b.record = true) (sites : DefinitionSites q b z (.mk (.map xs) s))
    (same : q.toCx = scanCx { c with met := outer })
    (pass : visit (depth+1) q n (.value (.mk (.map xs) s)) = .ok ())
    (layout : lay c.st layDepth v.ty = some σ)
    (child : ∀ {x a t arg u k τ} {env : TyEnv} {cx : Cx},
      x ∈ Operand.entries xs → (Check.exprAt d x t).run a = .ok (arg,u) →
      a.record = true → DefinitionSites q a u x → q.toCx = scanCx { cx with met := outer } →
      expected depth q (k+1) x = .ok () → lay cx.st layDepth arg.ty = some τ →
      ∃ r, trAt (k+1) .empty env cx τ x = .ok r) :
    BodyExpr.Ready n .empty Γ c (.mk (.map xs) s) σ := by
  have site := (valueSite pass).1
  obtain ⟨_,slot,_,numeric,target⟩ :=
    DefinitionSites.root (c := c) sites run active same site layout
  obtain ⟨_,raw,mid,eq,trace⟩ := BodyExpr.traceExpr run
  cases eq
  obtain ⟨_,_,ty,rows⟩ := BodyExpr.mapRun trace.body
  have intrinsic := trace.intrinsicLayout.trans layout
  rw [ty] at intrinsic
  obtain ⟨κ,υ,rfl,keys,values⟩ := BodyExpr.mapLayout intrinsic
  have enough : xs.length < valueBudget q n s := Nat.lt_of_not_ge fun h =>
    (CollectionLiteral.Issue.spent (a := .pairs xs) h).rejects (d := depth) (s := s) pass
  have seen {i key x} (hit : xs[i]? = some (key,x)) :
      expected depth q (valueBudget q n s - 1 - i) key = .ok () ∧
      expected depth q (valueBudget q n s - 1 - i) x = .ok () := by
    have mem : ((key,x),i) ∈ xs.zipIdx := List.mem_zipIdx_iff_getElem?.mpr hit
    exact ⟨CollectionLiteral.Entry.passes (s := s) (.key mem) pass,
      CollectionLiteral.Entry.passes (s := s) (.value mem) pass⟩
  apply BodyExpr.readyOfValue (by simp [Expr.k])
  refine visitedValue (c := { c with met := outer }) (m := c.met) same pass slot target ?_
  intro j m room _ skip
  let a := { c with met := m }
  have terms : ∃ r, trEntries (valueBudget q n s) .empty Γ a κ υ xs (Tm.mapEmpty κ υ) = .ok r := by
    refine assembleRows (c := a) (Γ := Γ) rows enough seen keys values ?_ (Tm.mapEmpty κ υ)
    intro i u e hint arg after τ pos hit scan ty
    obtain ⟨mem,flag,sub⟩ := DefinitionSites.mapEntry sites run pos hit
    cases h : valueBudget q n s - 1 - i with
    | zero =>
      rw [h] at scan
      obtain ⟨_,err⟩ := expectedZero (d := depth) (c := q) (e := e)
      rw [err] at scan
      contradiction
    | succ k =>
      rw [h] at scan
      exact ⟨child mem hit (flag.trans active) sub same scan ty,
        fun _ => child mem hit (flag.trans active) sub same scan ty⟩
  obtain ⟨_,entries⟩ := terms
  have typed : a.tyAt s = .ok (.map κ υ) := markedRead numeric
  have bypass : a.wantAtRec a.unit s = none ∨
      ∃ dst, a.wantAtRec a.unit s = some dst ∧ (a.met != some (a.unit,s.lo,s.hi)) = false :=
    skipMeeting (c := c) (s := s) (mark := m) skip
  have bare : ∃ r, tr (valueBudget q n s + 1) .empty Γ a (.mk (.map xs) s) =
      .ok ⟨.map κ υ,r⟩ := by
    rcases bypass with eq | ⟨_,eq,off⟩ <;>
      simp only [tr, *, Bool.false_eq_true,↓reduceIte,Bind.bind,Except.bind] <;> exact ⟨_,rfl⟩
  have le : valueBudget q n s + 1 ≤ j := by
    change n - charge c s ≤ j at room
    unfold valueBudget at enough ⊢
    rw [same] at enough ⊢
    change xs.length < n - charge c s - 1 at enough
    change n - charge c s - 1 + 1 ≤ j
    omega
  obtain ⟨_,term⟩ := (BodyExpr.readyOfValue (by simp [Expr.k]) bare).2
  exact valueFromTerm (by intro h; cases h) (by simp [Expr.k])
    (Fuel.atType (Nat.succ_le_succ le) term)

/-- Name-only blocks whose initializers use inference. -/
inductive InferredNames : List SStmt → Prop where
  | nil : InferredNames []
  | cons {x : Ident} {path pat e pos ss} : InferredNames ss →
      InferredNames (.let_ (.mk (.path ⟨[x],path⟩) pat) none e pos :: ss)

/-- Classify a translation position by source membership, independently
of the state reached after earlier declarations. -/
def Initializer (ss : List SStmt) (x : SExpr) : Prop :=
  ∃ p ann pos, _root_.Surface.Stmt.let_ p ann x pos ∈ ss

private theorem nameSource {tail w ss cx a t k}
    (pos : BodyExpr.NameVisit d tail w c b ss n cx a e t k) :
    e = tail ∨ Initializer ss e := by
  induction pos with
  | tailValue => exact .inl rfl
  | rhs => exact .inr ⟨_,_,_,List.mem_cons_self⟩
  | later _ _ ih =>
    apply ih.imp_right
    rintro ⟨p,ann,span,h⟩
    exact ⟨_,_,_,List.mem_cons_of_mem _ h⟩

def rowStatements : _root_.Surface.Block → List SStmt
  | .mk ss _ _ => ss

def RowInput (arm : _root_.Surface.Block) (arg : SExpr) : Prop :=
  arg = BodyLayout.Conditions.tail arm ∨ Initializer (rowStatements arm) arg

/-- Tuple components use value visits. Collection elements and both
sides of a map row use expected-type visits at their source positions. -/
inductive ProductDefinition : SExpr → Prop where
  | scalar {x} : ScalarDefinition x → ProductDefinition x
  | computed {x : SExpr} {pos} : (∀ i, x.k ≠ .int i) → (∀ text, x.k ≠ .bitVec text) →
      ProductDefinition x → ProductDefinition (.mk (.unary .neg x) pos)
  | conditional {test yes no : SExpr} {ss pos s rows spans last} :
      BodyExpr.IfChain no rows spans last →
      InferredNames ss →
      (∀ r ∈ rows.toList, InferredNames (rowStatements r.2)) →
      ProductDefinition test →
      (∀ arg, RowInput (.mk ss yes pos) arg → ProductDefinition arg) →
      (∀ r ∈ rows.toList, ProductDefinition r.1) →
      (∀ r ∈ rows.toList, ∀ arg, RowInput r.2 arg → ProductDefinition arg) →
      ProductDefinition (BodyExpr.ifElse last) →
      ProductDefinition (.mk (.if_ test (.mk ss yes pos) (some no)) s)
  | block {ss x pos outer} : InferredNames ss →
      (∀ arg, Initializer ss arg → ProductDefinition arg) → ProductDefinition x →
      ProductDefinition (.mk (.block (.mk ss x pos)) outer)
  | invert {x pos} : ProductDefinition x → ProductDefinition (.mk (.unary .not x) pos)
  | empty {kind pos} : EmptyRhs kind → ProductDefinition (.mk kind pos)
  | interval {lo hi closed pos} : ProductDefinition lo → ProductDefinition hi →
      ProductDefinition (.mk (.range lo hi closed) pos)
  | tuple {xs pos} : (∀ x ∈ xs, ProductDefinition x) →
      ProductDefinition (.mk (.tuple xs) pos)
  | logical {op l r pos} : BodyExpr.Logical op → (op = .implies ∨ BodyExpr.sameLeft op l ≠ true) →
      ProductDefinition l → ProductDefinition r → ProductDefinition (.mk (.binary op l r) pos)
  | chain {op l r pos} : ((op = .and ∨ op = .or) ∨ BodyExpr.Arithmetic op) →
      BodyExpr.sameLeft op l = true → (∀ x, Want.ChainLeaf op l x → ProductDefinition x) →
      ProductDefinition r → ProductDefinition (.mk (.binary op l r) pos)
  | membership {l r : SExpr} {pos} : (∀ lo hi inc, r.k ≠ .range lo hi inc) →
      ProductDefinition l →
      (∀ x, x = r ∨ (∃ xs, r.k = .set xs ∧ x ∈ xs) → ProductDefinition x) →
      ProductDefinition (.mk (.binary .in_ l r) pos)
  | memberRange {l lo hi inc pos span} : ProductDefinition l → ProductDefinition lo →
      ProductDefinition hi → ProductDefinition (.mk (.binary .in_ l (.mk (.range lo hi inc) pos)) span)
  | typed {op l r pos} : BodyLayout.Operand.Chain.Typed op →
      (∀ x, Want.ChainLeaf op l x → ProductDefinition x) → ProductDefinition r →
      ProductDefinition (.mk (.binary op l r) pos)
  | comparison {op l r pos} : (Binary.Equality op ∨ op = .le) →
      ProductDefinition l → ProductDefinition r → ProductDefinition (.mk (.binary op l r) pos)
  | paired {op l r pos} : BodyExpr.Paired op l → ProductDefinition l → ProductDefinition r →
      ProductDefinition (.mk (.binary op l r) pos)
  | index {x key pos} : ProductDefinition x → ProductDefinition key →
      ProductDefinition (.mk (.index x key) pos)
  | component {x j js pos} : ProductDefinition x → ProductDefinition (.mk (.component x j js) pos)
  | map {xs pos} : (∀ y ∈ BodyLayout.Operand.entries xs, ProductDefinition y) →
      ProductDefinition (.mk (.map xs) pos)
  | values {seq x xs pos} : (∀ y ∈ x::xs, ProductDefinition y) →
      ProductDefinition (.mk (listShape seq (x::xs)) pos)

theorem ProductDefinition.tailBlock {pos outer} (child : ProductDefinition e) :
    ProductDefinition (.mk (.block (.mk [] e pos)) outer) :=
  .block .nil (by rintro _ ⟨_,_,_,h⟩; cases h) child

/-- Compose supported operands in source order. A conditional in
the alternative extends the expression lane's chain. A terminal
block contributes only the child that the checker actually visits. -/
theorem ProductDefinition.branchNames {test yes no pos ss}
    (names : InferredNames ss) (guard : ProductDefinition test)
    (body : ∀ arg, RowInput (.mk ss yes pos) arg → ProductDefinition arg)
    (alt : ProductDefinition no) :
    ProductDefinition (.mk (.if_ test (.mk ss yes pos) (some no)) s) := by
  have full := alt
  cases alt
  case conditional chain here later test yes tests blocks last =>
    refine .conditional (.more chain) names ?_ guard body ?_ ?_ last
    all_goals
      intro r mem
      simp only [Array.toList_append,List.mem_append] at mem
      change r ∈ [_] ∨ _ at mem
      rw [List.mem_singleton] at mem
      rcases mem with rfl | hit
    · exact here
    · exact later _ hit
    · exact test
    · exact tests _ hit
    · exact yes
    · exact blocks _ hit
  case' block bindings _ child =>
    cases bindings
    case nil =>
      exact .conditional (.last (by intro t b o h; cases h)) names (by simp) guard body
        (by simp) (by simp) child
  case' scalar leaf => cases leaf
  case' empty shape => cases shape
  case' values seq x xs pos items => cases seq
  all_goals
    exact .conditional (.last (by intro t b o h; cases h)) names (by simp) guard body
      (by simp) (by simp) full

theorem ProductDefinition.branch {test yes no pos}
    (guard : ProductDefinition test) (body : ProductDefinition yes) (alt : ProductDefinition no) :
    ProductDefinition (.mk (.if_ test (.mk [] yes pos) (some no)) s) := by
  refine .branchNames .nil guard ?_ alt
  rintro arg (rfl | ⟨_,_,_,h⟩)
  · exact body
  · cases h

/-- Numeric negation takes literal shortcuts only at the immediate operand. -/
theorem ProductDefinition.minus {x : SExpr} (operand : ProductDefinition x) :
    ProductDefinition (.mk (.unary .neg x) s) := by
  obtain ⟨k,p⟩ := x
  by_cases lit : ∃ i, k = .int i
  · obtain ⟨_,rfl⟩ := lit
    exact .scalar (.minus .integer)
  by_cases digits : ∃ raw, k = .bitVec raw
  · obtain ⟨_,rfl⟩ := digits
    exact .scalar (.minus .digits)
  exact .computed (not_exists.mp lit) (not_exists.mp digits) operand

/-- A single proof for the domain supplies all potential scanner
children, including the elements of a direct set literal. -/
theorem ProductDefinition.memberSet {l r : SExpr}
    (ordinary : ∀ lo hi inc, r.k ≠ .range lo hi inc)
    (probe : ProductDefinition l) (domain : ProductDefinition r) :
    ProductDefinition (.mk (.binary .in_ l r) s) := by
  refine .membership ordinary probe ?_
  rintro x (rfl | ⟨xs,shape,mem⟩)
  · exact domain
  cases domain with
  | @values seq _ _ _ items =>
    cases seq <;> simp only [Expr.k,listShape,Bool.false_eq_true,↓reduceIte] at shape
    · cases shape
      exact items x mem
    · contradiction
  | empty h =>
    cases h <;> cases shape
    contradiction
  | scalar h => cases h <;> cases shape
  | _ => cases shape

/-- A flattened walk can reuse the syntax proofs for the original
operands. Membership itself never forms a flattened chain. -/
private theorem ProductDefinition.chainLeaf {op x}
    (form : ProductDefinition e) (other : op ≠ .in_) (leaf : Want.ChainLeaf op e x) :
    ProductDefinition x := by
  induction leaf with
  | first => exact form
  | @left l r s x _ prior ih =>
    generalize eq : _root_.Surface.Expr.mk (.binary op l r) s = node at form
    cases form <;> try cases eq
    case values seq _ _ _ _ => cases seq <;> cases eq
    case empty.refl h => cases h
    case scalar.refl h => cases h
    all_goals first | contradiction | apply ih; assumption | solve_by_elim
  | @right l r s _ =>
    generalize eq : _root_.Surface.Expr.mk (.binary op l r) s = node at form
    cases form <;> try cases eq
    case values seq _ _ _ _ => cases seq <;> cases eq
    case empty.refl h => cases h
    case scalar.refl h => cases h
    all_goals first | contradiction | assumption

/-- All surface binary operators preserve the supported constant
grammar. The caller supplies just the two source operands, including
for flattened chains and the specialized membership scans. -/
theorem ProductDefinition.binary {op : _root_.Surface.BinaryOp} {l r}
    (left : ProductDefinition l) (right : ProductDefinition r) :
    ProductDefinition (.mk (.binary op l r) s) := by
  by_cases pair : BodyExpr.Paired op l
  · exact .paired pair left right
  by_cases imp : op = .implies
  · exact .logical (.inr (.inr imp)) (.inl imp) left right
  by_cases chain : BodyExpr.Logical op ∨ BodyExpr.Arithmetic op
  · have kind : (op = .and ∨ op = .or) ∨ BodyExpr.Arithmetic op := by
      rcases chain with logic | arith
      · rcases logic with h | h | rfl
        · exact .inl (.inl h)
        · exact .inl (.inr h)
        · contradiction
      · exact .inr arith
    have other : op ≠ .in_ := by
      rintro rfl
      rcases kind with (h | h) | h <;> cases h
    by_cases repeated : BodyExpr.sameLeft op l = true
    · exact .chain kind repeated (fun _ => left.chainLeaf other) right
    rcases chain with logic | arith
    · exact .logical logic (.inr repeated) left right
    exact (pair (.inr ⟨arith,repeated⟩)).elim
  by_cases eq : Binary.Equality op
  · exact .comparison (.inl eq) left right
  by_cases le : op = .le
  · exact .comparison (.inr le) left right
  by_cases typed : BodyLayout.Operand.Chain.Typed op
  · have other : op ≠ .in_ := by cases typed <;> decide
    exact .typed typed (fun _ => left.chainLeaf other) right
  cases Binary.Member.onlyRemaining pair chain eq le typed
  by_cases range : ∃ lo hi inc, r.k = .range lo hi inc
  · obtain ⟨k,pos⟩ := r
    obtain ⟨lo,hi,inc,h⟩ := range
    change k = _ at h
    subst k
    generalize he : _root_.Surface.Expr.mk (.range lo hi inc) pos = node at right
    cases right <;> try cases he
    case values seq _ _ _ _ => cases seq <;> cases he
    case empty.refl h => cases h
    case scalar.refl h => cases h
    case interval.refl lo hi => exact .memberRange left lo hi
  exact .memberSet (fun lo hi inc h => range ⟨lo,hi,inc,h⟩) left right

private theorem probeBinary {op : _root_.Surface.BinaryOp} {l r : SExpr} :
    Check.binaryAt d op l r (some .int) s = Check.binaryAt d op l r none s := by
  cases d with
  | zero => rw [Check.binaryAt,Check.binaryAt]
  | succ d =>
    have pair : Check.defaultBinaryAt d op l r (some .int) s =
        Check.defaultBinaryAt d op l r none s := by
      cases d
      · rw [Check.defaultBinaryAt,Check.defaultBinaryAt]
      rw [Check.defaultBinaryAt.eq_def,Check.defaultBinaryAt.eq_def]
      simp only [Option.map,Option.getD,Check.isSetOrSeq,Bool.and_false,Bool.false_eq_true,↓reduceIte]
    have chain : Check.typedChainAt d op l r (some .int) s =
        Check.typedChainAt d op l r none s := by
      cases d
      · rw [Check.typedChainAt,Check.typedChainAt]
      rw [Check.typedChainAt.eq_def,Check.typedChainAt.eq_def]
      simp only [Option.map,Option.getD,Check.isSetOrSeq,Bool.false_eq_true,↓reduceIte]
    rw [Check.binaryAt.eq_def,Check.binaryAt.eq_def]
    simp only [pair,chain]

/-- The integer hint cannot supply a fixed width. For a probe that
actually produced a bit vector, the same intrinsic run succeeds with
no hint. Empty collections and maps cannot have this result. -/
private theorem ProductDefinition.probeBody {v z} (form : ProductDefinition e)
    (bits : Check.isBv v.ty = true)
    (run : (Check.exprBodyAt (d+1) e (some Check.Ty.int)).run b = .ok (v,z)) :
    (Check.exprBodyAt (d+1) e none).run b = .ok (v,z) := by
  have mapBad {xs pos} (check : (Check.exprBodyAt (d+1) (.mk (.map xs) pos)
      (some .int)).run b = .ok (v,z)) : False := by
    obtain ⟨_,_,ty,_⟩ := BodyExpr.mapRun check
    rw [ty] at bits
    contradiction
  cases form with
  | conditional =>
    have layout := Conditional.Recording.hintedLayout run b layDepth
    cases ty : v.ty <;> rw [ty] at bits layout <;> try contradiction
    obtain ⟨_,_,bad⟩ := BodyExpr.bitsLayout (τ := .int) layout rfl
    contradiction
  | block =>
    rw [Check.exprBodyAt.eq_def] at run
    simp only [Expr.k] at run
    have layout := Conditional.blockLayout run b layDepth
    cases ty : v.ty <;> rw [ty] at bits layout <;> try contradiction
    obtain ⟨_,_,bad⟩ := BodyExpr.bitsLayout (τ := .int) layout rfl
    contradiction
  | map => exact (mapBad run).elim
  | empty shape =>
    cases shape with
    | map => exact (mapBad run).elim
    | tuple | set | seq =>
      rw [Check.exprBodyAt.eq_def] at run
      simp only [Expr.k,List.isEmpty_nil,↓reduceIte] at run
      cases run
      contradiction
  | @values seq =>
    cases seq <;> rw [Check.exprBodyAt.eq_def] at run ⊢ <;>
      simp only [listShape,Bool.false_eq_true,↓reduceIte,Expr.k,List.isEmpty_cons] at run ⊢ <;>
      exact run
  | scalar leaf =>
    cases leaf <;> rw [Check.exprBodyAt.eq_def] at run ⊢ <;>
      simp only [Expr.k,Check.bvWant] at run ⊢ <;> exact run
  | computed =>
    rw [Check.exprBodyAt.eq_def] at run ⊢
    simp only [Expr.k,Check.bvWant] at run ⊢
    exact run
  | invert | interval | tuple | component | index =>
    rw [Check.exprBodyAt.eq_def] at run ⊢
    simp only [Expr.k] at run ⊢
    exact run
  | logical | chain | typed | comparison | paired | memberRange | membership =>
    rw [Check.exprBodyAt.eq_def] at run ⊢
    simp only [Expr.k,probeBinary] at run
    exact run

/-- Reuse the recorded intrinsic exit. With no hint the outer
expected-value step returns the same value and state. -/
theorem ProductDefinition.fullProbe {v z} (form : ProductDefinition e)
    (bits : Check.isBv v.ty = true)
    (inner : (Check.exprInnerAt d e (some (Check.probeTy .int))).run b = .ok (v,z)) :
    (Check.exprAt (d+1) e none).run b = .ok (v,z) := by
  suffices hit : (Check.exprInnerAt d e none).run b = .ok (v,z) by
    rw [Check.exprAt,StateT.run_bind,hit,okBind]
    rfl
  cases d with
  | zero => rw [Check.exprInnerAt] at inner; contradiction
  | succ d =>
    obtain ⟨_,body⟩ := BodyExpr.innerRun inner
    cases d with
    | zero => rw [Check.exprBodyAt] at body; contradiction
    | succ d =>
      have plain := form.probeBody bits body
      rw [Check.exprInnerAt.eq_def] at inner ⊢
      dsimp -zeta only at inner ⊢
      rw [StateT.run_bind,body,okBind] at inner
      rw [StateT.run_bind,plain,okBind]
      exact inner

private theorem ProductDefinition.atExpected {z v w outer} (form : ProductDefinition e)
    (run : (Check.exprAt d e w).run b = .ok (v,z))
    (active : b.record = true) (sites : DefinitionSites q b z e)
    (same : q.toCx = scanCx { c with met := outer })
    (pass : expected depth q (n+1) e = .ok ())
    (layout : lay c.st layDepth v.ty = some σ)
    (ready : BodyLimits.Failure.visit depth q n (.value e) = .ok () →
      BodyExpr.Ready n .empty Γ c e σ) :
    ∃ a, trAt (n+1) .empty Γ c σ e = .ok a := by
  by_cases leaf : ScalarDefinition e
  · exact leaf.term run active sites same pass layout
  have regular : BodyLimits.Failure.immediate q e = false := by
    cases form with
    | scalar h => contradiction
    | empty h =>
      cases h <;> simp only [BodyLimits.Failure.immediate,Expr.k] <;>
        split <;> first | rfl | contradiction
    | @values seq x xs pos items =>
      cases seq <;> simp only [listShape,↓reduceIte,Bool.false_eq_true,BodyLimits.Failure.immediate,Expr.k] <;>
        split <;> first | rfl | (rename_i bad; exact nomatch bad)
    | computed ordinary => exact minusRegular ordinary
    | conditional | block | invert | tuple | interval | map | component | index | paired | chain | logical | comparison | typed | memberRange | membership =>
      simp only [BodyLimits.Failure.immediate,Expr.k]
      split <;> first | rfl | (rename_i bad; exact nomatch bad)
  rw [BodyLimits.Failure.expectedSucc,regular] at pass
  exact (ready pass).2

/-- Dispatch reads the saved operand type even when a sibling supplied
its width. Use that same layout for the recursive expected-type call. -/
theorem NumericOperand.term {outer} (checked : NumericOperand q d e t)
    (form : ProductDefinition e) (same : q.toCx = scanCx { c with met := outer })
    (seen : expected depth q n e = .ok ())
    (child : ∀ {b v w z k σ}, (Check.exprAt d e w).run b = .ok (v,z) → b.record = true →
      DefinitionSites q b z e → BodyLimits.Failure.visit depth q k (.value e) = .ok () →
      lay c.st layDepth v.ty = some σ → BodyExpr.Ready k .empty Γ c e σ) :
    ∃ σ, lay c.st layDepth t = some σ ∧ BodyExpr.NumericRead c e.sp σ ∧
      ∃ a, trAt n .empty Γ c σ e = .ok a := by
  obtain ⟨b,v,w,z,run,active,sites,num⟩ := checked
  have slot := (sites.checked (.here run)).1
  have site := expectedSite seen
  rw [same] at slot site
  obtain ⟨src,read,ok,_⟩ := TypeWrite.agreement (c := c) run active slot
  obtain ⟨σ,layout⟩ := BodyExpr.siteLayout (c := scanCx { c with met := outer }) site read
  change lay c.st layDepth src = some σ at layout
  have value := (BodyExpr.compatibleLayout ok).symm.trans layout
  refine ⟨σ,(BodyExpr.scalarLayout num _).symm.trans value,
    Option.bind_eq_some_iff.mpr ⟨_,read,layout⟩,?_⟩
  have room := Binary.expectedRoom seen
  cases n with
  | zero => contradiction
  | succ k =>
    exact form.atExpected run active sites same seen value
      (fun pass => child run active sites pass value)

/-- The induction hypothesis is needed at the checker depth of a
visited leaf. Skipped prefixes have no exprAt result to give it. -/
def LeafReady (q : ScanCx) (c : Cx) (Γ : TyEnv) (d : Nat) (x : SExpr) : Prop :=
  ProductDefinition x ∧
  ∀ {b z v w i k σ}, (Check.exprAt d x w).run b = .ok (v,z) → b.record = true →
    DefinitionSites q b z x → BodyLimits.Failure.visit i q k (.value x) = .ok () →
    lay c.st layDepth v.ty = some σ → BodyExpr.Ready k .empty Γ c x σ

/-- Apply the recursive value proof at an expected-type visit. -/
theorem LeafReady.term {outer z v w} (ready : LeafReady q c Γ d e)
    (run : (Check.exprAt d e w).run b = .ok (v,z)) (active : b.record = true)
    (sites : DefinitionSites q b z e) (same : q.toCx = scanCx { c with met := outer })
    (pass : expected depth q n e = .ok ()) (layout : lay c.st layDepth v.ty = some σ) :
    ∃ a, trAt n .empty Γ c σ e = .ok a := by
  cases n with
  | zero => exact (Nat.lt_irrefl _ (Binary.expectedRoom pass)).elim
  | succ n =>
    exact ready.1.atExpected run active sites same pass layout
      (fun seen => ready.2 run active sites seen layout)

theorem ProbeSite.term {p m outer} (site : ProbeSite q d b e p m)
    (active : b.record = true) (same : q.toCx = scanCx { c with met := outer })
    (scan : expected depth q n e = .ok ()) (layout : lay c.st layDepth p.ty = some σ)
    (child : ∀ {i}, LeafReady q c Γ i e) :
    ∃ a, trAt n .empty Γ c σ e = .ok a := by
  rcases site with ⟨i,full⟩ | ⟨bits,inner,sites⟩
  · obtain ⟨_,_,_,_,run,flag,sub,ly⟩ := full.asFull
    exact child.term run flag sub same scan ((ly _ _).trans layout)
  have run := (child (i := d+1)).1.fullProbe bits inner
  exact child.term run active sites same scan layout

open BodyLayout BodyLayout.ValueOperands Binary.Member in
/-- The bit-vector set visit can bypass the domain root. Read a
nonempty literal's elements from its actual checking schedule. -/
theorem bitDomain {outer z y w sign width}
    (run : (Check.exprAt d e w).run b = .ok (y,z)) (active : b.record = true)
    (sites : DefinitionSites q b z e) (same : q.toCx = scanCx { c with met := outer })
    (scan : BitScan depth q n e)
    (layout : lay c.st layDepth y.ty = some (.set (.bv sign width)))
    (domain : LeafReady q c Γ d e)
    (items : ∀ {xs}, e.k = .set xs → ∀ x ∈ xs, ∀ {i}, LeafReady q c Γ i x) :
    ∃ a, trAt n .empty Γ c (.set (.bv sign width)) e = .ok a := by
  unfold BitScan at scan
  split at scan
  · rename_i x xs shape
    obtain ⟨k,pos⟩ := e
    change k = _ at shape
    subst k
    refine bitLiteral (depth := depth) (q := q) run layout scan ?_
    intro i ty raw mid eq body schedule room seen elem
    subst d
    apply BodyExpr.listAtOfIndices room
    intro j hit
    have lt := List.mem_range.mp hit
    have row : ((x::xs)[j]!,j) ∈ (x::xs).zipIdx := by
      apply List.mem_zipIdx_iff_getElem?.mpr
      rw [getElem!_pos _ j lt,List.getElem?_eq_getElem lt]
    have mem : (x::xs)[j]! ∈ x::xs := by rw [getElem!_pos _ j lt]; exact List.getElem_mem _
    obtain ⟨_,_,_,_,check,ly,flag,sub⟩ :=
      DefinitionSites.collection sites ⟨_,.inl run⟩ body .set schedule mem
    exact (items rfl _ mem).term check (flag.trans active) sub same (seen row) ((ly _ _).trans elem)
  · exact domain.term run active sites same scan layout

open BodyLayout BodyLayout.ValueOperands Binary.Member in
theorem setTerms {outer mid z l r}
    (ordinary : ∀ lo hi inc, r.k ≠ .range lo hi inc)
    (sites : DefinitionSites q b z (.mk (.binary .in_ l r) s))
    (exit : Finish (.mk (.binary .in_ l r) s) mid z) (active : b.record = true)
    (run : BodyQuant.ProbeRun d b l r mid)
    (same : q.toCx = scanCx { c with met := outer })
    (left : expected depth q n l = .ok ())
    (ok : (MemberVisit.right q l r).run depth q n = .ok ())
    (probe : ∀ {i}, LeafReady q c Γ i l) (domain : LeafReady q c Γ d r)
    (items : ∀ {xs}, r.k = .set xs → ∀ x ∈ xs, ∀ {i}, LeafReady q c Γ i x) :
    ∃ a, trBinary (n+1) .empty Γ c .in_ l r = .ok ⟨.bool,a⟩ := by
  obtain ⟨_,_,_,_,_,_,_,order⟩ := run
  obtain ⟨slot,ls,rs⟩ := DefinitionSites.member sites exit active order
  have saved := (rs.checked (.here order.right)).1
  have flag := order.rightRecord active
  rw [same] at slot saved
  refine assemble ordinary order active saved same ok
    (fun ty => ls.term active same left ty probe) ?_ ?_
  · exact fun _ scan ty => (domain.2 order.right flag rs scan ty).1
  · exact fun _ scan => ⟨slot,fun ty => bitDomain order.right flag rs same scan ty domain items⟩

open BodyLayout in
/-- Standalone ranges and membership visit their endpoints at the
same expected type. The upper visit starts at the lower visit's exit. -/
theorem endpointTerms {z v w outer lo hi closed pos}
    (run : (Check.exprAt d (.mk (.range lo hi closed) pos) w).run b = .ok (v,z))
    (active : b.record = true) (sites : DefinitionSites q b z (.mk (.range lo hi closed) pos))
    (same : q.toCx = scanCx { c with met := outer })
    (bottom : expected depth q n lo = .ok ()) (top : expected depth q n hi = .ok ())
    (lower : ∀ {i}, LeafReady q c Γ i lo) (upper : ∀ {i}, LeafReady q c Γ i hi) :
    lay c.st layDepth v.ty = some (.set .int) ∧
      (∃ a, trAt n .empty Γ c .int lo = .ok a) ∧ ∃ a, trAt n .empty Γ c .int hi = .ok a := by
  obtain ⟨i,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
  have body := trace.body
  cases i with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ i =>
    obtain ⟨ty,_,_,_,left,right⟩ := BodyExpr.intervalRun body
    have first := Operand.interval left (Index.Good.some (Index.Nominal.scalar trivial))
    obtain ⟨ls,flag,rs⟩ := DefinitionSites.pair sites run body .range first right
    obtain ⟨_,_,_,_,l⟩ := BodyExpr.traceExpr left
    obtain ⟨_,_,_,_,r⟩ := BodyExpr.traceExpr right
    refine ⟨?_,lower.term left active ls same bottom l.intLayout,
      upper.term right (flag.trans active) rs same top r.intLayout⟩
    rw [← trace.intrinsicLayout,ty]
    rfl

open BodyLayout ValueOperands in
/-- The two endpoints of a range are checked in order. The result
layout is a set of integers for either choice of upper boundary. -/
theorem intervalValue {z v w outer lo hi closed pos}
    (lower : ∀ {a i}, q.toCx = scanCx { a with met := outer } → LeafReady q a Γ i lo)
    (upper : ∀ {a i}, q.toCx = scanCx { a with met := outer } → LeafReady q a Γ i hi)
    (run : (Check.exprAt d (.mk (.range lo hi closed) pos) w).run b = .ok (v,z))
    (active : b.record = true) (sites : DefinitionSites q b z (.mk (.range lo hi closed) pos))
    (same : q.toCx = scanCx { c with met := outer })
    (pass : BodyLimits.Failure.visit depth q n (.value (.mk (.range lo hi closed) pos)) = .ok ())
    (layout : lay c.st layDepth v.ty = some σ) :
    ∃ a, tr n .empty Γ c (.mk (.range lo hi closed) pos) = .ok ⟨σ,a⟩ := by
  cases depth with
  | zero => contradiction
  | succ depth =>
    obtain ⟨site,room⟩ := BodyLimits.Failure.valueSite pass
    rw [same] at room
    change BodyLimits.Failure.charge c pos < n at room
    have bottom : expected depth q (valueBudget q n pos) lo = .ok () :=
      Edge.passes (d := depth) .range (.left (atType := true)) pass
    have top : expected depth q (valueBudget q n pos) hi = .ok () :=
      Edge.passes (d := depth) .range (.right (atType := true)) pass
    obtain ⟨_,read,_,_,target⟩ :=
      DefinitionSites.root (c := c) sites run active same site layout
    refine visitedValue (c := { c with met := outer }) (m := c.met) same pass read target ?_
    intro j m enough _ skip
    change n - BodyLimits.Failure.charge c pos ≤ j at enough
    let a := { c with met := m }
    obtain ⟨ly,⟨_,lt⟩,_,rt⟩ := endpointTerms (c := a) (Γ := Γ) run active sites same
      bottom top (lower same) (upper same)
    cases Option.some.inj (layout.symm.trans ly)
    have bound := operandBudget (c := c) same enough
    have low := Fuel.atType bound lt
    have high := Fuel.atType bound rt
    have bypass : a.wantAtRec a.unit pos = none ∨
        ∃ dst, a.wantAtRec a.unit pos = some dst ∧
          (a.met != some (a.unit,pos.lo,pos.hi)) = false :=
      skipMeeting (c := c) (s := pos) (mark := m) skip
    change ∃ t, tr j .empty Γ a _ = .ok ⟨_,t⟩
    rw [show j = j-1+1 by omega]
    rcases bypass with plain | ⟨_,eq,off⟩
    · exact ⟨_,BodyExpr.interval closed plain low high⟩
    simp only [tr,eq,off,low,high,Bool.false_eq_true,↓reduceIte,Bind.bind,Except.bind]
    exact ⟨_,rfl⟩

open BodyLayout BodyLayout.ValueOperands MemberVisit in
/-- Membership in a range checks the domain before the probe.
The domain has a recording, but only its endpoints have scanner visits. -/
theorem rangeTerms {outer mid z l lo hi inc pos}
    (sites : DefinitionSites q b z (.mk (.binary .in_ l (.mk (.range lo hi inc) pos)) s))
    (exit : Finish (.mk (.binary .in_ l (.mk (.range lo hi inc) pos)) s) mid z)
    (active : b.record = true)
    (run : BodyQuant.ProbeRun d b l (.mk (.range lo hi inc) pos) mid)
    (same : q.toCx = scanCx { c with met := outer })
    (left : expected depth q n l = .ok ())
    (ok : (MemberVisit.right q l (.mk (.range lo hi inc) pos)).run depth q n = .ok ())
    (probe : LeafReady q c Γ d l)
    (low : ∀ {i}, LeafReady q c Γ i lo) (high : ∀ {i}, LeafReady q c Γ i hi) :
    ∃ a, trBinary (n+1) .empty Γ c .in_ l (.mk (.range lo hi inc) pos) = .ok ⟨.bool,a⟩ := by
  obtain ⟨range⟩ := BodyQuant.rangeVisit run
  obtain ⟨ls,flag,rs⟩ := DefinitionSites.reversed sites exit .binary range.right range.left
  have domain := (rs.checked (.here range.right)).1
  have item := (ls.checked (.here range.left)).1
  rw [same] at domain item
  have bits : (bvAt c l.sp <|> bvAt c (.mk (.range lo hi inc) pos : SExpr).sp) = none :=
    range.noBits active domain item
  change (Right.range lo hi).run depth q n = .ok () at ok
  rw [Right.run] at ok
  obtain ⟨_,lowerPass,upperPass⟩ := BodyLimits.splitRun ok
  obtain ⟨_,_,_,_,lt⟩ := BodyExpr.traceExpr range.left
  obtain ⟨_,x⟩ := probe.term range.left (flag.trans active) ls same left lt.intLayout
  obtain ⟨_,⟨_,y⟩,_,z⟩ := endpointTerms (c := c) (Γ := Γ) range.right active rs same
    lowerPass upperPass low high
  rw [trBinary]
  simp only [bits,x,y,z,Bind.bind,Except.bind]
  unfold rangeMem
  simp only [Bind.bind,Except.bind,pure,Except.pure]
  exact ⟨_,rfl⟩

open BodyLayout.ValueOperands BodyLimits.Failure in
/-- The scanner infers the left operand of an ordinary equality, but
checks both fixed-width operands at their recorded layout. -/
theorem SiblingSite.term {outer right atType}
    (child : SiblingSite q d right e t)
    (same : q.toCx = scanCx { c with met := outer })
    (pass : (input q atType n e).run depth = .ok ())
    (ready : LeafReady q c Γ d e) :
    ∃ σ, lay c.st layDepth t = some σ ∧ BodyExpr.NumericRead c e.sp σ ∧
      Binary.OperandTerm atType c Γ n e σ := by
  have site : BodyLimits.site q e.sp = .ok () := by
    cases atType with
    | false =>
      cases depth with
      | zero => contradiction
      | succ i => exact (valueSite (d := i) (n := n) pass).1
    | true => exact expectedSite (i := depth) (n := n) pass
  obtain ⟨σ,layout,read⟩ := child.read site
  rw [same] at read layout
  change lay c.st layDepth t = some σ at layout
  obtain ⟨a,z,w,v,check,active,sites,inferred⟩ := child.asFull
  have actual := (inferred c.st layDepth).trans layout
  refine ⟨σ,layout,read,?_⟩
  cases atType with
  | false => exact (ready.2 check active sites (i := depth) (k := n) pass actual).1
  | true => exact ready.term check active sites same (depth := depth) (n := n) pass actual

open BodyLayout.ValueOperands in
theorem SiblingSite.inferred {outer l r}
    (ls : SiblingSite q d false l t) (rs : SiblingSite q d true r t)
    (same : q.toCx = scanCx { c with met := outer })
    (left : (input q (bits q l r) n l).run depth = .ok ())
    (right : expected depth q n r = .ok ())
    (lf : LeafReady q c Γ d l) (rf : LeafReady q c Γ d r) :
    ∃ σ, lay c.st layDepth t = some σ ∧ BodyExpr.NumericRead c l.sp σ ∧
      BodyExpr.NumericRead c r.sp σ ∧ Binary.OperandTerm (bits q l r) c Γ n l σ ∧
      ∃ a, trAt n .empty Γ c σ r = .ok a := by
  obtain ⟨_,ly,rl,lhs⟩ := ls.term same left lf
  obtain ⟨_,ry,rr,rhs⟩ := rs.term (atType := true) (depth := depth) (n := n) same right rf
  cases Option.some.inj (ly.symm.trans ry)
  exact ⟨_,ly,rl,rr,lhs,rhs⟩

open BodyLayout.ValueOperands in
theorem SiblingSite.equality {outer op l r} (kind : Binary.Equality op)
    (ls : SiblingSite q d false l t) (rs : SiblingSite q d true r t)
    (same : q.toCx = scanCx { c with met := outer })
    (left : (input q (bits q l r) n l).run depth = .ok ())
    (right : expected depth q n r = .ok ())
    (lf : LeafReady q c Γ d l) (rf : LeafReady q c Γ d r) :
    ∃ v, trBinary (n+1) .empty Γ c op l r = .ok ⟨.bool,v⟩ := by
  obtain ⟨_,_,rl,rr,lhs,rhs⟩ := ls.inferred rs same left right lf rf
  have scanner : ({ q with met := none } : ScanCx).toCx = scanCx { c with met := none } := by
    change { q.toCx with met := none } = _
    rw [same]
    rfl
  exact Binary.equalityTerms kind scanner rl rr lhs rhs

/-- For subset ordering the translator introduces a temporary for
the left set. Its deeper context still sees the assignment recording. -/
theorem SiblingSite.order {outer l r}
    (ls : SiblingSite q d false l t) (rs : SiblingSite q d true r t)
    (ordered : ∀ {st σ}, lay st layDepth t = some σ → Binary.Ordered σ)
    (same : q.toCx = scanCx { c with met := outer })
    (left : expected depth q n l = .ok ()) (right : expected depth q n r = .ok ())
    (lf : LeafReady q c Γ d l) (rf : LeafReady q c Γ d r)
    (subset : ∀ τ, LeafReady q c.deeper (Γ.extend (c.temp "subsetS") (.set τ)) d l) :
    ∃ v, trBinary (n+1) .empty Γ c .le l r = .ok ⟨.bool,v⟩ := by
  obtain ⟨σ,ly,rr,rhs⟩ := rs.term (atType := true) (depth := depth) (n := n) same right rf
  obtain ⟨_,ty,rl⟩ := ls.read (expectedSite left)
  rw [same] at ty rl
  cases Option.some.inj (ty.symm.trans ly)
  refine Binary.orderTerms (q := q) (ordered ly) rl rr ?_ rhs
  rcases ordered ly with rfl | ⟨τ,rfl⟩ | ⟨sign,width,rfl⟩
  · obtain ⟨_,lx,_,lhs⟩ := ls.term (atType := true) (depth := depth) (n := n) same left lf
    cases Option.some.inj (lx.symm.trans ly)
    exact lhs
  · obtain ⟨_,lx,_,lhs⟩ := ls.term (atType := true) (depth := depth) (n := n)
      (c := c.deeper) (outer := outer) same left (subset τ)
    cases Option.some.inj (lx.symm.trans ly)
    exact lhs
  · obtain ⟨_,lx,_,lhs⟩ := ls.term (atType := true) (depth := depth) (n := n) same left lf
    cases Option.some.inj (lx.symm.trans ly)
    exact lhs

theorem OperandSites.term {outer z first} (operand : OperandSites q first d t b e z)
    (same : q.toCx = scanCx { c with met := outer }) (pass : expected depth q n e = .ok ())
    (layout : lay c.st layDepth t = some σ) (child : LeafReady q c Γ d e) :
    (t ≠ .bool → BodyExpr.NumericRead c e.sp σ) ∧ ∃ a, trAt n .empty Γ c σ e = .ok a := by
  obtain ⟨item,active,sites⟩ := operand
  cases item with
  | logic ty run =>
    subst t
    obtain ⟨_,_,_,_,trace⟩ := BodyExpr.traceExpr run
    have actual := trace.expectedLayout.trans layout
    refine ⟨fun h => (h rfl).elim,?_⟩
    cases n with
    | zero => exact (Nat.lt_irrefl _ (Binary.expectedRoom pass)).elim
    | succ n =>
      exact child.1.atExpected run active sites same pass actual
        (fun scan => child.2 run active sites scan actual)
  | numeric _ run scalar =>
    have number : NumericOperand q d e t := ⟨_,_,_,_,run,active,sites,scalar⟩
    obtain ⟨_,ty,read,term⟩ := number.term (Γ := Γ) child.1 same pass
      (fun h flag sub seen ly => child.2 h flag sub seen ly)
    cases Option.some.inj (ty.symm.trans layout)
    exact ⟨fun _ => read,term⟩

private theorem combineChain {op l r}
    (kind : Binary.Kind op t) (layout : lay c.st layDepth t = some σ)
    (left : (t ≠ .bool → BodyExpr.NumericRead c l.sp σ ∨ bvAt c l.sp = none) ∧
      ∃ a, trAt n .empty Γ c σ l = .ok a)
    (right : (t ≠ .bool → BodyExpr.NumericRead c r.sp σ) ∧
      ∃ a, trAt n .empty Γ c σ r = .ok a) :
    ∃ v, trBinary (n+1) .empty Γ c op l r = .ok ⟨σ,v⟩ := by
  obtain ⟨rl,_,lhs⟩ := left
  obtain ⟨rr,_,rhs⟩ := right
  rcases kind with ⟨logic,rfl⟩ | ⟨arith,ty⟩
  · cases layout
    exact Binary.logicTerms logic lhs rhs
  have ne : t ≠ .bool := by rintro rfl; cases ty
  exact Binary.numericTerms ty (.inr ⟨arith,ty⟩) layout layout (rl ne) (rr ne) lhs rhs

open BodyLimits.Failure in
/-- At an internal accumulator the scanner charges no conversion
and the translator finds no bit-vector stamp. A right operand is
always translated at its checked layout, even with the same operator. -/
theorem ChainSites.term {outer op z} (tree : ChainSites q op d t b e z)
    (kind : Binary.Kind op t) (same : q.toCx = scanCx { c with met := outer })
    (pass : expected depth q n e = .ok ()) (layout : lay c.st layDepth t = some σ)
    (child : ∀ x, Want.ChainLeaf op e x → LeafReady q c Γ d x) :
    (t ≠ .bool → BodyExpr.NumericRead c e.sp σ ∨ bvAt c e.sp = none) ∧
      ∃ a, trAt n .empty Γ c σ e = .ok a := by
  induction tree generalizing depth n with
  | first atomic operand =>
    obtain ⟨read,term⟩ := operand.term same pass layout (child _ (.first atomic))
    exact ⟨fun ne => .inl (read ne),term⟩
  | @step l r a z pos flat _ operand absent ih =>
    obtain ⟨slot,plain⟩ := absent
    have free : charge q pos = 0 := by simp [charge,plain]
    rw [same] at slot plain
    change c.tyAtRec c.unit pos = none at slot
    change c.wantAtRec c.unit pos = none at plain
    refine ⟨fun _ => .inr (by simp [bvAt,Expr.sp,slot]),?_⟩
    cases n with
    | zero => exact (Nat.lt_irrefl _ (Binary.expectedRoom pass)).elim
    | succ n =>
      rw [expectedSucc] at pass
      have slow : immediate q (.mk (.binary op l r) pos) = false := by
        unfold immediate
        split <;> first | rfl | contradiction
      rw [slow] at pass
      cases depth with
      | zero => contradiction
      | succ depth =>
        have both : Binary.Both op := kind.elim (fun h => .inl h.1) (fun h => .inr (.inr h.1))
        obtain ⟨room,left,right⟩ := Binary.operands (i := depth) both pass
        rw [free,Nat.sub_zero] at room left right
        have lhs := ih left (fun x leaf => child x (.left flat leaf))
        have rhs := operand.term same right layout (child _ (.right flat))
        exact (BodyExpr.readyOfValue (by simp [Expr.k])
          (Binary.wrap (.inl plain) room (combineChain kind layout lhs rhs))).2

open BodyLayout BodyLayout.ValueOperands BodyLimits.Failure Binary.Fold in
/-- The checker only visits the initial pair and the later right
operands. At a skipped prefix dispatch can still read the right width. -/
theorem typedSpine {outer z v w op mid} (kind : Operand.Chain.Typed op)
    (tree : Spine d op w b e v mid) (active : b.record = true)
    (sites : DefinitionSites q b z e) (exit : Finish e mid z)
    (same : q.toCx = scanCx { c with met := outer })
    (pass : visit depth q n (.value e) = .ok ())
    (layout : lay c.st layDepth v.ty = some σ)
    (skip : c.wantAtRec c.unit e.sp = none ∨ c.met = some (c.unit,e.sp.lo,e.sp.hi))
    (child : ∀ x, Want.ChainLeaf op e x → ∀ {i}, LeafReady q c Γ i x) :
    ∃ a, tr (n - charge q e.sp) .empty Γ c e = .ok ⟨σ,a⟩ := by
  have flat : op ≠ .implies := by cases kind <;> decide
  have scanner : ({ q with met := none } : ScanCx).toCx = scanCx { c with met := none } := by
    change { q.toCx with met := none } = _
    rw [same]
    rfl
  induction tree generalizing depth n z with
  | @first l r s v mid single run =>
    cases depth with
    | zero => contradiction
    | succ i =>
      obtain ⟨room,left,right⟩ := Binary.inferredScan (i := i) (Binary.inferred kind) pass
      obtain ⟨_,_,_,pair,next⟩ := Binary.firstRun kind run
      cases d with
      | zero => rw [Check.binaryValuesAt] at next; contradiction
      | succ d =>
        obtain ⟨rfl,result⟩ := Binary.typedResult kind next
        obtain ⟨ly,allowed⟩ := result layout
        obtain ⟨_,ls,rs⟩ := DefinitionSites.initial sites exit active pair
        obtain ⟨_,ty,rl,rr,lhs,rhs⟩ := ls.inferred rs (c := c) (Γ := Γ)
          same left right (child _ (.left flat (.first (.inr single)))) (child _ (.right flat))
        cases Option.some.inj (ty.symm.trans ly)
        exact Binary.wrap (c := c) skip room (Binary.typedTerms allowed scanner (.inl rl) rr lhs rhs)
  | @step l r s y a p h u v mid tree next last ih =>
    cases depth with
    | zero => contradiction
    | succ i =>
      obtain ⟨room,left,right⟩ := Binary.inferredScan (i := i) (Binary.inferred kind) pass
      cases d with
      | zero => rw [Check.binaryValuesAt] at last; contradiction
      | succ d =>
        obtain ⟨rfl,result⟩ := Binary.typedResult kind last
        obtain ⟨ly,allowed⟩ := result layout
        obtain ⟨ls,empty,plain,previous,rs⟩ := sites.typedStep exit active kind tree next
        have free : charge q l.sp = 0 := by simp [charge,plain]
        rw [same] at empty plain
        have noBits : bvAt c l.sp = none := by
          change c.tyAtRec c.unit l.sp = none at empty
          unfold bvAt
          rw [empty]
          rfl
        obtain ⟨_,ty,rr,rhs⟩ := rs.term (atType := true) (depth := i) (n := n - charge q s - 2)
          same right (child _ (.right flat))
        cases Option.some.inj (ty.symm.trans ly)
        have term := ih ls ⟨fun _ h => h⟩ (prefixScan tree left)
          ((previous _ _).trans ly) (.inl plain) (fun x leaf => child x (.left flat leaf))
        rw [free,Nat.sub_zero] at term
        exact Binary.wrap (c := c) skip room (Binary.typedTerms allowed scanner (.inr noBits) rr
          (prefixTerm tree left term) rhs)

open BodyLayout BodyLayout.ValueOperands BodyLimits.Failure in
theorem typedValue {outer z v w op l r}
    (kind : Operand.Chain.Typed op)
    (run : (Check.exprAt d (.mk (.binary op l r) s) w).run b = .ok (v,z))
    (active : b.record = true) (sites : DefinitionSites q b z (.mk (.binary op l r) s))
    (same : q.toCx = scanCx { c with met := outer })
    (pass : visit depth q n (.value (.mk (.binary op l r) s)) = .ok ())
    (layout : lay c.st layDepth v.ty = some σ)
    (lf : ∀ x, Want.ChainLeaf op l x → ∀ {a Δ i}, q.toCx = scanCx { a with met := outer } →
      LeafReady q a Δ i x)
    (rf : ∀ {a Δ i}, q.toCx = scanCx { a with met := outer } → LeafReady q a Δ i r) :
    ∃ x, tr n .empty Γ c (.mk (.binary op l r) s) = .ok ⟨σ,x⟩ := by
  cases depth with
  | zero => contradiction
  | succ depth =>
    obtain ⟨site,_⟩ := valueSite pass
    obtain ⟨_,read,_,_,target⟩ := DefinitionSites.root (c := c) sites run active same site layout
    obtain ⟨i,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
    have body := trace.body
    cases i with
    | zero => rw [Check.exprBodyAt] at body; contradiction
    | succ i =>
      have intrinsic := trace.intrinsicLayout.trans layout
      obtain ⟨j,rfl,step⟩ := Binary.typedRun kind body
      have tree : Binary.Fold.Spine j op w b (.mk (.binary op l r) s) raw mid := by
        split at step
        · exact Binary.Fold.spine kind step
        · exact .first (by assumption) step
      refine visitedValue (c := { c with met := outer }) (m := c.met) same pass read target ?_
      intro k m enough _ skip
      have le : n - charge q s ≤ k := by rw [same]; exact enough
      have bare := typedSpine (c := { c with met := m }) (Γ := Γ) kind tree active sites
        (.full ⟨_,.inl run⟩ body) same pass intrinsic skip (by
          intro x leaf i
          cases leaf with
          | first stop =>
            rcases stop with rfl | bad
            · cases kind
            exact (bad (by cases kind <;> rfl)).elim
          | left _ prev => exact lf x prev same
          | right => exact rf same)
      obtain ⟨_,term⟩ := (BodyExpr.readyOfValue (by simp [Expr.k]) bare).2
      exact valueFromTerm (by intro lit; cases lit) (by simp [Expr.k])
        (Fuel.atType (Nat.succ_le_succ le) term)

open BodyLayout BodyLayout.ValueOperands BodyLimits.Failure in
theorem comparisonValue {outer z v w op l r}
    (kind : Binary.Equality op ∨ op = .le)
    (run : (Check.exprAt d (.mk (.binary op l r) s) w).run b = .ok (v,z))
    (active : b.record = true) (sites : DefinitionSites q b z (.mk (.binary op l r) s))
    (same : q.toCx = scanCx { c with met := outer })
    (pass : visit depth q n (.value (.mk (.binary op l r) s)) = .ok ())
    (layout : lay c.st layDepth v.ty = some σ)
    (lf : ∀ {a Δ i}, q.toCx = scanCx { a with met := outer } → LeafReady q a Δ i l)
    (rf : ∀ {a Δ i}, q.toCx = scanCx { a with met := outer } → LeafReady q a Δ i r) :
    ∃ x, tr n .empty Γ c (.mk (.binary op l r) s) = .ok ⟨σ,x⟩ := by
  cases depth with
  | zero => contradiction
  | succ depth =>
    obtain ⟨site,_⟩ := valueSite pass
    obtain ⟨_,read,_,_,target⟩ := DefinitionSites.root (c := c) sites run active same site layout
    obtain ⟨i,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
    have body := trace.body
    cases i with
    | zero => rw [Check.exprBodyAt] at body; contradiction
    | succ i =>
      have intrinsic := trace.intrinsicLayout.trans layout
      have data : ∃ j t, raw.ty = .bool ∧ Binary.Siblings j b l r mid t ∧
          (Binary.Equality op ∨ (op = .le ∧
            ∀ {st σ}, lay st layDepth t = some σ → Binary.Ordered σ)) := by
        rcases kind with eq | rfl
        · obtain ⟨_,_,_,_,ty,pair⟩ := Binary.equalityRun eq body
          exact ⟨_,_,ty,Binary.siblings pair,.inl eq⟩
        obtain ⟨_,_,_,_,ty,pair,ord⟩ := Binary.orderRun body
        exact ⟨_,_,ty,Binary.siblings pair,.inr ⟨rfl,ord⟩⟩
      obtain ⟨_,_,ty,tree,mode⟩ := data
      rw [ty] at intrinsic
      cases intrinsic
      obtain ⟨ls,rs⟩ := DefinitionSites.siblings sites (.full ⟨_,.inl run⟩ body) active tree
      refine visitedValue (c := { c with met := outer }) (m := c.met) same pass read target ?_
      intro j m enough _ skip
      let a := { c with met := m }
      have le : n - charge q s ≤ j := by rw [same]; exact enough
      have bare : ∃ x, tr (n - charge q s) .empty Γ a (.mk (.binary op l r) s) = .ok ⟨.bool,x⟩ := by
        rcases mode with eq | ⟨rfl,ord⟩
        · obtain ⟨room,left,right⟩ := Binary.inferredScan (i := depth) (.inl eq) pass
          exact Binary.wrap (c := a) skip room
            (ls.equality eq rs same left right (lf same) (rf same))
        have left : expected depth q (n - charge q s - 2) l = .ok () :=
          Edge.passes (d := depth) (child := .expected q (n - charge q s - 2) l)
            (k := .binary .le l r) (.binary (by decide)) (.left (atType := true)) pass
        have right : expected depth q (n - charge q s - 2) r = .ok () :=
          Edge.passes (d := depth) (child := .expected q (n - charge q s - 2) r)
            (k := .binary .le l r) (.binary (by decide)) (.right (atType := true)) pass
        exact Binary.wrap (c := a) skip (Binary.expectedRoom left)
          (ls.order rs ord same left right (lf same) (rf same) (fun _ => lf same))
      obtain ⟨_,term⟩ := (BodyExpr.readyOfValue (by simp [Expr.k]) bare).2
      exact valueFromTerm (by intro lit; cases lit) (by simp [Expr.k])
        (Fuel.atType (Nat.succ_le_succ le) term)

open BodyLayout BodyLayout.ValueOperands BodyLimits.Failure in
theorem membershipValue {outer z v w l r}
    (run : (Check.exprAt d (.mk (.binary .in_ l r) s) w).run b = .ok (v,z))
    (active : b.record = true) (sites : DefinitionSites q b z (.mk (.binary .in_ l r) s))
    (same : q.toCx = scanCx { c with met := outer })
    (pass : visit depth q n (.value (.mk (.binary .in_ l r) s)) = .ok ())
    (layout : lay c.st layDepth v.ty = some σ)
    (children : ∀ {a i mid j k}, Finish (.mk (.binary .in_ l r) s) mid z →
      BodyQuant.ProbeRun i b l r mid → q.toCx = scanCx { a with met := outer } →
      expected j q k l = .ok () → (MemberVisit.right q l r).run j q k = .ok () →
      ∃ term, trBinary (k+1) .empty Γ a .in_ l r = .ok ⟨.bool,term⟩) :
    ∃ x, tr n .empty Γ c (.mk (.binary .in_ l r) s) = .ok ⟨σ,x⟩ := by
  cases depth with
  | zero => contradiction
  | succ depth =>
    obtain ⟨site,room⟩ := valueSite pass
    obtain ⟨_,read,_,_,target⟩ := DefinitionSites.root (c := c) sites run active same site layout
    obtain ⟨i,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
    have body := trace.body
    have intrinsic := trace.intrinsicLayout.trans layout
    cases i with
    | zero => rw [Check.exprBodyAt] at body; contradiction
    | succ i =>
      rw [Check.exprBodyAt.eq_def] at body
      simp only [Expr.k] at body
      cases i with
      | zero => rw [Check.binaryAt] at body; contradiction
      | succ i =>
        obtain ⟨bool,probes⟩ :=
          BodyQuant.probeRun (d := i) (l := l) (r := r) (sp := s) (want := w) body
        rw [bool] at intrinsic
        cases intrinsic
        have scans := pass
        simp only [Expr.sp] at site room
        rw [MemberVisit.valueRun (d := depth) site room,MemberVisit.run] at scans
        obtain ⟨_,left,right⟩ := BodyLimits.splitRun scans
        refine visitedValue (c := { c with met := outer }) (m := c.met) same pass read target ?_
        intro j m enough _ skip
        let a := { c with met := m }
        have le : n - charge q s ≤ j := by rw [same]; exact enough
        have bare : ∃ x, tr (n - charge q s) .empty Γ a (.mk (.binary .in_ l r) s) = .ok ⟨.bool,x⟩ :=
          Binary.wrap (c := a) skip (Binary.expectedRoom left)
            (children (.full ⟨_,.inl run⟩ trace.body) probes same left right)
        obtain ⟨_,term⟩ := (BodyExpr.readyOfValue (by simp [Expr.k]) bare).2
        exact valueFromTerm (by intro lit; cases lit) (by simp [Expr.k])
          (Fuel.atType (Nat.succ_le_succ le) term)

open BodyLimits.Failure in
/-- The block spends one unit on the name. Only the initializer
spends a second unit on trLetValue. The suffix keeps that unit. -/
theorem inferredScan {x : Ident} {path pat pos ss tail}
    (scan : suffix depth q n false
      (.let_ (.mk (.path ⟨[x],path⟩) pat) none e pos :: ss) tail = .ok ()) :
    visit depth q (n-1-1) (.value e) = .ok () ∧
    suffix depth q (n-1) false ss tail = .ok () := by
  rw [operandsRun ⟨by simp,by simp⟩ .none] at scan
  obtain ⟨_,first,rest⟩ := BodyLimits.splitRun scan
  refine ⟨?_,rest⟩
  simp only [operands,Bool.false_eq_true,↓reduceIte] at first
  obtain ⟨_,rhs,_⟩ := BodyLimits.splitRun first
  exact rhs

/-- Agreement for just the names introduced by this constant block.
A new occurrence of a name replaces its earlier type in both scopes. -/
def LocalBindings (names : List String) (b : St) (Γ : TyEnv) (c : Cx) : Prop :=
  ∀ name ∈ names, ∃ ty info τ,
    BodyBindings.visible b name = some (ty,info) ∧ lay c.st layDepth ty = some τ ∧
    c.locals.lookup name = some (c.name name) ∧ Γ (c.name name) = some τ

theorem LocalBindings.empty : LocalBindings [] b Γ c := by
  intro name mem
  contradiction

theorem LocalBindings.extend {names v u z path pat} {x : Ident}
    (locals : LocalBindings names b Γ c)
    (run : (Check.exprAt d e none).run b = .ok (v,u))
    (write : (Check.letPatternAt d (.mk (.path ⟨[x],path⟩) pat) v.ty v.plain).run u =
      .ok ((),z))
    (layout : lay c.st layDepth v.ty = some σ) :
    LocalBindings (x.text :: names) z (Γ.extend (c.name x.text) σ) (c.bind x.text) := by
  have post : z = BodyBindings.push u ⟨.source x.text,v.ty,v.plain⟩ := by
    cases d with
    | zero => rw [Check.letPatternAt.eq_1] at write; contradiction
    | succ d => rw [Check.letPatternAt] at write; cases write; rfl
  subst z
  intro name mem
  rw [BodyBindings.visiblePush]
  change ∃ ty info τ, (if name = x.text then some (v.ty,v.plain) else BodyBindings.visible u name) =
    some (ty,info) ∧ lay c.st layDepth ty = some τ ∧
    (c.bind x.text).locals.lookup name = some (c.name name) ∧
    (Γ.extend (c.name x.text) σ) (c.name name) = some τ
  by_cases eq : name = x.text
  · subst name
    exact ⟨v.ty,v.plain,σ,by simp,layout,by simp [Cx.bind,Cx.bindVar,Cx.name],
      by simp [TyEnv.extend]⟩
  obtain ⟨ty,info,τ,seen,decl,found,bound⟩ := locals name ((List.mem_cons.mp mem).resolve_left eq)
  have ne : c.name name ≠ c.name x.text := fun same =>
    eq ((String.append_right_inj (c.fn ++ ".")).mp same)
  refine ⟨ty,info,τ,?_,decl,?_,?_⟩
  · rw [ite_eq_right eq]
    unfold BodyBindings.visible at seen ⊢
    rwa [(BodyExpr.exprPreserves run).1]
  · simpa only [Cx.bind,Cx.bindVar,Cx.name,List.lookup_cons,beq_eq_false_iff_ne.mpr eq,
      Bool.false_eq_true,↓reduceIte] using found
  · change (Γ.extend (c.name x.text) σ) (c.name name) = _
    rwa [TyEnv.extend,ite_eq_right ne]

/-- The names available at an operand are precisely the preceding
inferred bindings. An initializer cannot see its own write. -/
inductive PrefixInput (tail : SExpr) :
    List String → List SStmt → List String → SExpr → Prop where
  | last {pre} : PrefixInput tail pre [] pre tail
  | first {pre x path pat arg pos ss} :
      PrefixInput tail pre (.let_ (.mk (.path ⟨[x],path⟩) pat) none arg pos :: ss) pre arg
  | later {pre} {x : Ident} {path pat arg pos ss names e} :
      PrefixInput tail (x.text :: pre) ss names e →
      PrefixInput tail pre (.let_ (.mk (.path ⟨[x],path⟩) pat) none arg pos :: ss) names e

open BodyLimits.Failure in
/-- Infer the layout from this initializer's recorded type. The
enclosing block result only fixes its tail, never this binding. -/
theorem inferredTerm {z v outer}
    (run : (Check.exprAt d e none).run b = .ok (v,z))
    (active : b.record = true) (sites : DefinitionSites q b z e)
    (same : q.toCx = scanCx { c with met := outer })
    (pass : visit depth q (n-1) (.value e) = .ok ())
    (child : ∀ {τ}, lay c.st layDepth v.ty = some τ →
      ∃ t, tr (n-1) .empty Γ c e = .ok ⟨τ,t⟩) :
    ∃ τ, lay c.st layDepth v.ty = some τ ∧
      ∃ t, trLetValue n .empty Γ c none e = .ok ⟨τ,t⟩ := by
  cases depth with
  | zero => contradiction
  | succ i =>
    obtain ⟨site,room⟩ := valueSite pass
    have input : SiblingSite q d false e v.ty :=
      ⟨_,_,_,_,.inl run,active,sites,fun _ _ => rfl⟩
    obtain ⟨τ,layout,_⟩ := input.read site
    rw [same] at layout
    change lay c.st layDepth v.ty = some τ at layout
    cases n with
    | zero => contradiction
    | succ n =>
      obtain ⟨t,term⟩ := child layout
      exact ⟨_,layout,letTerm (w := none) ⟨layout,n,rfl,t,term⟩ rfl⟩

open BodyLimits.Failure in
/-- Each child is tied to the checker state at its translation position.
The tail alone inherits the block hint. -/
theorem inferredSequence {ss tail w v z outer pre}
    (names : InferredNames ss) (locals : LocalBindings pre b Γ c)
    (run : (values d w ss tail).run b = .ok (v,z))
    (layout : lay c.st layDepth v.ty = some σ)
    (same : q.toCx = scanCx { c with met := outer })
    (scan : suffix depth q n false ss tail = .ok ())
    (children : ∀ {cx a x t k ns}, BodyExpr.NameVisit d tail w c b ss n cx a x t k →
      PrefixInput tail pre ss ns x → a.record = true ∧
      ∃ y u, (Check.exprAt d x t).run a = .ok (y,u) ∧ DefinitionSites q a u x ∧
        ∀ {Δ τ}, LocalBindings ns a Δ cx → visit depth q k (.value x) = .ok () →
          lay cx.st layDepth y.ty = some τ → ∃ term, tr k .empty Δ cx x = .ok ⟨τ,term⟩) :
    ∃ t, trBlock n .empty Γ c ss tail = .ok ⟨σ,t⟩ := by
  induction names generalizing b c Γ n pre with
  | nil =>
    rw [BodyLimits.Failure.empty] at scan
    simp only [values,List.forIn_nil,pure_bind] at run
    obtain ⟨_,_,_,actual,_,ready⟩ := children .tailValue .last
    rw [run] at actual
    cases actual
    cases depth with
    | zero => contradiction
    | succ i =>
      have room := (valueSite (d := i) (e := tail) scan).2
      cases n with
      | zero => contradiction
      | succ n =>
        obtain ⟨_,term⟩ := ready locals scan layout
        exact ⟨_,valueNil term⟩
  | @cons x path pat e pos ss _ ih =>
    obtain ⟨_,head,rest⟩ := valuesCons run
    obtain ⟨pass,later⟩ := inferredScan scan
    obtain ⟨active,_,_,actual,sites,ready⟩ :=
      children (.rhs (.direct (by intro _ _ h; cases h)) rfl) .first
    obtain ⟨j,rfl⟩ : ∃ j, n = j+1 := by
      cases depth with
      | zero => contradiction
      | succ i =>
        have := (valueSite (d := i) (e := e) pass).2
        exact ⟨n-1,by omega⟩
    obtain ⟨τ,decl,_,term⟩ := inferredTerm (Γ := Γ) (n := j) actual active sites same pass
      (ready locals pass)
    obtain ⟨_,_,⟨_,_,_,ann,expr,_,patRun⟩⟩ := rhsRun head
    cases ann
    rw [actual] at expr
    cases expr
    obtain ⟨_,done⟩ := ih (n := j) (locals.extend actual patRun decl) rest layout same later
      (fun sub loc => children (.later head sub) (.later loc))
    exact ⟨_,valueName path pat pos term done⟩

open BodyLimits.Failure Conditional.Recording in
/-- A guard and an ordinary alternative use the expected-type entry.
A peeled alternative enters the value translator inside an empty block.
Both requests use the same checked occurrence. -/
def RowTerms (q : ScanCx) (c : Cx) (Γ : TyEnv) (d : Nat) (parent finish : St)
    (x : SExpr) (σ : Ty) : Prop :=
  Checked q d c.st x σ parent finish →
    (∀ {i k}, expected i q k x = .ok () → ∃ a, trAt k .empty Γ c σ x = .ok a) ∧
    (∀ {i k}, visit i q k (.value x) = .ok () → ∃ a, tr k .empty Γ c x = .ok ⟨σ,a⟩)

theorem LeafReady.rowTerms {outer parent finish}
    (ready : LeafReady q c Γ d e) (same : q.toCx = scanCx { c with met := outer }) :
    RowTerms q c Γ d parent finish e σ := by
  rintro ⟨_,_,_,_,run,active,sites,_,_,layout⟩
  exact ⟨fun pass => ready.term run active sites same pass layout,
    fun pass => (ready.2 run active sites pass layout).1⟩

open BodyLayout BodyLimits.Failure Conditional.Recording in
private theorem checkedTail {x pos j parent finish}
    (h : Checked q d c.st x σ parent finish) (ready : RowTerms q c Γ d parent finish x σ)
    (scan : visit depth q n (.block false (.mk [] x pos)) = .ok ()) (bound : n ≤ j) :
    ∃ t, trBlock j .empty Γ c [] x = .ok ⟨σ,t⟩ := by
  cases depth with
  | zero => contradiction
  | succ depth =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [blockSucc,BodyLimits.Failure.empty] at scan
      obtain ⟨_,term⟩ := (ready h).2 scan
      exact ⟨_,trBlock_mono bound (valueNil term)⟩

open BodyLimits.Failure in
/-- A block consumer supplies translation at the actual checker visit.
The scanner does not change as the target context gains local names. -/
def NameTerms (q : ScanCx) (d : Nat) (start : St) (w : Option Check.Ty)
    (ss : List SStmt) (tail : SExpr) (outer : Option (Nat × Nat × Nat)) : Prop :=
  ∀ {base n cx a x t k ns y u Δ i τ},
    BodyExpr.NameVisit d tail w base start ss n cx a x t k →
    PrefixInput tail [] ss ns x → q.toCx = scanCx { cx with met := outer } →
    (Check.exprAt d x t).run a = .ok (y,u) → a.record = true → DefinitionSites q a u x →
    LocalBindings ns a Δ cx → visit i q k (.value x) = .ok () →
    lay cx.st layDepth y.ty = some τ → ∃ term, tr k .empty Δ cx x = .ok ⟨τ,term⟩

theorem closedNames {ss x pos outer w}
    (ready : ∀ arg, RowInput (.mk ss x pos) arg → ∀ {a Δ},
      q.toCx = scanCx { a with met := outer } → LeafReady q a Δ d arg) :
    NameTerms q d b w ss x outer := by
  intro base n cx a arg t k ns y u Δ i τ atArg _ same run active sites _ pass layout
  exact ((ready arg (nameSource atArg) same).2 run active sites pass layout).1

open BodyLayout BodyLimits.Failure in
/-- Standalone and branch blocks share this application of the sequence
induction. Retain the concrete loop so a local read can use its exit. -/
theorem checkedLoop {ss x pos j outer w v z}
    (names : InferredNames ss)
    (loop : (values d w ss x).run b = .ok (v,z)) (flag : b.record = true)
    (result : lay c.st layDepth v.ty = some σ)
    (inputs : ∀ {base n cx a arg t k}, BodyExpr.NameVisit d x w base b ss n cx a arg t k →
      ∃ y u, (Check.exprAt d arg t).run a = .ok (y,u) ∧ DefinitionSites q a u arg)
    (same : q.toCx = scanCx { c with met := outer })
    (terms : NameTerms q d b w ss x outer)
    (scan : visit depth q n (.block false (.mk ss x pos)) = .ok ()) (bound : n ≤ j) :
    ∃ t, trBlock j .empty Γ c ss x = .ok ⟨σ,t⟩ := by
  cases depth with
  | zero => contradiction
  | succ depth =>
    cases n with
    | zero => contradiction
    | succ fuel =>
      rw [blockSucc] at scan
      suffices hit : ∃ t, trBlock (fuel+1) .empty Γ c ss x = .ok ⟨σ,t⟩ by
        obtain ⟨_,term⟩ := hit
        exact ⟨_,trBlock_mono bound term⟩
      refine inferredSequence names .empty loop result same scan ?_
      intro ctx start arg hint k ns atArg reached
      obtain ⟨y,u,actual,sites⟩ := inputs atArg
      have active := atArg.progress.record.trans flag
      have eq := same.trans
        (congrArg (fun a : Cx => { a with self := none, met := outer }) atArg.sameCaller.symm)
      exact ⟨active,_,_,actual,sites,fun locals pass layout =>
        terms atArg reached eq actual active sites locals pass layout⟩

/-- The checker enters a branch before executing its name loop and
leaves it before closing the join. Keep both boundaries available to
the operand proof, independent of the translation's row budget. -/
def ArmTerms (q : ScanCx) (d : Nat) (parent finish : St) (arm : _root_.Surface.Block)
    (outer : Option (Nat × Nat × Nat)) : Prop :=
  ∀ {a u w y}, (values d w (rowStatements arm) (BodyLayout.Conditions.tail arm)).run a =
    .ok (y,u) → a.record = true → a.cur = parent.cur → Pass.During u finish →
    NameTerms q d a w (rowStatements arm) (BodyLayout.Conditions.tail arm) outer

theorem closedArm {parent finish arm outer}
    (ready : ∀ arg, RowInput arm arg → ∀ {a Δ},
      q.toCx = scanCx { a with met := outer } → LeafReady q a Δ d arg) :
    ArmTerms q d parent finish arm outer := by
  obtain ⟨ss,x,pos⟩ := arm
  intro a u w y _ _ _ _
  exact closedNames (pos := pos) ready

open BodyLayout BodyLimits.Failure Conditional.Recording in
/-- The standalone value and a conditional arm share the same
inferred sequence. Only the surrounding scan consumes different fuel. -/
theorem checkedNames {ss x pos j outer parent finish}
    (names : InferredNames ss)
    (h : CheckedBlock q d c.st ss x σ parent finish)
    (same : q.toCx = scanCx { c with met := outer })
    (ready : ArmTerms q d parent finish (.mk ss x pos) outer)
    (scan : visit depth q n (.block false (.mk ss x pos)) = .ok ()) (bound : n ≤ j) :
    ∃ t, trBlock j .empty Γ c ss x = .ok ⟨σ,t⟩ := by
  obtain ⟨_,_,_,_,loop,flag,unit,post,result,inputs⟩ := h
  exact checkedLoop names loop flag result inputs same (ready loop flag unit post) scan bound

open BodyLayout BodyLimits.Failure Conditional.Recording in
private theorem checkedThen {ss x pos j outer parent finish}
    (names : InferredNames ss)
    (h : CheckedBlock q d c.st ss x σ parent finish)
    (same : q.toCx = scanCx { c with met := outer })
    (ready : ArmTerms q d parent finish (.mk ss x pos) outer)
    (scan : visit depth q (n-1) (.block false (.mk ss x pos)) = .ok ())
    (positive : 0 < n) (bound : n ≤ j) :
    ∃ t, trBlockAt j .empty Γ c σ ss x = .ok t := by
  cases j with
  | zero => omega
  | succ j =>
    obtain ⟨_,term⟩ := checkedNames (Γ := Γ) names h same ready scan (show n-1 ≤ j by omega)
    simp [trBlockAt.eq_def,term,Bind.bind,Except.bind,STm.at,Tm.at?,Tm.cast,pure,Except.pure]

open BodyLayout BodyLimits.Failure in
/-- The block result is checked separately from each inferred binding.
The scan keeps its source context as names extend the translator. -/
theorem inferredBlockValue {z v w outer x pos ss}
    (names : InferredNames ss)
    (run : (Check.exprAt d (.mk (.block (.mk ss x pos)) s) w).run b = .ok (v,z))
    (active : b.record = true) (sites : DefinitionSites q b z (.mk (.block (.mk ss x pos)) s))
    (same : q.toCx = scanCx { c with met := outer })
    (pass : visit depth q n (.value (.mk (.block (.mk ss x pos)) s)) = .ok ())
    (layout : lay c.st layDepth v.ty = some σ)
    (terms : ∀ {i raw mid a u y}, d = i+4 →
      (Check.exprBodyAt (i+2) (.mk (.block (.mk ss x pos)) s) w).run b = .ok (raw,mid) →
      Check.enter.run b = .ok ((),a) → (values i w ss x).run a = .ok (y,u) →
      Check.leave.run u = .ok ((),mid) → NameTerms q i a w ss x outer) :
    ∃ t, tr n .empty Γ c (.mk (.block (.mk ss x pos)) s) = .ok ⟨σ,t⟩ := by
  cases depth with
  | zero => contradiction
  | succ depth =>
    obtain ⟨site,room⟩ := valueSite pass
    obtain ⟨_,read,_,_,target⟩ := DefinitionSites.root (c := c) sites run active same site layout
    have block : visit depth q (valueBudget q n s) (.block false (.mk ss x pos)) = .ok () :=
      BranchChild.passes (d := depth) .block pass
    rw [same] at room
    change charge c s < n at room
    obtain ⟨i,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
    have body := trace.body
    have intrinsic := trace.intrinsicLayout.trans layout
    cases i with
    | zero => rw [Check.exprBodyAt] at body; contradiction
    | succ i =>
      cases i with
      | zero =>
        rw [Check.exprBodyAt.eq_def] at body
        simp only [Expr.k,Check.blockAt.eq_1] at body
        contradiction
      | succ i =>
        obtain ⟨a,u,y,enter,loop,leave,ty⟩ := valuesBlockRun body
        have flag : a.record = true := by cases enter; exact active
        have result : lay c.st layDepth y.ty = some σ := by rw [ty]; exact intrinsic
        refine visitedValue (c := { c with met := outer }) (m := c.met) same pass read target ?_
        intro j m enough _ skip
        change n - charge c s ≤ j at enough
        let cx := { c with met := m }
        have bound := operandBudget (c := c) same enough
        obtain ⟨_,lifted⟩ := checkedLoop (Γ := Γ) (c := cx) names loop flag result
          (fun loc => sites.namedInput run body enter loc) same
          (terms rfl body enter loop leave) block bound
        have bypass : cx.wantAtRec cx.unit s = none ∨
            ∃ dst, cx.wantAtRec cx.unit s = some dst ∧
              (cx.met != some (cx.unit,s.lo,s.hi)) = false :=
          skipMeeting (c := c) (s := s) (mark := m) skip
        change ∃ t, tr j .empty Γ cx _ = .ok ⟨_,t⟩
        rw [show j = j-1+1 by omega]
        rcases bypass with plain | ⟨_,eq,off⟩
        · exact ⟨_,valueBlock pos s plain lifted⟩
        simp only [tr,eq,off,Bool.false_eq_true,↓reduceIte]
        exact ⟨_,lifted⟩

open BodyLayout BodyLimits.Failure Conditional.Recording in
/-- A row consumes a test and a block at different depths. The
alternative may be another stamped row without its own exprAt. -/
private theorem checkedRow {outer test yes no pos j ss parent finish}
    (names : InferredNames ss)
    (same : q.toCx = scanCx { c with met := outer })
    (pass : visit (depth+1) q n (.value (.mk (.if_ test (.mk ss yes pos) (some no)) s)) = .ok ())
    (read : c.tyAt s = .ok σ)
    (skip : c.wantAtRec c.unit s = none ∨ c.met = some (c.unit,s.lo,s.hi))
    (bound : valueBudget q n s ≤ j)
    (cond : Checked q d c.st test .bool parent finish) (body : CheckedBlock q (d-1) c.st ss yes σ parent finish)
    (testIH : RowTerms q c Γ d parent finish test .bool)
    (yesIH : ArmTerms q (d-1) parent finish (.mk ss yes pos) outer)
    (alt : expected depth q (valueBudget q n s) no = .ok () →
      ∃ a, trAt (valueBudget q n s) .empty Γ c σ no = .ok a) :
    ∃ t, tr (j+1) .empty Γ c (.mk (.if_ test (.mk ss yes pos) (some no)) s) = .ok ⟨σ,t⟩ := by
  have scan : expected depth q (valueBudget q n s) test = .ok () :=
    BranchChild.passes (d := depth) .test pass
  have block : visit depth q (valueBudget q n s-1) (.block false (.mk ss yes pos)) = .ok () :=
    BranchChild.passes (d := depth) .yes pass
  obtain ⟨_,term⟩ := (testIH cond).1 scan
  have a := Fuel.atType bound term
  obtain ⟨_,b⟩ := checkedThen (Γ := Γ) names body same yesIH block (Binary.expectedRoom scan) bound
  obtain ⟨_,other⟩ := alt (BranchChild.passes (d := depth) .no pass)
  have e := Fuel.atType bound other
  cases hit : c.wantAtRec c.unit s with
  | none => exact ⟨_,valueIf pos s hit read a b e⟩
  | some dst =>
    have marker := skip.resolve_left (by simp [hit])
    rw [tr,hit]
    simp only [marker,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,read,a,b,e,
      Bind.bind,Except.bind]
    exact ⟨_,rfl⟩

open BodyLayout BodyLimits.Failure Conditional.Recording in
/-- The scanner and translator see the original alternative. Only the
checker peels a single empty block, leaving that span without a conversion. -/
theorem lastAlternative {outer parent finish}
    (same : q.toCx = scanCx { c with met := outer })
    (absent : ∀ {sp}, Peeled e sp → q.toCx.wantAtRec q.toCx.unit sp = none)
    (h : Checked q d c.st (BodyExpr.ifElse e) σ parent finish)
    (ready : RowTerms q c Γ d parent finish (BodyExpr.ifElse e) σ)
    (scan : expected depth q n e = .ok ()) :
    ∃ a, trAt n .empty Γ c σ e = .ok a := by
  by_cases plainElse : BodyExpr.ifElse e = e
  · rw [plainElse] at h ready
    exact (ready h).1 scan
  · obtain ⟨x,pos,s,rfl⟩ := BodyExpr.strippedElse plainElse
    change Checked q d c.st x σ parent finish at h
    change RowTerms q c Γ d parent finish x σ at ready
    have free := absent .last
    have plain : c.wantAtRec c.unit s = none := by rw [same] at free; exact free
    have zero : charge q s = 0 := by simp [charge,free]
    have room := Binary.expectedRoom scan
    cases n with
    | zero => contradiction
    | succ n =>
      rw [expectedSucc,Conditional.indirect .block] at scan
      cases depth with
      | zero => contradiction
      | succ depth =>
        have block : visit depth q (valueBudget q n s) (.block false (.mk [] x pos)) = .ok () :=
          BranchChild.passes (d := depth) .block scan
        have paid := (valueSite scan).2
        cases n with
        | zero => contradiction
        | succ n =>
          rw [valueBudget,zero,Nat.sub_zero,Nat.add_sub_cancel] at block
          obtain ⟨_,term⟩ := checkedTail h ready block (Nat.le_refl n)
          have value := valueBlock pos s plain term
          simp [trAt.eq_def,value,Bind.bind,Except.bind,STm.at,Tm.at?,Tm.cast,pure,Except.pure]

open BodyLayout BodyLimits.Failure Conditional.Recording in
/-- The original schedule supplies each checked call and joined layout.
IfRows.translate owns the recursion, budget and conversion marker.
This client restricts the assignment evidence to the next row. -/
theorem assignmentArms {outer rows sites last parent finish}
    (chain : BodyExpr.IfChain e rows sites last)
    (names : ∀ r ∈ rows.toList, InferredNames (rowStatements r.2))
    (same : q.toCx = scanCx { c with met := outer })
    (checks : Joined q d rows.toList sites.toList last σ parent finish)
    (absent : ∀ {sp}, Peeled e sp → q.toCx.wantAtRec q.toCx.unit sp = none)
    (tests : ∀ r ∈ rows.toList, ∀ {a}, q.toCx = scanCx { a with met := outer } →
      RowTerms q a Γ d parent finish r.1 .bool)
    (blocks : ∀ r ∈ rows.toList, ArmTerms q (d-1) parent finish r.2 outer)
    (alt : ∀ {a}, q.toCx = scanCx { a with met := outer } →
      RowTerms q a Γ d parent finish (BodyExpr.ifElse last) σ)
    (scan : expected depth q n e = .ok ()) :
    ∃ a, trAt n .empty Γ c σ e = .ok a := by
  let P : BodyExpr.IfRows.Evidence := fun a _ _ expr rs ps =>
    q.toCx = scanCx { a with met := outer } ∧
    Joined q d rs ps last σ parent finish ∧
    (∀ {sp}, Peeled expr sp → q.toCx.wantAtRec q.unit sp = none) ∧
    (∀ r ∈ rs, InferredNames (rowStatements r.2)) ∧
    (∀ r ∈ rs, ∀ {u}, q.toCx = scanCx { u with met := outer } → RowTerms q u Γ d parent finish r.1 .bool) ∧
    (∀ r ∈ rs, ArmTerms q (d-1) parent finish r.2 outer)
  refine BodyExpr.IfRows.translate (P := P) chain (by rw [same]; exact ⟨rfl,rfl,rfl⟩) scan
    ⟨same,checks,absent,names,tests,blocks⟩ ?_ ?_
  · intro a i j test ss x pos no s rest ps _ here _ site
    intro k u guard arm _
    obtain ⟨eq,joined,free,ns,guards,bodies⟩ := here
    have next : q.toCx = scanCx { u with met := outer } := by
      dsimp only [u,BodyExpr.IfRows.after]
      split <;> exact eq
    obtain ⟨cond,body⟩ := joined.row List.mem_cons_self
    obtain ⟨read,target⟩ := joined.stamp List.mem_cons_self site
    rw [next] at cond body
    refine ⟨read,target,(guards _ List.mem_cons_self next cond).1 guard,
      checkedThen (c := u) (ns _ List.mem_cons_self) body next (bodies _ List.mem_cons_self)
        arm (Binary.expectedRoom guard) (Nat.le_refl k),next,?_,?_,?_,?_,?_⟩
    · exact ⟨fun hit => joined.row (.tail _ hit),joined.alt,fun hit => joined.stamp (.tail _ hit)⟩
    · exact fun h => free (.more h)
    · exact fun r hit => ns r (.tail _ hit)
    · exact fun r hit => guards r (.tail _ hit)
    · exact fun r hit => bodies r (.tail _ hit)
  · intro a i j _ here seen
    obtain ⟨eq,joined,free,_⟩ := here
    have endCheck := joined.alt
    rw [eq] at endCheck
    exact lastAlternative eq free endCheck (alt eq) seen

open BodyLayout BodyLimits.Failure Conditional.Recording in
theorem conditionalValue {z v w outer test yes ss pos no rows spans last}
    (rest : BodyExpr.IfChain no rows spans last)
    (here : InferredNames ss)
    (laterNames : ∀ r ∈ rows.toList, InferredNames (rowStatements r.2))
    (run : (Check.exprAt d (.mk (.if_ test (.mk ss yes pos) (some no)) s) w).run b = .ok (v,z))
    (active : b.record = true)
    (sites : DefinitionSites q b z (.mk (.if_ test (.mk ss yes pos) (some no)) s))
    (same : q.toCx = scanCx { c with met := outer })
    (pass : visit depth q n (.value (.mk (.if_ test (.mk ss yes pos) (some no)) s)) = .ok ())
    (layout : lay c.st layDepth v.ty = some σ)
    (cond : ∀ {a i mid}, Pass.During mid z → q.toCx = scanCx { a with met := outer } →
      RowTerms q a Γ i b mid test .bool)
    (body : ∀ {i mid}, Pass.During mid z → ArmTerms q i b mid (.mk ss yes pos) outer)
    (tests : ∀ r ∈ rows.toList, ∀ {a i mid}, Pass.During mid z →
      q.toCx = scanCx { a with met := outer } → RowTerms q a Γ i b mid r.1 .bool)
    (blocks : ∀ r ∈ rows.toList, ∀ {i mid}, Pass.During mid z → ArmTerms q i b mid r.2 outer)
    (alt : ∀ {a i mid}, Pass.During mid z → q.toCx = scanCx { a with met := outer } →
      RowTerms q a Γ i b mid (BodyExpr.ifElse last) σ) :
    ∃ t, tr n .empty Γ c (.mk (.if_ test (.mk ss yes pos) (some no)) s) = .ok ⟨σ,t⟩ := by
  cases depth with
  | zero => contradiction
  | succ depth =>
    obtain ⟨site,room⟩ := valueSite pass
    obtain ⟨_,read,_,numeric,target⟩ := DefinitionSites.root (c := c) sites run active same site layout
    rw [same] at room
    change charge c s < n at room
    obtain ⟨i,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
    have check := trace.body
    cases i with
    | zero => rw [Check.exprBodyAt] at check; contradiction
    | succ i =>
      cases i with
      | zero =>
        rw [Check.exprBodyAt.eq_def] at check
        simp only [Expr.k] at check
        rw [Check.ifExprAt] at check
        contradiction
      | succ i =>
        obtain ⟨_,_,actual,post⟩ := expressionInterval run
        rw [check] at actual
        cases actual
        have parts := joined rest check active sites (.full ⟨_,.inl run⟩ check)
          (σ := σ) (by rw [same]; exact trace.intrinsicLayout.trans layout)
        obtain ⟨l,t⟩ := parts.row List.mem_cons_self
        rw [same] at l t
        have later : Joined q i rows.toList spans.toList last σ b mid :=
          ⟨fun hit => parts.row (.tail _ hit),parts.alt,parts.stamp⟩
        refine visitedValue (c := { c with met := outer }) (m := c.met) same pass read target ?_
        intro j m enough _ skip
        change n - charge c s ≤ j at enough
        let cx := { c with met := m }
        have typed : cx.tyAt s = .ok σ := markedRead numeric
        have bound := operandBudget (c := c) same enough
        rw [show j = j-1+1 by omega]
        refine checkedRow (c := cx) here same pass typed skip bound l t (cond post same)
          (body post) ?_
        refine assignmentArms (c := cx) rest laterNames same later ?_ (fun r h => tests r h post)
          (fun r h => blocks r h post) (alt post)
        exact fun peeled => (peeledAbsent check sites (.full ⟨_,.inl run⟩ check) peeled).2

theorem projectReady {z v w outer x j js pos}
    (run : (Check.exprAt d (.mk (.component x j js) pos) w).run b = .ok (v,z))
    (active : b.record = true) (sites : DefinitionSites q b z (.mk (.component x j js) pos))
    (same : q.toCx = scanCx { c with met := outer })
    (pass : BodyLimits.Failure.visit depth q n (.value (.mk (.component x j js) pos)) = .ok ())
    (layout : lay c.st layDepth v.ty = some σ)
    (operand : ∀ {ρ}, SingleChild q c Γ d b w (.mk (.component x j js) pos) x ρ) :
    BodyExpr.Ready n .empty Γ c (.mk (.component x j js) pos) σ := by
  apply BodyExpr.readyOfValue (by simp [Expr.k])
  cases depth with
  | zero => contradiction
  | succ depth =>
    obtain ⟨site,paid⟩ := BodyLimits.Failure.valueSite pass
    have seen : expected depth q (BodyLayout.valueBudget q n pos) x = .ok () :=
      BodyLayout.ValueOperands.Edge.passes (d := depth) .projection (.one (atType := true)) pass
    have baseSite := expectedSite seen
    obtain ⟨_,read,_,_,target⟩ :=
      DefinitionSites.root (c := c) sites run active same site layout
    obtain ⟨i,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
    have body := trace.body
    cases i with
    | zero => rw [Check.exprBodyAt] at body; contradiction
    | succ i =>
      obtain ⟨base,cs,child,ty,item⟩ := BodyExpr.componentRun body
      have sub : DefinitionSites q b mid x := DefinitionSites.single .component sites run body
      have slot := (sub.checked (.here child)).1
      rw [same] at slot baseSite paid
      change BodyLimits.Failure.charge c pos < n at paid
      let caller := { c with met := outer }
      refine visitedValue (c := caller) (m := c.met) same pass read target ?_
      intro k m room _ skip
      change n - BodyLimits.Failure.charge c pos ≤ k at room
      rw [show k = (k-1)+1 by omega]
      refine checkedComponent (c := caller) (mark := m) skip child ty item active slot baseSite
        (trace.intrinsicLayout.trans layout) ?_
      intro ρ ly
      have cost : BodyLayout.valueBudget q n pos ≤ k-1 := by
        unfold BodyLayout.valueBudget
        rw [same]
        exact Nat.sub_le_sub_right room 1
      obtain ⟨_,term⟩ := operand (m := m) child sub (fun later => later.after rfl body) seen ly
      exact ⟨_,Fuel.atType cost term⟩

theorem tupleReady {z v w outer xs pos}
    (run : (Check.exprAt d (.mk (.tuple xs) pos) w).run b = .ok (v,z))
    (active : b.record = true) (sites : DefinitionSites q b z (.mk (.tuple xs) pos))
    (same : q.toCx = scanCx { c with met := outer })
    (pass : BodyLimits.Failure.visit depth q n (.value (.mk (.tuple xs) pos)) = .ok ())
    (layout : lay c.st layDepth v.ty = some σ)
    (operand : ∀ x ∈ xs, ∀ {i a u hint arg m j k τ},
      (Check.exprAt i x hint).run a = .ok (arg,u) → a.record = true → DefinitionSites q a u x →
      a.cur = b.cur → a.body = b.body → Pass.During u z →
      (∀ {stop}, BodyExpr.ExitInterval stop d b (.mk (.tuple xs) pos) w →
        BodyExpr.ExitInterval stop i a x hint) →
      BodyLimits.Failure.visit j q k (.value x) = .ok () → lay c.st layDepth arg.ty = some τ →
      ∃ t, tr k .empty Γ { c with met := m } x = .ok ⟨τ,t⟩) :
    BodyExpr.Ready n .empty Γ c (.mk (.tuple xs) pos) σ := by
  apply BodyExpr.readyOfValue (by simp [Expr.k])
  cases depth with
  | zero => contradiction
  | succ depth =>
    have site := (BodyLimits.Failure.valueSite pass).1
    obtain ⟨enough,seen⟩ := tupleVisit (depth := depth) pass
    have budget : BodyLayout.valueBudget q n pos = n - BodyLimits.Failure.charge c pos - 1 := by
      unfold BodyLayout.valueBudget
      rw [same]
      rfl
    rw [budget] at enough seen
    obtain ⟨_,read,_,_,target⟩ :=
      DefinitionSites.root (c := c) sites run active same site layout
    obtain ⟨i,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
    cases i with
    | zero => have body := trace.body; rw [Check.exprBodyAt] at body; contradiction
    | succ i =>
      refine visitedValue (c := { c with met := outer }) (m := c.met) same pass read target ?_
      intro j m room _ skip
      change n - BodyLimits.Failure.charge c pos ≤ j at room
      obtain ⟨_,items,_⟩ := BodyExpr.tupleRun trace.body
      have terms : ItemTerms c Γ m i b xs (BodyExpr.tupleWants xs w)
          (n - BodyLimits.Failure.charge c pos - 1) := by
        intro u x hint k arg after τ atItem hit ty
        obtain ⟨flag,sub,cur,post⟩ := DefinitionSites.tuple sites run atItem hit
        have mem := elementMember atItem
        exact operand x mem (m := m) hit (flag.trans active) sub cur
          (Prod.mk.inj atItem.lexicalEq).1 post
          (fun later => atItem.exitInterval items (later.after rfl trace.body)) (seen atItem) ty
      have bare := tupleValue (c := c) (mark := m) skip run enough layout terms
      have atTy := (BodyExpr.readyOfValue (by simp [Expr.k]) bare).2
      obtain ⟨_,term⟩ := atTy
      exact valueFromTerm (by intro h; cases h) (by simp [Expr.k])
        (Fuel.atType (Nat.succ_le_succ room) term)
where
  elementMember {d b xs ws n a x t j} (pos : BodyExpr.Element d b xs ws n a x t j) : x ∈ xs := by
    induction pos with
    | here => exact List.mem_cons_self
    | later _ _ ih => exact .tail _ ih

theorem ProductDefinition.ready {z v w outer} (form : ProductDefinition e)
    (run : (Check.exprAt d e w).run b = .ok (v,z))
    (active : b.record = true) (sites : DefinitionSites q b z e)
    (same : q.toCx = scanCx { c with met := outer })
    (pass : BodyLimits.Failure.visit depth q n (.value e) = .ok ())
    (layout : lay c.st layDepth v.ty = some σ) :
    BodyExpr.Ready n .empty Γ c e σ := by
  induction form generalizing d n depth b z v w c Γ σ with
  | scalar leaf =>
    exact BodyExpr.readyOfValue (by cases leaf <;> simp [Expr.k])
      (leaf.value run active sites same pass layout)
  | conditional rest here later test yes tests blocks no it iy its ibs ino =>
    apply BodyExpr.readyOfValue (by simp [Expr.k])
    exact conditionalValue rest here later run active sites same pass layout
      (fun _ eq => LeafReady.rowTerms ⟨test,fun check flag sub seen ty =>
        it check flag sub eq seen ty⟩ eq)
      (fun _ => closedArm fun arg h {_ _} eq => ⟨yes arg h,fun check flag sub seen ty =>
        iy arg h check flag sub eq seen ty⟩)
      (fun r h {_ _ _} _ eq => LeafReady.rowTerms ⟨tests r h,fun check flag sub seen ty =>
        its r h check flag sub eq seen ty⟩ eq)
      (fun r h {_ _} _ => closedArm fun arg hit {_ _} eq => ⟨blocks r h arg hit,fun check flag sub seen ty =>
        ibs r h arg hit check flag sub eq seen ty⟩)
      (fun _ eq => LeafReady.rowTerms ⟨no,fun check flag sub seen ty =>
        ino check flag sub eq seen ty⟩ eq)
  | @block ss x pos _ names inputs form init ih =>
    apply BodyExpr.readyOfValue (by simp [Expr.k])
    refine inferredBlockValue names run active sites same pass layout ?_
    intro i raw mid a u y _ _ _ _ _
    apply closedNames (pos := pos)
    intro arg hit ctx Δ eq
    rcases hit with rfl | earlier
    · exact ⟨form,fun check flag part seen ty => ih check flag part eq seen ty⟩
    exact ⟨inputs arg earlier,fun check flag part seen ty =>
      init arg earlier check flag part eq seen ty⟩
  | @computed x pos ordinary unsuffixed form ih =>
    apply BodyExpr.readyOfValue (by simp [Expr.k])
    refine computedValue ordinary unsuffixed run active sites same pass layout ?_
    intro i m u arg k h child sub _ next ty
    have ready : LeafReady q { c with met := m } Γ i x :=
      ⟨form,fun check flag part seen ty' => ih check flag part same seen ty'⟩
    exact ready.term child active sub same next ty
  | @invert x pos form ih =>
    apply BodyExpr.readyOfValue (by simp [Expr.k])
    refine invertValue run active sites same pass layout ?_
    intro i m u arg k h child sub _ next ty
    have ready : LeafReady q { c with met := m } Γ i x :=
      ⟨form,fun check flag part seen ty => ih check flag part same seen ty⟩
    exact ready.term child active sub same next ty
  | empty h => exact emptyReady h run active sites same pass layout
  | interval lower upper il ir =>
    exact BodyExpr.readyOfValue (by simp [Expr.k])
      (intervalValue (fun eq => ⟨lower,fun check flag sub seen ty => il check flag sub eq seen ty⟩)
        (fun eq => ⟨upper,fun check flag sub seen ty => ir check flag sub eq seen ty⟩)
        run active sites same pass layout)
  | @logical op l r pos kind single lf rf il ir =>
    apply BodyExpr.readyOfValue (by simp [Expr.k])
    cases depth with
    | zero => contradiction
    | succ depth =>
      obtain ⟨room,left,right⟩ := Binary.operands (i := depth) (.inl kind) pass
      obtain ⟨site,_⟩ := BodyLimits.Failure.valueSite pass
      obtain ⟨_,read,_,_,target⟩ :=
        DefinitionSites.root (c := c) sites run active same site layout
      obtain ⟨i,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
      have body := trace.body
      cases i with
      | zero => rw [Check.exprBodyAt] at body; contradiction
      | succ i =>
        obtain ⟨ty,_,_,_,_,_,lhs,rhs,ls,flag,rs⟩ :=
          DefinitionSites.logical kind single sites run body
        have intrinsic := trace.intrinsicLayout.trans layout
        rw [ty] at intrinsic
        cases intrinsic
        obtain ⟨_,_,_,_,x⟩ := BodyExpr.traceExpr lhs
        obtain ⟨_,_,_,_,y⟩ := BodyExpr.traceExpr rhs
        refine visitedValue (c := { c with met := outer }) (m := c.met) same pass read target ?_
        intro j m enough _ skip
        let a := { c with met := m }
        have cost : n - BodyLimits.Failure.charge q pos - 2 ≤ j-2 := by
          rw [same]
          exact Nat.sub_le_sub_right enough 2
        generalize n - BodyLimits.Failure.charge q pos - 2 = budget at left right room cost
        cases budget with
        | zero => contradiction
        | succ k =>
          obtain ⟨_,lt⟩ := lf.atExpected (c := a) (Γ := Γ) lhs active ls same left x.boolLayout
            (fun seen => il lhs active ls same seen x.boolLayout)
          obtain ⟨_,rt⟩ := rf.atExpected (c := a) (Γ := Γ) rhs (flag.trans active) rs same right y.boolLayout
            (fun seen => ir rhs (flag.trans active) rs same seen y.boolLayout)
          exact Binary.wrap (c := a) skip (Nat.lt_of_lt_of_le room cost)
            (Binary.logicTerms kind (Fuel.atType cost lt) (Fuel.atType cost rt))
  | @chain op l r pos kind repeated leaves rf il ir =>
    apply BodyExpr.readyOfValue (by simp [Expr.k])
    cases depth with
    | zero => contradiction
    | succ depth =>
      have both : Binary.Both op := kind.elim (fun h => .inl (h.imp_right Or.inl)) (fun h => .inr (.inr h))
      obtain ⟨room,left,right⟩ := Binary.operands (i := depth) both pass
      obtain ⟨site,_⟩ := BodyLimits.Failure.valueSite pass
      obtain ⟨_,read,_,_,target⟩ :=
        DefinitionSites.root (c := c) sites run active same site layout
      obtain ⟨i,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
      have body := trace.body
      cases i with
      | zero => rw [Check.exprBodyAt] at body; contradiction
      | succ i =>
        have intrinsic := trace.intrinsicLayout.trans layout
        have data : ∃ j t, i = j+1 ∧ Binary.Kind op t ∧ lay c.st layDepth t = some σ ∧
            Binary.Chain op j t b (j+4) (.mk (.binary op l r) pos) mid := by
          rcases kind with logic | arith
          · have logical : BodyExpr.Logical op := logic.imp_right Or.inl
            obtain ⟨j,eq,ty,tree⟩ := BodyExpr.logicRun logical body
            rw [ty] at intrinsic
            exact ⟨j,_,eq,.inl ⟨logical,rfl⟩,intrinsic,Binary.logicalChain tree⟩
          obtain ⟨t,ty,⟨single,_⟩ | ⟨_,j,eq,tree⟩⟩ := BodyExpr.arithmeticRun arith body
          · exact (single repeated).elim
          have fixed : BodyExpr.scalar t = some t := by
            generalize raw.ty = u at ty
            cases u <;> cases ty <;> rfl
          rw [BodyExpr.scalarLayout ty] at intrinsic
          exact ⟨j,t,eq,.inr ⟨arith,fixed⟩,intrinsic,Binary.arithmeticChain arith tree⟩
        obtain ⟨_,_,_,mode,ly,tree⟩ := data
        obtain ⟨_,prior,last⟩ := DefinitionSites.chain sites run body active tree
        refine visitedValue (c := { c with met := outer }) (m := c.met) same pass read target ?_
        intro j m enough _ skip
        let a := { c with met := m }
        have cost : n - BodyLimits.Failure.charge q pos - 2 ≤ j-2 := by
          rw [same]
          exact Nat.sub_le_sub_right enough 2
        obtain ⟨rl,_,lt⟩ := prior.term (c := a) (Γ := Γ) mode same left ly
          (fun x leaf => ⟨leaves x leaf,fun check flag sub seen ty => il x leaf check flag sub same seen ty⟩)
        obtain ⟨rr,_,rt⟩ := last.term (c := a) (Γ := Γ) same right ly
          ⟨rf,fun check flag sub seen ty => ir check flag sub same seen ty⟩
        exact Binary.wrap (c := a) skip (Nat.lt_of_lt_of_le room cost)
          (combineChain mode ly ⟨rl,_,Fuel.atType cost lt⟩ ⟨rr,_,Fuel.atType cost rt⟩)
  | membership ordinary probe domain ip ir =>
    apply BodyExpr.readyOfValue (by simp [Expr.k])
    refine membershipValue run active sites same pass layout ?_
    intro a i mid j k exit probes eq left right
    have child x h {u} : LeafReady q a Γ u x :=
      ⟨domain x h,fun check flag sub seen ty => ir x h check flag sub eq seen ty⟩
    exact setTerms ordinary sites exit active probes eq left right
      ⟨probe,fun check flag sub seen ty => ip check flag sub eq seen ty⟩
      (child _ (.inl rfl)) (fun shape x mem => child x (.inr ⟨_,shape,mem⟩))
  | memberRange probe low high ip il ih =>
    apply BodyExpr.readyOfValue (by simp [Expr.k])
    refine membershipValue run active sites same pass layout ?_
    intro a i mid j k exit probes eq left right
    exact rangeTerms sites exit active probes eq left right
      ⟨probe,fun check flag sub seen ty => ip check flag sub eq seen ty⟩
      ⟨low,fun check flag sub seen ty => il check flag sub eq seen ty⟩
      ⟨high,fun check flag sub seen ty => ih check flag sub eq seen ty⟩
  | typed kind lf rf il ir =>
    exact BodyExpr.readyOfValue (by simp [Expr.k])
      (typedValue kind run active sites same pass layout
        (fun x leaf {_ _ _} eq => ⟨lf x leaf,fun check flag sub seen ty => il x leaf check flag sub eq seen ty⟩)
        (fun eq => ⟨rf,fun check flag sub seen ty => ir check flag sub eq seen ty⟩))
  | comparison kind lf rf il ir =>
    exact BodyExpr.readyOfValue (by simp [Expr.k])
      (comparisonValue kind run active sites same pass layout
        (fun eq => ⟨lf,fun check flag sub seen ty => il check flag sub eq seen ty⟩)
        (fun eq => ⟨rf,fun check flag sub seen ty => ir check flag sub eq seen ty⟩))
  | @paired op l r pos kind leftForm rightForm il ir =>
    apply BodyExpr.readyOfValue (by simp [Expr.k])
    cases depth with
    | zero => contradiction
    | succ depth =>
      have both : Binary.Both op := kind.elim (fun cmp => .inr (.inl cmp)) (fun ar => .inr (.inr ar.1))
      obtain ⟨room,left,right⟩ := Binary.operands (i := depth) both pass
      obtain ⟨site,_⟩ := BodyLimits.Failure.valueSite pass
      obtain ⟨_,read,_,_,target⟩ :=
        DefinitionSites.root (c := c) sites run active same site layout
      obtain ⟨i,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
      have body := trace.body
      cases i with
      | zero => rw [Check.exprBodyAt] at body; contradiction
      | succ i =>
        obtain ⟨_,t,_,result,lhs,rhs⟩ := DefinitionSites.paired kind sites run body active
        have source : ∃ u, BodyExpr.scalar u = some t := by
          obtain ⟨_,_,_,_,_,_,_,ty⟩ := lhs
          exact ⟨_,ty⟩
        refine visitedValue (c := { c with met := outer }) (m := c.met) same pass read target ?_
        intro j m enough _ skip
        let a := { c with met := m }
        have cost : n - BodyLimits.Failure.charge q pos - 2 ≤ j-2 := by
          rw [same]
          exact Nat.sub_le_sub_right enough 2
        obtain ⟨σ,ly,rl,_,lt⟩ := lhs.term (c := a) (Γ := Γ) leftForm same left
          (fun h recOn sub seen ty => il h recOn sub same seen ty)
        obtain ⟨τ,ly',rr,_,rt⟩ := rhs.term (c := a) (Γ := Γ) rightForm same right
          (fun h recOn sub seen ty => ir h recOn sub same seen ty)
        cases Option.some.inj (ly.symm.trans ly')
        obtain ⟨_,num⟩ := source
        exact Binary.wrap (c := a) skip (Nat.lt_of_lt_of_le room cost)
          (Binary.numericTerms num result ly (trace.intrinsicLayout.trans layout)
            (.inl rl) rr (Fuel.atType cost lt) (Fuel.atType cost rt))
  | @index x key pos _ keyForm ix ik =>
    apply BodyExpr.readyOfValue (by simp [Expr.k])
    cases depth with
    | zero => contradiction
    | succ depth =>
      obtain ⟨site,paid⟩ := BodyLimits.Failure.valueSite pass
      have left : BodyLimits.Failure.visit depth q (BodyLayout.valueBudget q n pos) (.value x) = .ok () :=
        BodyLayout.ValueOperands.Edge.passes (d := depth)
          (child := .job q (BodyLayout.valueBudget q n pos) (.value x))
          .index (.left (atType := false)) pass
      have right : expected depth q (BodyLayout.valueBudget q n pos) key = .ok () :=
        BodyLayout.ValueOperands.Edge.passes (d := depth) .index (.right (atType := false)) pass
      have baseSite : BodyLimits.site q.toCx x.sp = .ok () := by
        cases depth with
        | zero => contradiction
        | succ i => exact (BodyLimits.Failure.valueSite (d := i) left).1
      obtain ⟨_,read,_,_,target⟩ :=
        DefinitionSites.root (c := c) sites run active same site layout
      obtain ⟨i,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
      have body := trace.body
      cases i with
      | zero => rw [Check.exprBodyAt] at body; contradiction
      | succ i =>
        obtain ⟨base,u,k,arg,child,dom,check⟩ := BodyExpr.indexRun body
        obtain ⟨xs,flag,ks⟩ := DefinitionSites.pair sites run body .index
          (BodyLayout.Operand.interval child Index.Good.none) check
        have slot := (xs.checked (.here child)).1
        rw [same] at slot baseSite paid
        change BodyLimits.Failure.charge c pos < n at paid
        let caller := { c with met := outer }
        refine visitedValue (c := caller) (m := c.met) same pass read target ?_
        intro j m room _ skip
        change n - BodyLimits.Failure.charge c pos ≤ j at room
        let a := { c with met := m }
        have bare : ∃ r, tr (BodyLayout.valueBudget q n pos + 1) .empty Γ a
            (.mk (.index x key) pos) = .ok ⟨σ,r⟩ := by
          refine checkedIndex (c := caller) (mark := m) skip child dom check active slot baseSite
            (trace.intrinsicLayout.trans layout) ?_ ?_
          · intro ρ ly
            exact (ix (c := a) (Γ := Γ) child active xs same left ly).1
          · intro κ ly
            cases h : BodyLayout.valueBudget q n pos with
            | zero =>
              rw [h] at right
              obtain ⟨_,err⟩ := BodyLimits.Failure.expectedZero (d := depth) (c := q) (e := key)
              rw [err] at right
              contradiction
            | succ l =>
              rw [h] at right
              exact keyForm.atExpected (c := a) (Γ := Γ) check (flag.trans active) ks same right ly
                (fun seen => ik check (flag.trans active) ks same seen ly)
        have le : BodyLayout.valueBudget q n pos + 1 ≤ j := by
          unfold BodyLayout.valueBudget
          rw [same]
          change n - BodyLimits.Failure.charge c pos - 1 + 1 ≤ j
          omega
        obtain ⟨_,term⟩ := (BodyExpr.readyOfValue (by simp [Expr.k]) bare).2
        exact valueFromTerm (by intro h; cases h) (by simp [Expr.k])
          (Fuel.atType (Nat.succ_le_succ le) term)
  | @component x j js pos baseForm ih =>
    refine projectReady run active sites same pass layout ?_
    intro ρ i m mid base k h child sub _ seen ly
    have ready : LeafReady q { c with met := m } Γ i x :=
      ⟨baseForm,fun check flag part ok ty => ih check flag part same ok ty⟩
    exact ready.term child active sub same seen ly
  | @map xs pos children ih =>
    cases depth with
    | zero => contradiction
    | succ depth =>
      obtain ⟨i,_,_,rfl,trace⟩ := BodyExpr.traceExpr run
      cases i with
      | zero => have body := trace.body; rw [Check.exprBodyAt] at body; contradiction
      | succ i =>
        refine mapReady run active sites same pass layout ?_
        intro x a t arg u k τ env cx mem hit flag sub eq scan ty
        refine (children x mem).atExpected hit flag sub eq scan ty ?_
        intro seen
        exact ih x mem hit flag sub eq seen ty
  | @values seq x xs pos children ih =>
    cases depth with
    | zero => contradiction
    | succ depth =>
      have site := (BodyLimits.Failure.valueSite pass).1
      obtain ⟨_,_,_,numeric,target⟩ :=
        DefinitionSites.root (c := c) sites run active same site layout
      obtain ⟨i,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
      have checked := trace.body
      have intrinsic := trace.intrinsicLayout.trans layout
      cases i with
      | zero => rw [Check.exprBodyAt] at checked; contradiction
      | succ i =>
        have child {y a t arg u k m j τ} (mem : y ∈ x::xs)
            (hit : (Check.exprAt j y t).run a = .ok (arg,u)) (flag : a.record = true)
            (sub : DefinitionSites q a u y) (scan : expected depth q (k+1) y = .ok ())
            (ty : lay c.st layDepth arg.ty = some τ) :
            ∃ r, trAt (k+1) .empty Γ { c with met := m } τ y = .ok r := by
          refine (children y mem).atExpected hit flag sub same scan ty ?_
          intro seen
          exact ih y mem hit flag sub same seen ty
        cases seq with
        | false =>
          obtain ⟨_,_,rfl,ty,schedule⟩ := BodyExpr.setRun checked
          rw [ty] at intrinsic
          obtain ⟨_,shape,elem⟩ := BodyExpr.setLayout intrinsic
          exact collectionReady (seq := false) (c := c) ⟨_,.inl run⟩ checked schedule
            active sites same pass numeric target shape elem child
        | true =>
          obtain ⟨_,_,rfl,ty,schedule⟩ := BodyExpr.seqRun checked
          rw [ty] at intrinsic
          obtain ⟨_,shape,elem⟩ := BodyExpr.seqLayout intrinsic
          exact collectionReady (seq := true) (c := c) ⟨_,.inl run⟩ checked schedule
            active sites same pass numeric target shape elem child
  | @tuple xs pos children ih =>
    refine tupleReady run active sites same pass layout ?_
    intro x mem i a u hint arg m j k τ hit flag sub _ _ _ _ seen ty
    exact (ih x mem (c := { c with met := m }) hit flag sub same seen ty).1

theorem ProductDefinition.term {z v w outer} (form : ProductDefinition e)
    (run : (Check.exprAt d e w).run b = .ok (v,z))
    (active : b.record = true) (sites : DefinitionSites q b z e)
    (same : q.toCx = scanCx { c with met := outer })
    (pass : expected depth q (n+1) e = .ok ())
    (layout : lay c.st layDepth v.ty = some σ) :
    ∃ a, trAt (n+1) .empty Γ c σ e = .ok a := by
  exact form.atExpected run active sites same pass layout
    (fun seen => form.ready run active sites same seen layout)

section
open BodyLayout BodyLayout.ConstantRows BodyLayout.PathVisit
variable {g model} {h : History g model st} {phase : Phases h} {key item}
  {rs : BodyLimits.RequestRoots st}

/-- Listed owners are allocated when the assignment starts. Later
declaration work preserves the allocated rows used by this path. -/
theorem definitionGlobals (v : Visit st phase.declared key item e) :
    BodyExpr.GlobalCtors (entering v.before item) st := by
  have tables := (((Pass.step checkDepth).exprAt _ _).tables v.run).trans v.later.toTables
  have indexed := v.indices.1
  refine ⟨tables.globals.symm,?_⟩
  intro id listed
  suffices bound : id < (entering v.before item).types.size from ⟨bound,tables.rows id bound⟩
  rcases listed with ⟨name,hit⟩ | ⟨name,cs,i,hit,mem⟩
  · rw [tables.names] at hit
    exact indexed.names name _ hit
  · rw [tables.globals] at hit
    exact indexed.ctors name _ hit _ mem

/-- A terminal name belongs to the assignment's ordinary run. Carry
its exact payload through the inner and expected-value continuations. -/
theorem definitionTerminal {u a z : St} {r : Check.Res} {raw}
    (v : Visit st phase.declared key item e)
    (selected : BodyLimits.roots st = .ok rs) (state : q.st = st)
    (unit : q.unit = item.valueUnit)
    (trace : BodyExpr.Trace d (entering v.before item) e (some (v.before.constTys.get! key))
      raw z v.result v.after)
    (note : (Check.noteRes s r).run u = .ok ((),a))
    (rest : Pass.Progress true a z) (same : owner z = owner a)
    (clean : BodyLimits.Failure.resolutionClash q s = false) :
    q.resAtRec q.unit s = some r := by
  obtain ⟨_,inner,last,run⟩ := trace.continuation
  obtain ⟨_,_,body,post⟩ := expressionInterval run
  rw [trace.body] at body
  cases body
  have pre := ((Pass.step d).exprBodyAt _ _).progress (b := true) trace.body
  have wrote := (Pass.Safe.noteRes _ _).progress (b := true) note
  have start := ((Pass.step checkDepth).exprAt _ _).progress (b := true) v.run
  have active := wrote.record.symm.trans (rest.record.symm.trans (pre.record.trans (start.record.symm.trans v.active)))
  have cur : u.cur = q.unit := wrote.cur.symm.trans (rest.cur.symm.trans (pre.cur.trans unit.symm))
  have mode := (expectedOwner last).trans ((innerOwner trace.body inner).trans (same.trans (resOwner note)))
  have ordinary := v.ordinary (BodyLimits.roots_spanInjective selected) key
  have off : (u.inMono || u.synthetic) = false := by
    rw [← (Prod.mk.inj mode).2,ordinary.instance_,ordinary.synthetic]; rfl
  have write := Pass.ResFrame.ordinary note active off
  have free := (declaredNames phase selected state).earlier
    ((rest.during.trans post).resolutions.trans (v.toDeclared (.here v.run)))
  apply PathVisit.selected (c := q) (a := u) _ _ clean
  · rw [off,← cur,state]
    exact write.later (rest.during.trans (post.trans v.later)).resolutions
  · intro _
    rw [← cur]
    exact free.atWrite write

/-- A name written by a constant has an ordinary recording interval
to the final state, with no specialized entry at that address. -/
structure ConstantExit (q : ScanCx) (z : St) : Prop where
  later : Pass.During z q.st
  free : NoOverlap q z

theorem ConstantExit.assignment (v : Visit st phase.declared key item e)
    (selected : BodyLimits.roots st = .ok rs) (state : q.st = st) :
    ConstantExit q v.after :=
  ⟨by rw [state]; exact v.later,
    (declaredNames phase selected state).earlier (v.toDeclared (.here v.run))⟩

theorem ConstantExit.before {z} (endAt : ConstantExit q z) (suffix : Pass.During b z) :
    ConstantExit q b :=
  ⟨suffix.trans endAt.later,endAt.free.earlier suffix.resolutions⟩

/-- Drop the scope exit and expression wrappers to reach the end
of the checked loop, retaining the original input and output states. -/
theorem ConstantExit.block {ss tail pos w arg y mid z stop}
    (endAt : ConstantExit q z)
    (run : (Check.exprAt (d+4) (.mk (.block (.mk ss tail pos)) s) w).run b = .ok (arg,z))
    (body : (Check.exprBodyAt (d+2) (.mk (.block (.mk ss tail pos)) s) w).run b = .ok (y,mid))
    (leave : Check.leave.run stop = .ok ((),mid)) : ConstantExit q stop := by
  obtain ⟨_,_,actual,post⟩ := expressionInterval run
  rw [body] at actual
  cases actual
  exact endAt.before (((Pass.Safe.leave.progress (b := true) leave).during).trans post)

/-- A local path writes its resolution in the assignment's ordinary
table, even when the caller reading the constant has a specialization.
The exit interval includes any enclosing operands and later bindings. -/
theorem inferredLocalRead {hint stop a arg y}
    (interval : BodyExpr.ExitInterval stop d b (.mk (.path p) s) hint)
    (active : b.record = true) (home : b.cur = q.unit)
    (exitAt : ConstantExit q stop)
    (run : (Check.exprAt d (.mk (.path p) s) hint).run b = .ok (arg,y))
    (input : DefinitionSites q b y (.mk (.path p) s))
    (seg : p.segments = [a]) {t info}
    (visible : (b.body.scopes.findSome? fun sc => sc.lookup a.text) = some (t,info))
    (clean : BodyLimits.Failure.resolutionClash q p.span = false) :
    q.resAtRec q.unit p.span = some (.local_ a.text) ∧
      lay q.st layDepth arg.ty = lay q.st layDepth t := by
  obtain ⟨i,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
  have body := trace.body
  have rest := interval.after rfl body
  have off := (input.saved (.inside (.here run))).1
  obtain ⟨_,inner,last,_⟩ := trace.continuation
  have mode := (expectedOwner last).trans (innerOwner body inner)
  cases i with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ i =>
    rw [Check.exprBodyAt.eq_def] at body
    dsimp only [Expr.k] at body
    obtain ⟨ty,note⟩ := BodyRecords.localPathRun seg visible body
    have plain : (b.inMono || b.synthetic) = false :=
      (Prod.mk.inj (mode.trans (resOwner note))).2.symm.trans off
    have write := Pass.ResFrame.ordinary note active plain
    constructor
    · apply PathVisit.selected (c := q) (a := b) _ _ clean
      · rw [plain,← home]
        exact write.later (rest.trans exitAt.later).resolutions
      · intro _
        rw [← home]
        exact (exitAt.free.earlier rest.resolutions).atWrite write
    rw [← ty]
    exact trace.intrinsicLayout.symm

open BodyLimits.Failure in
/-- Translate a read at its actual suffix, using the most recent
binding in that prefix and the assignment's own resolution table. -/
theorem inferredLocalTerm {hint stop a arg y names outer cx}
    (interval : BodyExpr.ExitInterval stop d b (.mk (.path p) s) hint)
    (active : b.record = true) (home : b.cur = q.unit)
    (exitAt : ConstantExit q stop)
    (run : (Check.exprAt d (.mk (.path p) s) hint).run b = .ok (arg,y))
    (input : DefinitionSites q b y (.mk (.path p) s))
    (seg : p.segments = [a]) (locals : LocalBindings names b Γ cx) (mem : a.text ∈ names)
    (same : q.toCx = scanCx { cx with met := outer })
    (pass : visit depth q n (.value (.mk (.path p) s)) = .ok ())
    (layout : lay cx.st layDepth arg.ty = some σ) :
    ∃ t, tr n .empty Γ cx (.mk (.path p) s) = .ok ⟨σ,t⟩ := by
  cases depth with
  | zero => contradiction
  | succ i =>
    obtain ⟨_,_,τ,visible,decl,found,bound⟩ := locals a.text mem
    obtain ⟨room,clean⟩ := visited .plain pass
    obtain ⟨hit,eq⟩ := inferredLocalRead interval active home exitAt run input seg visible clean
    rw [same] at room hit eq
    change cx.resAtRec cx.unit p.span = some (.local_ a.text) at hit
    change lay cx.st layDepth arg.ty = lay cx.st layDepth _ at eq
    rw [layout,decl] at eq
    cases eq
    obtain ⟨_,read,_,_,target⟩ :=
      input.root run active same (valueSite pass).1 layout
    refine visitedValue (c := { cx with met := outer }) (m := cx.met) same pass read target ?_
    intro j inner enough _ skip
    change 1 < n - charge cx s at room
    change n - charge cx s ≤ j at enough
    change ∃ t, tr j .empty Γ { cx with met := inner } (.mk (.path p) s) = .ok ⟨σ,t⟩
    have res : ({ cx with met := inner } : Cx).res p.span = .ok (.local_ a.text) := by
      change cx.res p.span = _
      rw [Cx.res,hit]; rfl
    rw [show j = j-2+1+1 by omega,
      unwrapped (c := cx) (s := s) (mark := inner) .simple skip,trPath,res]
    simp only [Bind.bind,Except.bind,found]
    exact BodyLayout.Reads.variable bound

/-- A local path under unary operators and projections reads the same prefix.
No integer or bit-vector literal shortcut can consume this operand. -/
inductive LocalUse (names : List String) : SExpr → Prop where
  | read {a : Ident} {path pos} : a.text ∈ names →
      LocalUse names (.mk (.path ⟨[a],path⟩) pos)
  | unary {op x pos} : LocalUse names x → LocalUse names (.mk (.unary op x) pos)
  | component {x j js pos} : LocalUse names x → LocalUse names (.mk (.component x j js) pos)
  | tuple {xs pos} : (∀ x ∈ xs, ¬ ProductDefinition x → LocalUse names x) →
      LocalUse names (.mk (.tuple xs) pos)

private theorem LocalUse.regular {names} (use : LocalUse names e) :
    BodyLimits.Failure.immediate q e = false := by
  cases use with
  | read | component | tuple =>
    simp only [BodyLimits.Failure.immediate,Expr.k]
    split <;> first | rfl | (rename_i bad; exact nomatch bad)
  | @unary op x pos child =>
    cases op with
    | neg => exact minusRegular (by cases child <;> simp [Expr.k])
    | not =>
      simp only [BodyLimits.Failure.immediate,Expr.k]
      split <;> first | rfl | (rename_i bad; exact nomatch bad)

open BodyLimits.Failure in
private theorem LocalUse.child {names stop parent w x}
    (form : LocalUse names x) (interval : BodyExpr.ExitInterval stop d b parent w)
    (ih : ∀ {i m u arg k h}, BodyExpr.ExitInterval stop i b x none →
      (Check.exprAt i x none).run b = .ok (arg,u) → DefinitionSites q b u x →
      visit h q k (.value x) = .ok () → lay c.st layDepth arg.ty = some σ →
      ∃ t, tr k .empty Γ { c with met := m } x = .ok ⟨σ,t⟩) :
    SingleChild q c Γ d b w parent x σ := by
  intro i m y v k h check sub after scan ty
  cases k with
  | zero => exact (Nat.lt_irrefl _ (Binary.expectedRoom scan)).elim
  | succ k =>
    rw [expectedSucc,form.regular] at scan
    exact (BodyExpr.readyOfValue (by cases form <;> simp [Expr.k])
      (ih (m := m) (.ofFull check (after interval)) check sub scan ty)).2

open BodyLimits.Failure in
theorem LocalUse.value {names stop w outer arg u} (use : LocalUse names e)
    (interval : BodyExpr.ExitInterval stop d b e w)
    (active : b.record = true) (unit : b.cur = q.unit) (exitAt : ConstantExit q stop)
    (run : (Check.exprAt d e w).run b = .ok (arg,u))
    (sites : DefinitionSites q b u e) (locals : LocalBindings names b Γ c)
    (same : q.toCx = scanCx { c with met := outer })
    (pass : visit depth q n (.value e) = .ok ())
    (layout : lay c.st layDepth arg.ty = some σ) :
    ∃ t, tr n .empty Γ c e = .ok ⟨σ,t⟩ := by
  induction use generalizing b d w arg u c depth n σ with
  | tuple children ih =>
    refine (tupleReady run active sites same pass layout ?_).1
    intro x mem i a y hint v m j k τ hit flag sub cur body _ after seen ty
    have kept : LocalBindings names a Γ { c with met := m } := by
      intro key bound
      unfold BodyBindings.visible
      rw [body]
      exact locals key bound
    by_cases closed : ProductDefinition x
    · exact (closed.ready (c := { c with met := m }) hit flag sub same seen ty).1
    exact ih x mem closed (c := { c with met := m }) (after interval) flag (cur.trans unit)
      hit sub kept same seen ty
  | read mem =>
    exact inferredLocalTerm interval active unit exitAt run sites rfl locals mem same pass layout
  | component base ih =>
    refine (projectReady run active sites same pass layout ?_).1
    intro ρ
    exact base.child interval fun {i m _ _ _ _} post check sub scan ty =>
      ih (c := { c with met := m }) post active unit check sub locals same scan ty
  | @unary op x pos child ih =>
    have operand (τ : Ty) : SingleChild q c Γ d b w (.mk (.unary op x) pos) x τ :=
      child.child interval fun {i m _ _ _ _} post check sub scan ty =>
        ih (c := { c with met := m }) post active unit check sub locals same scan ty
    cases op with
    | not => exact invertValue run active sites same pass layout (operand .bool)
    | neg =>
      exact computedValue (by cases child <;> simp [Expr.k])
        (by cases child <;> simp [Expr.k]) run active sites same pass layout (operand σ)

/-- A local operand may read only an earlier binding. Closed operands
continue to use the ordinary recursive constant proof. -/
def ScopedInputs (ss : List SStmt) (tail : SExpr) : Prop :=
  ∀ {names x}, PrefixInput tail [] ss names x →
    ProductDefinition x ∨ LocalUse names x

theorem scopedNames {ss tail w v stop outer}
    (forms : ScopedInputs ss tail)
    (loop : (values d w ss tail).run b = .ok (v,stop))
    (unit : b.cur = q.unit) (exitAt : ConstantExit q stop) :
    NameTerms q d b w ss tail outer := by
  intro base n cx start arg hint k ns y u Δ i τ atArg reached same run active sites locals pass layout
  rcases forms reached with closed | use
  · exact (closed.ready run active sites same pass layout).1
  exact use.value (atArg.exitInterval loop (.refl _)) active
    (atArg.progress.cur.trans unit) exitAt run sites locals same pass layout

theorem scopedArm {parent finish arm outer}
    (forms : ScopedInputs (rowStatements arm) (Conditions.tail arm))
    (unit : parent.cur = q.unit) (endAt : ConstantExit q finish) :
    ArmTerms q d parent finish arm outer := by
  intro a u w y loop _ cur post
  exact scopedNames forms loop (cur.trans unit) (endAt.before post)

/-- The local operand case is indexed by the binders preceding it.
Free names remain outside this case and use the ordinary path work. -/
inductive ScopedDefinition : SExpr → Prop where
  | block {ss tail pos s} : InferredNames ss → ScopedInputs ss tail →
      ScopedDefinition (.mk (.block (.mk ss tail pos)) s)
  | conditional {test yes no : SExpr} {ss pos s rows spans last} :
      BodyExpr.IfChain no rows spans last →
      InferredNames ss →
      (∀ r ∈ rows.toList, InferredNames (rowStatements r.2)) →
      ScopedDefinition test → ScopedInputs ss yes →
      (∀ r ∈ rows.toList, ScopedDefinition r.1) →
      (∀ r ∈ rows.toList, ScopedInputs (rowStatements r.2) (Conditions.tail r.2)) →
      ScopedDefinition (BodyExpr.ifElse last) →
      ScopedDefinition (.mk (.if_ test (.mk ss yes pos) (some no)) s)
  | closed {x} : ProductDefinition x → ScopedDefinition x
  | tuple {xs pos} : (∀ x ∈ xs, ScopedDefinition x) → ScopedDefinition (.mk (.tuple xs) pos)
  | component {x j js pos} : ScopedDefinition x → ScopedDefinition (.mk (.component x j js) pos)

private theorem ScopedDefinition.atExpected {z v w outer} (form : ScopedDefinition e)
    (run : (Check.exprAt d e w).run b = .ok (v,z))
    (active : b.record = true) (sites : DefinitionSites q b z e)
    (same : q.toCx = scanCx { c with met := outer })
    (pass : expected depth q (n+1) e = .ok ())
    (layout : lay c.st layDepth v.ty = some σ)
    (ready : BodyLimits.Failure.visit depth q n (.value e) = .ok () →
      BodyExpr.Ready n .empty Γ c e σ) :
    ∃ a, trAt (n+1) .empty Γ c σ e = .ok a := by
  by_cases closed : ProductDefinition e
  · exact closed.term run active sites same pass layout
  have regular : BodyLimits.Failure.immediate q e = false := by
    cases form with
    | closed => contradiction
    | block => exact Conditional.indirect .block
    | conditional => exact Conditional.indirect .branch
    | tuple | component =>
      simp only [BodyLimits.Failure.immediate,Expr.k]
      split <;> first | rfl | (rename_i bad; exact nomatch bad)
  rw [BodyLimits.Failure.expectedSucc,regular] at pass
  exact (ready pass).2

theorem ScopedDefinition.rowTerms {parent finish : St} {outer} (form : ScopedDefinition e)
    (unit : parent.cur = q.unit) (endAt : ConstantExit q finish)
    (same : q.toCx = scanCx { c with met := outer })
    (child : ∀ {b z v w i k}, (Check.exprAt d e w).run b = .ok (v,z) →
      b.record = true → DefinitionSites q b z e → b.cur = q.unit → ConstantExit q z →
      BodyLimits.Failure.visit i q k (.value e) = .ok () →
      lay c.st layDepth v.ty = some σ → BodyExpr.Ready k .empty Γ c e σ) :
    RowTerms q c Γ d parent finish e σ := by
  rintro ⟨_,_,_,_,run,active,sites,cur,post,layout⟩
  constructor
  · intro i k pass
    cases k with
    | zero => exact (Nat.lt_irrefl _ (Binary.expectedRoom pass)).elim
    | succ k =>
      exact form.atExpected run active sites same pass layout
        (fun seen => child run active sites (cur.trans unit) (endAt.before post) seen layout)
  · intro i k pass
    exact (child run active sites (cur.trans unit) (endAt.before post) pass layout).1

theorem ScopedDefinition.ready {z v w outer} (form : ScopedDefinition e)
    (run : (Check.exprAt d e w).run b = .ok (v,z))
    (active : b.record = true) (sites : DefinitionSites q b z e)
    (unit : b.cur = q.unit) (endAt : ConstantExit q z)
    (same : q.toCx = scanCx { c with met := outer })
    (pass : BodyLimits.Failure.visit depth q n (.value e) = .ok ())
    (layout : lay c.st layDepth v.ty = some σ) :
    BodyExpr.Ready n .empty Γ c e σ := by
  induction form generalizing d n depth b z v w c Γ σ with
  | closed closed => exact closed.ready run active sites same pass layout
  | component base ih =>
    refine projectReady run active sites same pass layout ?_
    intro ρ i m mid arg k h child sub after seen ly
    have post := after (BodyExpr.ExitInterval.ofFull run (.refl _))
    cases k with
    | zero => exact (Nat.lt_irrefl _ (Binary.expectedRoom seen)).elim
    | succ k =>
      exact base.atExpected (c := { c with met := m }) child active sub same seen ly
        (fun ok => ih child active sub unit (endAt.before post) same ok ly)
  | tuple children ih =>
    refine tupleReady run active sites same pass layout ?_
    intro x mem i a u hint arg m j k τ hit flag sub cur _ post _ seen ty
    exact (ih x mem (c := { c with met := m }) hit flag sub (cur.trans unit)
      (endAt.before post) same seen ty).1
  | block names forms =>
    apply BodyExpr.readyOfValue (by simp [Expr.k])
    refine inferredBlockValue names run active sites same pass layout ?_
    intro i raw mid a u y eq body enter loop leave
    subst d
    exact scopedNames forms loop (by cases enter; exact unit)
      (endAt.block run body leave)
  | @conditional _ x _ ss pos _ _ _ _ rest here later test yes tests blocks no it its ino =>
    apply BodyExpr.readyOfValue (by simp [Expr.k])
    exact conditionalValue rest here later run active sites same pass layout
      (fun post eq => test.rowTerms unit (endAt.before post) eq
        (fun hit flag sub cur exit seen ty => it hit flag sub cur exit eq seen ty))
      (fun post => scopedArm (arm := .mk ss x pos) yes unit (endAt.before post))
      (fun r h {_ _ _} post eq => (tests r h).rowTerms unit (endAt.before post) eq
        (fun hit flag sub cur exit seen ty => its r h hit flag sub cur exit eq seen ty))
      (fun r h {_ _} post => scopedArm (blocks r h) unit (endAt.before post))
      (fun post eq => no.rowTerms unit (endAt.before post) eq
        (fun hit flag sub cur exit seen ty => ino hit flag sub cur exit eq seen ty))

theorem ScopedDefinition.term {z v w outer} (form : ScopedDefinition e)
    (run : (Check.exprAt d e w).run b = .ok (v,z))
    (active : b.record = true) (sites : DefinitionSites q b z e)
    (unit : b.cur = q.unit) (endAt : ConstantExit q z)
    (same : q.toCx = scanCx { c with met := outer })
    (pass : expected depth q (n+1) e = .ok ())
    (layout : lay c.st layDepth v.ty = some σ) :
    ∃ a, trAt (n+1) .empty Γ c σ e = .ok a := by
  exact form.atExpected run active sites same pass layout
    (fun seen => form.ready run active sites unit endAt same seen layout)

/-- The name slot determines the index. Keep the type's offset even
when another atom declaration uses the same label. -/
theorem definitionAtom {tid i}
    (hit : c.resAtRec c.unit p.span = some (.atom tid i)) :
    trPath (n+1) .empty Γ { c with met := mark } p.span s =
      .ok ⟨.atom,Tm.atomLit (c.atomBase tid + i)⟩ := by
  have res : ({ c with met := mark } : Cx).res p.span = .ok (.atom tid i) := by
    change c.res p.span = _
    rw [Cx.res,hit]; rfl
  rw [trPath,res]
  rfl

/-- An assignment starts with empty scopes. A plain path either
recurses to another constant or terminates at a constructor or atom. -/
def TerminalName (c : Cx) (pos : Span) : Prop :=
  ∀ key, c.resAtRec c.unit pos ≠ some (.const key)

/-- The generic member carries an index witness from findIdx?. A plain
constructor may instead use the global registry at the assignment. -/
theorem definitionMember {kind : ExprKind}
    (v : Visit st phase.declared key item (.mk kind s))
    (selected : BodyLimits.roots st = .ok rs) (state : q.st = st)
    (unit : q.unit = item.valueUnit) (form : BodyExpr.PathForm p kind)
    (tag : kind = .path p → TerminalName q p.span)
    (clean : BodyLimits.Failure.resolutionClash q p.span = false)
    (layout : lay q.st layDepth v.result.ty = some σ) :
    ∃ tm, trPath (n+1) .empty Γ { q.toCx with met := mark } p.span s = .ok ⟨σ,tm⟩ := by
  obtain ⟨i,raw,z,_,trace⟩ := BodyExpr.traceExpr (d := checkDepth) v.run
  obtain ⟨_,_,_,run⟩ := trace.continuation
  obtain ⟨_,_,body,post⟩ := expressionInterval run
  rw [trace.body] at body
  cases body
  have later : Pass.Tables z q.st := by rw [state]; exact (post.trans v.later).toTables
  have visible : q.st.opaqueTys = [] := by rw [state]; exact Pass.noOpaque h
  have intrinsic := trace.intrinsicLayout.trans layout
  have checked := trace.body
  cases i with
  | zero => rw [Check.exprBodyAt] at checked; contradiction
  | succ i =>
    cases form with
    | member =>
      obtain ⟨_,_,_,cs,j,_,_,_,decl,found,empty,note⟩ := BodyExpr.genericRun checked
      have bound : j < cs.length := (List.findIdx?_eq_some_iff_getElem.mp found).choose
      have hit := definitionTerminal v selected state unit trace note (.refl _) rfl clean
      exact constructorTerm later visible intrinsic hit decl note empty bound
    | simple =>
      have noConst := tag rfl
      cases i with
      | zero =>
        rw [Check.exprBodyAt.eq_def] at checked
        simp only [Expr.k] at checked
        rw [Check.pathExprAt.eq_def] at checked
        contradiction
      | succ i =>
        cases BodyExpr.pathRun checked with
        | local_ _ found _ =>
          change none = some _ at found
          contradiction
        | atom _ found mem ty _ note =>
          have hit := definitionTerminal v selected state unit trace note (.refl _) rfl clean
          have row := AtomRows.layout v selected found mem
          have eq : σ = .atom := by
            rw [ty,state,row] at intrinsic
            exact Option.some.inj intrinsic.symm
          subst σ
          exact ⟨_,definitionAtom (p := p) hit⟩
        | const _ _ _ note look =>
          have hit := definitionTerminal v selected state unit trace note
            (((Pass.step i).constTyAt _ _).progress (b := true) look) (constOwner look) clean
          exact (noConst _ hit).elim
        | ctor pick decl empty note =>
          have globals := (definitionGlobals v).later (((Pass.step _).exprBodyAt _ _).tables checked)
          have bound := (BodyExpr.ctorSource pick).bound (Guard.registered h selected) decl note globals
          have hit := definitionTerminal v selected state unit trace note (.refl _) rfl clean
          exact constructorTerm later visible intrinsic hit decl note empty bound

/-- At a checked member the scanner pays for the same path and any
conversion as for a nested constant. Constructors and atoms terminate. -/
def MemberDefinition (c : Cx) (e : SExpr) (σ : Ty) : Prop :=
  BodyExpr.NumericRead c e.sp σ ∧
    ∃ p, BodyExpr.PathForm p e.k ∧
      (e.k = .path p → TerminalName c p.span)

theorem MemberDefinition.term (member : MemberDefinition c e σ)
    (v : Visit st phase.declared key item e)
    (selected : BodyLimits.roots st = .ok rs) (state : c.st = st)
    (unit : c.unit = item.valueUnit)
    (ok : Check.compatible src v.result.ty = true)
    (read : c.tyAtRec c.unit e.sp = some src)
    {outer} (same : q.toCx = scanCx { c with met := outer })
    (pass : expected depth q (n+1) e = .ok ())
    (target : ∀ dst, c.wantAtRec c.unit e.sp = some dst → lay c.st layDepth dst = some σ) :
    ∃ a, trAt (n+1) .empty Γ c σ e = .ok a := by
  obtain ⟨kind,s⟩ := e
  obtain ⟨numeric,p,form,tag⟩ := member
  change BodyExpr.PathForm p kind at form
  have path : Form kind p.span := by
    cases form with
    | simple => exact .plain
    | member => exact .generic
  have regular : BodyLimits.Failure.immediate q (.mk kind s) = false := by
    cases form <;> simp only [BodyLimits.Failure.immediate,Expr.k] <;>
      split <;> first | rfl | contradiction
  rw [BodyLimits.Failure.expectedSucc,regular] at pass
  cases depth with
  | zero => contradiction
  | succ depth =>
    obtain ⟨room,clean⟩ := visited path pass
    rw [same] at room clean
    change 1 < n - BodyLimits.Failure.charge c s at room
    have layout := resultLayout read ok numeric
    apply (BodyExpr.readyOfValue (by cases form <;> simp [Expr.k]) ?_).2
    refine visitedValue (c := { c with met := outer }) (m := c.met) same pass read target ?_
    intro j inner enough _ skip
    change n - BodyLimits.Failure.charge c s ≤ j at enough
    change ∃ a, tr j .empty Γ { c with met := inner } (.mk kind s) = .ok ⟨σ,a⟩
    rw [show j = j-2+1+1 by omega,unwrapped (c := c) (s := s) (mark := inner) form skip]
    exact definitionMember (q := ⟨c,Thunk.mk fun _ => none⟩)
      v selected state unit form tag clean layout

end

/-- Resolution belongs to the inner path. The source type is recorded at
the outer expression span in the unit of the supplying definition. -/
structure ConstantLink (c : Cx) (p : _root_.Surface.Path) (s : Span) (σ : Ty) : Prop where
  hit : ∃ key, c.resAtRec c.unit p.span = some (.const key)
  source : BodyExpr.NumericRead c s σ

theorem pathScan (pass : expected depth q (n+1) (.mk (.path p) s) = .ok ()) :
    BodyLimits.Failure.visit depth q n (.value (.mk (.path p) s)) = .ok () := by
  have off : BodyLimits.Failure.immediate q (.mk (.path p) s) = false := by
    simp only [BodyLimits.Failure.immediate,Expr.k]
    split <;> first | rfl | contradiction
  rw [BodyLimits.Failure.expectedSucc,off] at pass
  exact pass

/-- A path consumes the expected-type step, any conversion, the
expression and the name. An inherited marker can only add room. -/
theorem ConstantLink.term (link : ConstantLink c p s σ)
    (same : q.toCx = scanCx c)
    (pass : expected (depth+1) q (n+1) (.mk (.path p) s) = .ok ())
    (target : ∀ dst, c.wantAtRec c.unit s = some dst → lay c.st layDepth dst = some σ)
    (cache : ∀ {name}, c.resAtRec c.unit p.span = some (.const name) → Cached c name σ)
    (child : ConstantChild depth c Γ (valueMarker c s mark)
      (n-BodyLimits.Failure.charge c s-2) p s σ) :
    ∃ a, trAt (n+1) .empty Γ { c with met := mark } σ (.mk (.path p) s) = .ok a := by
  have seen := pathScan pass
  obtain ⟨room,_⟩ := visited .plain seen
  rw [same] at room
  change 1 < n - BodyLimits.Failure.charge c s at room
  obtain ⟨_,read,_⟩ := Option.bind_eq_some_iff.mp link.source
  apply (BodyExpr.readyOfValue (by simp [Expr.k]) ?_).2
  refine visitedValue same seen read target ?_
  intro j inner enough marker skip
  change n - BodyLimits.Failure.charge c s ≤ j at enough
  simp only [Expr.sp] at marker skip
  subst inner
  rw [show j = j-2+1+1 by omega,unwrapped .simple skip]
  obtain ⟨key,hit⟩ := link.hit
  exact constantVisit hit (cache hit) same seen (by omega) link.source child

/-- The expected type is taken at the value pass, before checking the
definition. No stability of the constant-type cache is needed here. -/
theorem assignmentRead {declared key item}
    (v : BodyLayout.ConstantRows.Visit st declared key item e)
    (read : c.tyAtRec c.unit e.sp = some src) (ok : Check.compatible src v.result.ty = true) :
    (c.tyAtRec c.unit e.sp >>= lay c.st layDepth) =
      lay c.st layDepth (v.before.constTys.get! key) := by
  obtain ⟨_,_,_,_,trace⟩ := BodyExpr.traceExpr (d := checkDepth) v.run
  rw [read]
  exact (BodyExpr.compatibleLayout ok).trans trace.expectedLayout

section
open BodyLayout.ConstantRows (checkType Visit)

/-- Split the type pass at the same list position as the assignment.
No uniqueness assumption on the list of keys is needed. -/
private theorem typePosition {key z left right}
    (pass : BodyLayout.ConstantRows.Visits checkType b (left ++ key :: right) z) :
    ∃ a u ty, BodyLayout.ConstantRows.Visits checkType b left a ∧
      (checkType a key).run a = .ok ((),u) ∧ u.constTys.get? key = some ty ∧
      BodyLayout.ConstantRows.Visits checkType u right z := by
  induction left generalizing b with
  | nil =>
    cases pass with
    | cons one rest =>
      have checked := one
      unfold checkType at one
      obtain ⟨ty,_,inside,done⟩ := bindRun one
      cases done
      obtain ⟨_,run,rfl⟩ := Pass.inUnitEffect inside
      unfold Check.constTy at run
      have hit := constTypeResult run
      exact ⟨_,_,ty,.nil,checked,hit,rest⟩
  | cons k ks ih =>
    cases pass with
    | cons one rest =>
      obtain ⟨a,u,ty,pre,run,hit,post⟩ := ih rest
      exact ⟨a,u,ty,.cons one pre,run,hit,post⟩

theorem assignmentCache {declared key item}
    (v : Visit st declared key item e) :
    ∃ a u ty, BodyLayout.ConstantRows.Visits checkType v.start v.left a ∧
      (checkType a key).run a = .ok ((),u) ∧ u.constTys.get? key = some ty ∧
      BodyLayout.ConstantRows.Visits checkType u v.right v.middle :=
  typePosition (v.order ▸ v.types)

open AtomRows (visitHistory safeValue)

private theorem afterAssignment {g model} {h : History g model st} {phase : Phases h}
    {key item name ty} (v : Visit st phase.declared key item e)
    (hit : v.after.constTys.get? name = some ty) : st.constTys.get? name = some ty := by
  have suffixLog := visitHistory safeValue v.suffixChecks
  have declared := suffixLog.constants name ty hit
  exact ((Log.sequence phase).history h.completed).constants name ty declared

/-- A nested read records its resolution before checking the type.
Transport that lookup through the rest of the assignment and the
remaining checker visits, including when the caller is specialized. -/
theorem linkedType {g model} {h : History g model st} {phase : Phases h}
    {key item} {rs : BodyLimits.RequestRoots st}
    (v : Visit st phase.declared key item (.mk (.path p) s))
    (selected : BodyLimits.roots st = .ok rs) (state : q.st = st) (unit : q.unit = item.valueUnit)
    (layout : lay q.st layDepth v.result.ty = some σ)
    (clean : BodyLimits.Failure.resolutionClash q p.span = false)
    ⦃name⦄ (resolved : q.resAtRec q.unit p.span = some (.const name)) : Cached q name σ := by
  obtain ⟨i,raw,z,depth,trace⟩ := BodyExpr.traceExpr (d := checkDepth) v.run
  obtain ⟨j,_,_,depth',body,_,later⟩ := Calls.valueBody (d := checkDepth) v.run
  have equal : j = i := by omega
  subst j
  rw [trace.body] at body
  cases body
  have checked := trace.body
  match i with
  | 0 => rw [Check.exprBodyAt] at checked; contradiction
  | 1 =>
    rw [Check.exprBodyAt.eq_def] at checked
    simp only [Expr.k] at checked
    rw [Check.pathExprAt.eq_def] at checked
    contradiction
  | i+2 =>
    cases BodyExpr.pathRun checked with
    | const _ _ _ note look =>
      have hit := definitionTerminal v selected state unit trace note
        (((Pass.step i).constTyAt _ _).progress (b := true) look) (BodyLayout.PathVisit.constOwner look) clean
      cases Option.some.inj (hit.symm.trans resolved)
      refine ⟨_,?_,trace.intrinsicLayout.trans layout⟩
      rw [state]
      exact afterAssignment v (later.constants _ _ (constTypeResult look))
    | local_ _ _ note | atom _ _ _ _ _ note | ctor _ _ _ note =>
      have hit := definitionTerminal v selected state unit trace note (.refl _) rfl clean
      cases Option.some.inj (hit.symm.trans resolved)

/-- The value pass reads a real entry from the type pass. Its type
survives the remaining assignments, generated jobs and model lowering. -/
theorem scheduledType {g model} {h : History g model st} {phase : Phases h} {key item}
    (v : Visit st phase.declared key item e) :
    v.before.constTys.get? key = some (v.before.constTys.get! key) ∧
    st.constTys.get? key = some (v.before.constTys.get! key) := by
  obtain ⟨_,_,ty,_,_,cached,rest⟩ := assignmentCache v
  have middle := (visitHistory (by intros; unfold checkType; check_log) rest).constants key ty cached
  have before := (visitHistory safeValue v.prefixChecks).constants key ty middle
  have get : v.before.constTys.get! key = ty := by
    rw [Std.HashMap.get!_eq_getElem!,Std.HashMap.getElem!_eq_get!_getElem?,
      ← Std.HashMap.get?_eq_getElem?,before]
    rfl
  rw [get]
  have after := ((Log.Safe.expr _ _).run v.run).constants key ty before
  exact ⟨before,afterAssignment v after⟩

end

/-- The caller and the scheduled assignment both read the same
final type, even when the actual source type differs by conversion. -/
theorem assignmentLayout {g model} {h : History g model st} {phase : Phases h} {key item}
    (v : BodyLayout.ConstantRows.Visit st phase.declared key item e)
    (state : c.st = st)
    (read : c.tyAtRec c.unit e.sp = some src) (ok : Check.compatible src v.result.ty = true)
    (cached : Cached c key σ) : BodyExpr.NumericRead c e.sp σ := by
  obtain ⟨ty,hit,layout⟩ := cached
  subst st
  rw [(scheduledType v).2] at hit
  cases Option.some.inj hit
  exact (assignmentRead v read ok).trans layout

/-- A path covered by PathForm either terminates at a member
or follows a recorded constant edge. -/
theorem noTerminalPath (numeric : BodyExpr.NumericRead c e.sp σ)
    (member : ¬ MemberDefinition c e σ)
    (nested : ¬ ∃ path sp, e = .mk (.path path) sp ∧ ConstantLink c path sp σ) :
    ¬ ∃ p, BodyExpr.PathForm p e.k := by
  rintro ⟨p,form⟩
  apply member
  refine ⟨numeric,p,form,?_⟩
  intro plain key hit
  apply nested
  obtain ⟨kind,s⟩ := e
  cases plain
  exact ⟨p,s,rfl,⟨⟨key,hit⟩,numeric⟩⟩

/-- Follow each recorded constant edge at the smaller scan depth.
Only a terminal expression outside the product and
member cases needs an expected-type translation. Keep the actual
assignment recording and visit as premises for that translation. -/
def DefinitionWork (depth : Nat) (c : Cx) (Γ : TyEnv) (mark : Option (Nat × Nat × Nat))
    (n : Nat) (p : _root_.Surface.Path) (s : Span) (σ : Ty) : Prop :=
  ∀ {q : ScanCx} {key item value t k}, q.toCx = scanCx c →
    c.resAtRec c.unit p.span = some (.const key) → c.consts.contains key = false →
    c.st.consts.get? key = some item → item.value = some value →
    c.tyAtRec c.unit s = some t → lay c.st layDepth t = some σ →
    n = k+2 → BodyLayout.ValueRecording (home q key item) value →
    expected depth (home q key item) (k+1) value = .ok () →
    let own := Picks.constantCx { c with met := mark } key item.valueUnit
    ¬ ScopedDefinition value →
    ¬ MemberDefinition own value σ →
    let base := Picks.constantCx c key item.valueUnit
    ((¬ ∃ path sp, value = .mk (.path path) sp ∧ ConstantLink base path sp σ) →
      (¬ ∃ p, BodyExpr.PathForm p value.k) →
      ∃ a, trAt (k+1) .empty Γ own σ value = .ok a) ∧
    ∀ path sp, value = .mk (.path path) sp → ConstantLink base path sp σ →
      match depth with
      | 0 => True
      | i+1 => DefinitionWork i base Γ (valueMarker base sp mark)
          (k - BodyLimits.Failure.charge base sp - 2) path sp σ
termination_by structural depth

theorem definitionChild {rs : BodyLimits.RequestRoots st} {tail step xs fuel}
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs step d b xs tail fuel Γ c)
    (work : DefinitionWork depth c Γ mark n p s σ) :
    ConstantChild depth c Γ mark n p s σ := by
  obtain ⟨_,_,checked⟩ := here.checked
  obtain ⟨history⟩ := checkedHistory checked
  obtain ⟨phase⟩ := phases history
  obtain ⟨_,block,caller,owner⟩ := here.path.definitionCaller history selected
  have state := here.finalState
  clear here
  induction depth using Nat.strongRecOn generalizing c mark n p s with
  | ind depth ih =>
    intro q key item value t same hit cached free found assigned slot layout scan
    have table := found
    rw [state] at table
    obtain ⟨assignment⟩ := BodyLayout.ConstantRows.committed phase table assigned
    let own := Picks.constantCx { c with met := mark } key item.valueUnit
    have eq : (home q key item).toCx = scanCx { own with met := c.met } := by
      unfold home
      simp only [same]
      rfl
    obtain ⟨src,read,ok⟩ := assignment.finalTyped selected assigned (c := own) state rfl
    refine definitionDest eq scan read layout ?_
    intro k length pass
    have site := expectedSite pass
    rw [eq] at site
    have sites : DefinitionSites (scanCx { own with met := c.met })
        (BodyLayout.ConstantRows.entering assignment.before item) assignment.after value :=
      definitionSites (c := scanCx { own with met := c.met }) assignment selected assigned caller state owner rfl
    have target := (sites.checked (.here assignment.run)).2 (σ := σ) site
    have active := ((Pass.step checkDepth).exprAt _ _).progress (b := true) assignment.run
    have numeric := assignmentLayout (c := own) assignment state read ok cached
    rw [← eq] at sites
    by_cases named : ScopedDefinition value
    · exact named.term (d := checkDepth) (c := own) assignment.run
        (active.record.symm.trans assignment.active) sites rfl
        (ConstantExit.assignment assignment selected (by rw [eq]; exact state))
        eq pass (resultLayout read ok numeric)
    by_cases member : MemberDefinition own value σ
    · exact member.term assignment selected state rfl ok read eq pass (target member.1)
    have record : BodyLayout.ValueRecording (home q key item) value := by
      apply assignment.recording selected assigned
      · rw [eq]; exact state
      · rfl
    rw [DefinitionWork] at work
    obtain ⟨terminal,next⟩ :=
      work same hit free found assigned slot layout length record pass named member
    let base := Picks.constantCx c key item.valueUnit
    by_cases nested : ∃ path sp, value = .mk (.path path) sp ∧ ConstantLink base path sp σ
    case neg => exact terminal nested (noTerminalPath (c := base) numeric member nested)
    obtain ⟨path,sp,rfl,link⟩ := nested
    specialize next path sp rfl link
    cases depth with
    | zero => exact nomatch pathScan pass
    | succ i =>
      have clean := (visited .plain (pathScan pass)).2
      have cache := linkedType (q := home q key item) assignment selected
        (by rw [eq]; exact state) (by rw [eq]; rfl)
        (by rw [eq]; exact resultLayout (c := base) read ok link.source) clean
      rw [eq] at cache
      exact link.term (mark := mark) eq pass (target link.source) (fun hit => cache hit)
        (ih i (Nat.lt_succ_self i) (c := base) next owner state)

end Paths
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
