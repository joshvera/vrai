import Pipeline.Surface.Tr.Whole.Records.BodyExprIfRows
import Pipeline.Surface.Tr.Whole.Records.BodyExprVisitScan
import Pipeline.Surface.Tr.Whole.Records.BodyExprReplay
import Pipeline.Surface.Tr.Whole.Records.BodyStmtFamily

/-! F0019, #440. Recover child scans using the recorded checker input
at each expression visit and the allowance inherited from its parent. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface BodyLimits BodyStmt

namespace VisitScan
variable {st b a z : Check.St} {rs : RequestRoots st} {c : Cx} {x e : SExpr}
  {w : Option Check.Ty} {i d n m : Nat} {s : Span} {y : Check.V} {τ : TypedTLA.Ty}

/-- The extra allowance of direct set translation is harmless even
when the element itself contains calls, matches or nested blocks. -/
theorem argument {kind t} (selected : roots st = .ok rs)
    (parent : ValuePath rs c i b (.mk kind s) w (n+1))
    (seen : VisitScan c (n+1) (.mk kind s)) (plain : c.wantAtRec c.unit s = none)
    (pos : Slot c s i b kind w n d a x t m)
    (run : (Check.exprAt d x t).run a = .ok (y,z))
    (layout : Front.lay st Front.layDepth y.ty = some τ) (visit : ¬ BVLiteral τ x) :
    VisitScan c (m-1) x := by
  obtain ⟨_,scan⟩ := seen.composite pos.nonliteral
  obtain ⟨_,ok,le,_⟩ := pos.scanBudget plain scan
  exact checkedChild (n := m) selected (.argument parent plain pos run layout visit)
    (pos.enclosed parent run) run layout visit (Growth.expectedMore le ok)

/-- An unhinted unsuffixed literal has Int layout. The scanner cannot
skip its value walk as an immediate fixed-width literal. -/
theorem unhinted (selected : roots st = .ok rs)
    (path : ValuePath rs c i b x none m) (site : Enclosed rs c i b x none) :
    Failure.immediate c x = false := by
  obtain ⟨_,_,checked⟩ := path.checkedModel
  obtain ⟨v,u,run⟩ := site.checked
  have exclude (ty : v.ty = .int) {sg width} (hit : typed c x.sp = some (.bv sg width)) : False := by
    have read := site.immediateLayout checked selected (path.facts selected).caller path.owner
      run (τ := .int) (by rw [ty]; rfl)
    unfold typed at hit
    unfold RecordedLayout at read
    obtain ⟨t,slot,layout⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨_,_,bad⟩ := bitsLayout layout (Option.some.inj (slot.symm.trans hit))
    contradiction
  obtain ⟨kind,sp⟩ := x
  unfold Failure.immediate
  simp only [_root_.Surface.Expr.k]
  split
  · rename_i hit
    exact False.elim (exclude (ReplayOperand.intSource .free run) hit)
  · rename_i hit
    exact False.elim (exclude (ReplayOperand.negSource .free run) hit)
  · rfl

theorem component {j js} (selected : roots st = .ok rs)
    (path : ValuePath rs c (i+3) b (.mk (.component x j js) s) w (n+1))
    (seen : VisitScan c (n+1) (.mk (.component x j js) s)) (plain : c.wantAtRec c.unit s = none) :
    VisitScan c (n-1) x := by
  obtain ⟨h,scan⟩ := seen.composite (by intro lit; cases lit)
  obtain ⟨_,_,flow⟩ := splitRun scan
  obtain ⟨_,_,arg⟩ := splitRun flow
  change AtTypeScan h c (n+1 - Failure.charge c s - 1) x at arg
  rw [show n+1 - Failure.charge c s - 1 = n by simp [Failure.charge,plain]] at arg
  exact regular arg (unhinted selected (.component path plain)
    (path.anchored.single .component (by simp)))

theorem stored {f} (selected : roots st = .ok rs)
    (path : ValuePath rs c (i+3) b (.mk (.field x f) s) w (n+1))
    (seen : VisitScan c (n+1) (.mk (.field x f) s)) (plain : c.wantAtRec c.unit s = none)
    (field : c.resAtRec c.unit f.span = none) : VisitScan c (n-1) x := by
  obtain ⟨h,scan⟩ := seen.composite (by intro lit; cases lit)
  obtain ⟨_,_,flow⟩ := splitRun scan
  obtain ⟨_,_,children⟩ := splitRun flow
  obtain ⟨_,dispatch,passed⟩ := splitRun children
  obtain ⟨q,read,ret⟩ := splitRun dispatch
  change resolution c f.span = .ok q at read
  have eq : q = none := by
    simp only [resolution,resolved,field,Bind.bind,Except.bind,pure,Except.pure] at read
    repeat' first | contradiction | split at read | (cases read; rfl)
  subst q
  cases ret
  change AtTypeScan h c (n+1 - Failure.charge c s - 1) x at passed
  rw [show n+1 - Failure.charge c s - 1 = n by simp [Failure.charge,plain]] at passed
  exact regular passed (unhinted selected (.stored path plain field) path.anchored.field)

open BodyLayout (valueBudget)
open BodyLayout.ValueOperands (Form)

/-- Keep the scanner context and depth when opening a value plan. -/
theorem operands {kind} (form : Form kind)
    (seen : VisitScan c n (.mk kind s)) (other : ¬ ScanLiteral kind)
    (plain : c.wantAtRec c.unit s = none) :
    ∃ q : ScanCx, q.toCx = c ∧ ∃ j,
      (BodyLayout.ValueOperands.plan q (n-1) kind).run j q s = .ok () ∧
      (∀ k x, Failure.expected j q k x = .ok () → AtTypeScan j c k x) ∧
      (∀ k x, Failure.visit j q k (.value x) = .ok () → Scanned j c k (.value x)) := by
  obtain ⟨j,scan⟩ := seen.composite other
  obtain ⟨q,same,job,atType,_⟩ := BodyRecords.contextOf c
  have ok := (job _ _ _).mpr scan
  obtain ⟨clean,room⟩ := Failure.valueSite ok
  rw [form.run (s := s) clean room,show valueBudget q n s = n-1 by
    simp [valueBudget,Failure.charge,same,plain]] at ok
  exact ⟨q,same,j,ok,fun _ _ => (atType _ _ _).mp,fun _ _ => (job _ _ _).mp⟩

theorem intChild (selected : roots st = .ok rs)
    (path : ValuePath rs c i b e (some .int) (n-1))
    (enclosed : Enclosed rs c i b e (some .int)) (ok : AtTypeScan d c n e) :
    VisitScan c (n-1) e := by
  obtain ⟨_,_,run⟩ := enclosed.checked
  obtain ⟨_,_,_,_,saved⟩ := traceExpr run
  exact checkedChild selected path enclosed run saved.intLayout (by intro lit; cases lit) ok

theorem endpoint {lo hi incl} (selected : roots st = .ok rs)
    (path : ValuePath rs c (i+3) b (.mk (.range lo hi incl) s) w n)
    (seen : VisitScan c n (.mk (.range lo hi incl) s)) (plain : c.wantAtRec c.unit s = none)
    (pos : (e = lo ∧ a = b) ∨
      (e = hi ∧ ∃ v, (Check.exprAt i lo (some .int)).run b = .ok (v,a))) :
    VisitScan c (n-2) e := by
  obtain ⟨q,_,j,ok,expected,_⟩ := operands .range seen (by intro lit; cases lit) plain
  obtain ⟨_,left,right⟩ := splitRun ok
  rw [show n-2 = n-1-1 by omega]
  refine intChild (n := n-1) (d := j) selected (.endpoint path plain pos)
    (path.anchored.endpoint pos) (expected _ _ ?_)
  rcases pos with ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact left
  · exact right

theorem negated (selected : roots st = .ok rs)
    (path : ValuePath rs c (i+3) b (.mk (.unary .not x) s) w n)
    (seen : VisitScan c n (.mk (.unary .not x) s)) (plain : c.wantAtRec c.unit s = none) :
    VisitScan c (n-2) x := by
  obtain ⟨q,_,j,ok,expected,_⟩ := operands .unary seen (by intro lit; cases lit) plain
  simp only [BodyLayout.ValueOperands.plan,BodyLayout.ValueOperands.Plan.run] at ok
  split at ok
  · contradiction
  rw [show n-2 = n-1-1 by omega]
  exact regular (expected (n-1) x ok)
    (unhinted selected (.negated path plain) (path.anchored.single .unary (by simp)))

theorem minus (selected : roots st = .ok rs)
    (path : ValuePath rs c (i+3) b (.mk (.unary .neg x) s) w n)
    (seen : VisitScan c n (.mk (.unary .neg x) s)) (plain : c.wantAtRec c.unit s = none)
    (run : (Check.exprAt i x none).run b = .ok (y,a))
    (other : ∀ k, x.k ≠ .int k) : VisitScan c (n - minusCost x) x := by
  have ordinary : ∀ k, ExprKind.unary .neg x ≠ .unary .neg (.mk (.int k) x.sp) := by
    intro k eq
    cases x with | mk kind sp => cases eq; exact other k rfl
  have nonlit : ¬ ScanLiteral (.unary .neg x) := by
    intro h; cases h; exact other _ rfl
  have off := unhinted selected (.minus path plain run other) (path.anchored.single .unary ordinary)
  obtain ⟨q,_,j,ok,expected,value⟩ := operands .unary seen nonlit plain
  simp only [BodyLayout.ValueOperands.plan] at ok
  unfold minusCost
  split at ok <;> rename_i h
  · exact False.elim (other _ h)
  · rw [h]; exact .value (value (n-1) x ok)
  · split
    · exact False.elim (h _ (by assumption))
    rw [show n-2 = n-1-1 by omega]
    exact regular (expected (n-1) x ok) off

section Blocks
open BodyLimits.Failure (suffix)

/-- Split a checked value let before the translation chooses a name
or a destructuring pattern. Both initializers have the same budget.
The continuation pays the actual cost of the selected pattern. -/
theorem bindingHead {q : ScanCx} {ann : Option _root_.Surface.TypeExpr} {p ss tail}
    (ok : suffix d q n false (.let_ p ann e s :: ss) tail = .ok ()) :
    (∃ w, Failure.Accepted q e false ann w ∧ Failure.rhs d q (n-2) w e = .ok () ∧
      (¬ Simple p → ∃ t, typed q e.sp = some t ∧ pattern q true (n-1) t p = .ok ())) ∧
      suffix d q (n-stmtCost false (.let_ p ann e s)) false ss tail = .ok () := by
  rcases Failure.bindingCases q false p ann e with
    ⟨eligible,w,accepted⟩ | ⟨_,_,_,why,_⟩
  · rw [Failure.operandsRun eligible accepted] at ok
    obtain ⟨_,head,rest⟩ := splitRun ok
    simp only [Failure.operands,Failure.ordinary,Bool.false_eq_true,↓reduceIte] at head
    obtain ⟨_,pass,check⟩ := splitRun head
    refine ⟨⟨w,accepted,by rwa [show n-2 = n-1-1 by omega],?_⟩,rest⟩
    intro complex
    have absent : (BodyLimits.simple p).isNone = true := by
      unfold BodyLimits.simple
      split
      · exact False.elim (complex ⟨_,_,_,rfl⟩)
      · rfl
    rw [ite_eq_left absent] at check
    split at check
    · exact ⟨_,by assumption,check⟩
    · contradiction
  exact False.elim (why.rejects ok)

private theorem nameHead {q : ScanCx} {ann : Option _root_.Surface.TypeExpr} {p ss tail}
    (ok : suffix d q n false (.let_ p ann e s :: ss) tail = .ok ()) :
    (∃ w, Option.Rel (fun te t => PlainReplay q te e t) ann w ∧
      Failure.rhs d q (n-2) w e = .ok ()) ∧
      suffix d q (n-stmtCost false (.let_ p ann e s)) false ss tail = .ok () := by
  obtain ⟨⟨w,accepted,rhs,_⟩,rest⟩ := bindingHead ok
  refine ⟨⟨w,?_,rhs⟩,rest⟩
  cases accepted with
  | none => exact .none
  | some h =>
    obtain ⟨⟨_,_,_,_,read⟩,_⟩ := h
    exact .some read

private theorem destinationVisit {t σ}
    (nat : mentionsNat t = true) (layout : Front.lay c.st Front.layDepth t = some σ)
    (read : RecordedLayout c e.sp σ) (ok : AtTypeScan d c (n-1) e) :
    VisitScan c (n-2) e := by
  have off : Failure.immediate c e = false := by
    obtain ⟨raw,slot,lay⟩ := Option.bind_eq_some_iff.mp read
    unfold Failure.immediate typed
    rw [slot]
    split <;> first | rfl | skip
    all_goals
      obtain ⟨sg,width,eq⟩ := bitsLayout lay (Option.some.inj (by assumption))
      exact False.elim ((Destination.natLayout nat layout sg width).1 eq)
  rw [show n-2 = n-1-1 by omega]
  exact regular ok off

private theorem nameRhs {q : ScanCx} {ann w extra}
    (same : scanCx q = scanCx c)
    (job : ∀ k x, Failure.visit d q k (.value x) = .ok () → Scanned d q k (.value x))
    (expected : ∀ k x, Failure.expected d q k x = .ok () → AtTypeScan d q k x)
    (route : NameRoute c e ann extra)
    (fit : Option.Rel (fun te t => PlainReplay q te e t) ann w)
    (ok : Failure.rhs d q n w e = .ok ()) : VisitScan c (n-extra) e := by
  have transport {te t} (h : PlainReplay q te e t) : PlainReplay c te e t := by
    change PlainReplay (scanCx q) te e t at h
    rw [same] at h
    exact h
  cases route with
  | direct direct =>
    apply move same.symm
    cases fit with
    | none => exact .value (job _ _ ok)
    | some hit =>
      simp only [Failure.rhs,direct _ _ rfl (transport hit),Bool.false_eq_true,↓reduceIte] at ok
      exact .value (job _ _ ok)
  | destination hit nat layout read =>
    cases fit with
    | some replay =>
      have eq := transport replay
      unfold PlainReplay at eq hit
      cases Option.some.inj (eq.symm.trans hit)
      simp only [Failure.rhs,nat,↓reduceIte] at ok
      have pass := canonicalExpected.mpr (expected _ _ (BodyRecords.destinationExpected ok))
      rw [same] at pass
      exact destinationVisit nat layout read (canonicalExpected.mp pass)

/-- The scanner stays at the enclosing caller while bindings extend
the translation context. The checker positions determine which
suffix to project, including the two steps paid by a Nat destination. -/
theorem names {ss tail cx t k p} (pos : NameVisit i tail w c b ss n cx a e t k)
    (scan : Scanned d c n (.block false (.mk ss tail p))) : VisitScan cx k e := by
  obtain ⟨q,same,job,expected,rhs⟩ := BodyRecords.contextOf c
  have body := (job _ _ _).mpr scan
  cases d with
  | zero => contradiction
  | succ d =>
    obtain ⟨_,paid,rest⟩ := splitRun body
    change suffix d q n false ss tail = .ok () at rest
    have caller : scanCx q = scanCx c := by rw [same]
    have values (k x) (h : Failure.visit d q k (.value x) = .ok ()) :
        Scanned d q k (.value x) := by rw [same]; exact (job _ _ _).mp h
    have args (k x) (h : Failure.expected d q k x = .ok ()) : AtTypeScan d q k x := by
      rw [same]; exact (expected _ _ _).mp h
    clear paid body scan same job expected rhs
    induction pos with
    | tailValue =>
      rw [Failure.empty] at rest
      exact move caller.symm (.value (values _ _ rest))
    | rhs route _ =>
      obtain ⟨⟨_,fit,ok⟩,_⟩ := nameHead rest
      exact nameRhs caller values args route fit ok
    | later _ step _ ih =>
      obtain ⟨_,next⟩ := nameHead rest
      have eq := BodyStmt.moveCaller step
      have same := caller.trans (congrArg (fun a : Cx => { a with self := none }) eq.symm)
      cases step with
      | name => exact ih next same
      | pattern complex _ _ _ _ _ =>
        rw [patternCost complex] at next
        exact ih next same

end Blocks

private theorem blockScan {p ss tail} (seen : VisitScan c n (.mk (.block (.mk ss tail p)) s))
    (plain : c.wantAtRec c.unit s = none) :
    ∃ j, Scanned j c (n-1) (.block false (.mk ss tail p)) := by
  obtain ⟨j,scan⟩ := seen.composite (by intro lit; cases lit)
  obtain ⟨_,_,flow⟩ := splitRun scan
  obtain ⟨_,_,arg⟩ := splitRun flow
  change Scanned j c (n - Failure.charge c s - 1) (.block false (.mk ss tail p)) at arg
  rw [show Failure.charge c s = 0 by simp [Failure.charge,plain],Nat.sub_zero] at arg
  exact ⟨_,arg⟩

/-- Both expression blocks and conditional arms reach the statement
scanner at a positive suffix depth. Its caller omits the local scope. -/
theorem scannedBlock {p ss tail depth}
    (pass : Scanned depth c n (.block false (.mk ss tail p))) (fresh : c.met = none) :
    ∃ i q, ScanCx.toCx q = scanCx { c with met := none } ∧
      Failure.visit (i+2) q n (.block false (.mk ss tail p)) = .ok () := by
  obtain ⟨q,same,job,_⟩ := BodyRecords.contextOf (scanCx c)
  have body := (job depth n _).mpr (canonical.mpr pass)
  have normal : scanCx { c with met := none } = scanCx c := by
    simp [scanCx,caller,fresh]
  cases depth with
  | zero => contradiction
  | succ depth =>
    cases depth with
    | succ i => exact ⟨i,q,same.trans normal.symm,body⟩
    | zero =>
      cases n with
      | zero => contradiction
      | succ n =>
        rw [BodyLayout.blockSucc] at body
        have last := BodyLayout.suffixTail body
        contradiction

/-- Recover a positive suffix depth from the scan of the block tail.
The statement induction uses this depth for both simple and tuple lets. -/
theorem nestedScan {p ss tail}
    (seen : VisitScan c (n+1) (.mk (.block (.mk ss tail p)) s))
    (plain : c.wantAtRec c.unit s = none) (fresh : c.met = none) :
    ∃ i q, ScanCx.toCx q = scanCx { c with met := none } ∧
      Failure.visit (i+2) q n (.block false (.mk ss tail p)) = .ok () := by
  obtain ⟨depth,pass⟩ := blockScan seen plain
  exact scannedBlock pass fresh

theorem blockChild {p ss tail cx t k}
    (seen : VisitScan c (n+1) (.mk (.block (.mk ss tail p)) s))
    (plain : c.wantAtRec c.unit s = none)
    (pos : NameVisit i tail w c a ss n cx z e t k) : VisitScan cx k e := by
  obtain ⟨_,scan⟩ := blockScan seen plain
  exact names pos scan

theorem ifThen {test p ss tail other cx t k}
    (seen : VisitScan c (n+1) (.mk (.if_ test (.mk ss tail p) (some other)) s))
    (plain : c.wantAtRec c.unit s = none)
    (pos : NameVisit i tail w c a ss (n-1) cx z e t k) : VisitScan cx k e := by
  obtain ⟨_,ok⟩ := seen.composite (by intro lit; cases lit)
  obtain ⟨_,eq,br⟩ := ScanTrace.valueBranches ok
  cases eq
  exact names pos (br plain).branch

theorem ifElseTail {test yes tail p q}
    (seen : VisitScan c (n+1)
      (.mk (.if_ test yes (some (.mk (.block (.mk [] tail p)) q))) s))
    (plain : c.wantAtRec c.unit s = none) (wrapper : c.wantAtRec c.unit q = none) :
    VisitScan c (n-3) tail := by
  obtain ⟨_,ok⟩ := seen.composite (by intro lit; cases lit)
  obtain ⟨_,eq,br⟩ := ScanTrace.valueBranches ok
  cases eq
  have pass := regular (br plain).tail (by unfold Failure.immediate; split <;> first | rfl | contradiction)
  obtain ⟨_,scan⟩ := blockScan pass wrapper
  rw [show n-3 = n-1-1-1 by omega]
  exact names (i := 0) (w := none) (b := c.st) .tailValue scan

section Binary
open BodyLayout.ValueOperands (plan bits)
variable {l r : SExpr} {op : _root_.Surface.BinaryOp} {direct : Bool}

/-- A successful expected check supplies the site even if it skips the
value job. In that case the recorded width must also be visible to bvAt. -/
theorem expectedSlot (ok : AtTypeScan d c n x) : BodyLimits.site c x.sp = .ok () := by
  obtain ⟨q,same,_,expected,_⟩ := BodyRecords.contextOf c
  rw [← same]
  exact BodyStmt.expectedSite ((expected _ _ _).mpr ok)

theorem noShortcut (ok : AtTypeScan d c n x) (miss : bvAt c x.sp = none) :
    Failure.immediate c x = false := by
  have off {sg width} (hit : typed c x.sp = some (.bv sg width)) : False := by
    obtain ⟨_,layout⟩ := siteLayout (expectedSlot ok) hit
    obtain ⟨_,_,rfl⟩ := bitsLayout layout rfl
    unfold typed at hit
    simp [bvAt,hit,layout] at miss
  unfold Failure.immediate
  split <;> first | rfl | exact False.elim (off (by assumption))

private theorem regularRoom (ok : AtTypeScan d c n x) (off : Failure.immediate c x = false) :
    1 < n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (ScanTrace.atTypeRoom ok))
  obtain ⟨q,same,job,child,_⟩ := BodyRecords.contextOf c
  have pass := (child _ _ _).mpr ok
  rw [Failure.expectedSucc,same,off] at pass
  exact Nat.succ_lt_succ (BodyRecords.valueRoom ((job _ _ _).mp pass)).2

theorem withRoom (ok : AtTypeScan d c n x) (room : 1 < n) : VisitScan c (n-1) x := by
  cases n with
  | zero => contradiction
  | succ n => exact .expected ok (fun _ => Nat.lt_of_succ_lt_succ room)

/-- Either operand can be the unhinted one. Its actual value walk
pays enough fuel for the other operand even at a literal shortcut. -/
theorem both (lhs : AtTypeScan d c n l) (rhs : AtTypeScan d c n r)
    (off : Failure.immediate c l = false ∨ Failure.immediate c r = false) :
    VisitScan c (n-1) l ∧ VisitScan c (n-1) r := by
  have room := off.elim (regularRoom lhs) (regularRoom rhs)
  exact ⟨withRoom lhs room,withRoom rhs room⟩

private theorem widthTest (q : ScanCx) :
    bits q l r = (bvAt q l.sp <|> bvAt q r.sp).isSome := by
  have one (v : SExpr) :
      ((typed q v.sp >>= Front.lay q.st Front.layDepth) matches some (.bv ..)) =
        (bvAt q v.sp).isSome := by
    unfold bvAt typed
    cases q.tyAtRec q.unit v.sp >>= Front.lay q.st Front.layDepth with
    | none => rfl
    | some t => cases t <;> rfl
  simp only [bits,List.any_cons,List.any_nil,Bool.or_false]
  refine (congr (congrArg Bool.or (one l)) (one r)).trans ?_
  cases bvAt q l.sp <;> rfl

/-- The flag selects the direct left value walk. Only the equality
schedule without a bit width can select it. -/
def PairPlan (op : _root_.Surface.BinaryOp) (l r : SExpr) (c : Cx) (direct : Bool) : Prop :=
  op ≠ .in_ ∧ (direct = true → bvAt c r.sp = none) ∧
  ∀ (q : ScanCx), q.toCx = c → ∀ k,
    plan q k (.binary op l r) = .two (!direct) (k-1) l r

theorem pairInputs (seen : VisitScan c n (.mk (.binary op l r) s))
    (plain : c.wantAtRec c.unit s = none) (mode : PairPlan op l r c direct) :
    ∃ j, (if direct then Scanned j c (n-2) (.value l) else AtTypeScan j c (n-2) l) ∧
      AtTypeScan j c (n-2) r := by
  obtain ⟨q,same,j,ok,expected,value⟩ :=
    operands (.binary mode.1) seen (by intro lit; cases lit) plain
  rw [mode.2.2 q same,show n-1-1 = n-2 by omega] at ok
  cases direct <;> simp only [BodyLayout.ValueOperands.Plan.run,Bool.not_true,
    Bool.not_false,Bool.false_eq_true,↓reduceIte] at ok ⊢
  · obtain ⟨_,left,right⟩ := splitRun ok
    exact ⟨j,expected _ _ left,expected _ _ right⟩
  · obtain ⟨_,left,right⟩ := splitRun ok
    exact ⟨j,value _ _ left,expected _ _ right⟩

theorem widthPlan (kind : EqualityOp op ∨ TypedOp op) :
    PairPlan op l r c (bvAt c l.sp <|> bvAt c r.sp).isNone := by
  refine ⟨?_,?_,?_⟩
  · rcases kind with h | h <;> cases h <;> simp
  · cases bvAt c l.sp <;> cases bvAt c r.sp <;> simp
  intro q same k
  have agree : bits q l r = (!(bvAt c l.sp <|> bvAt c r.sp).isNone) := by
    rw [widthTest,same]
    cases (bvAt c l.sp <|> bvAt c r.sp) <;> rfl
  rcases kind with h | h <;> cases h <;> simp only [plan,agree]

theorem pairVisits (seen : VisitScan c n (.mk (.binary op l r) s))
    (plain : c.wantAtRec c.unit s = none) (mode : PairPlan op l r c direct)
    (first : ∀ j, AtTypeScan j c (n-2) l → AtTypeScan j c (n-2) r →
      Failure.immediate c l = false ∨ Failure.immediate c r = false) :
    VisitScan c (if direct then n-2 else n-3) l ∧ VisitScan c (n-3) r := by
  obtain ⟨j,left,right⟩ := pairInputs seen plain mode
  rw [show n-3 = n-2-1 by omega]
  cases direct with
  | false => exact both left right (first j left right)
  | true => exact ⟨.value left,regular right (noShortcut right (mode.2.1 rfl))⟩

end Binary

section Ordered
variable {l r : SExpr} {op : _root_.Surface.BinaryOp} {actual left direct : Bool}
  {t : Option Check.Ty}

/-- Use the site's own successful expected scan to read the retained
slot. This avoids assuming a PathBudget before deriving scanVisits. -/
theorem sourceWidth (selected : roots st = .ok rs) (history : TypeHistory rs c)
    (path : ValuePath rs c (i+2) b x w m)
    (inner : (Check.exprInnerAt (i+1) x w).run b = .ok (y,z))
    (ok : AtTypeScan d c n x) {sg width} (hit : typed c x.sp = some (.bv sg width)) :
    y.ty = .bv sg width := by
  rcases (history path inner).read (path.innerRecording selected inner) (expectedSlot ok)
      (innerSlot inner) with saved | ⟨_,saved⟩
  · exact Option.some.inj (saved.symm.trans hit)
  exact nomatch saved.symm.trans hit

theorem firstFree (selected : roots st = .ok rs) (history : TypeHistory rs c)
    (path : ValuePath rs c i b x none m)
    (run : (Check.exprAt i x none).run b = .ok (y,z)) (ok : AtTypeScan d c n x) :
    Failure.immediate c x = false := by
  obtain ⟨_,_,_,rfl,trace⟩ := traceExpr run
  obtain ⟨_,inner,_⟩ := trace.continuation
  have exclude (ty : y.ty = .int) {sg width} (hit : typed c x.sp = some (.bv sg width)) : False := by
    rw [trace.resultEq] at ty
    exact nomatch ty.symm.trans (sourceWidth selected history path inner ok hit)
  obtain ⟨kind,sp⟩ := x
  unfold Failure.immediate
  simp only [_root_.Surface.Expr.k]
  split
  · exact False.elim (exclude (ReplayOperand.intSource .free run) (by assumption))
  · exact False.elim (exclude (ReplayOperand.negSource .free run) (by assumption))
  · rfl

private theorem fromOrder {p q}
    (selected : roots st = .ok rs) (history : TypeHistory rs c)
    (order : PairOrder i b l r p q a)
    (path : ∀ {side u e t}, PairPosition i b l r side u e t →
      ∃ k, ValuePath rs c i u e t k)
    (lhs : AtTypeScan d c n l) (rhs : AtTypeScan d c n r) :
    Failure.immediate c l = false ∨ Failure.immediate c r = false := by
  cases order with
  | left first run _ =>
    exact .inl (firstFree selected history (path (.lhs first)).choose_spec run lhs)
  | inferred first run _ | literal first run _ _ =>
    exact .inr (firstFree selected history (path (.rhs first run)).choose_spec run rhs)

private theorem position
    (pos : PairPosition i b l r left a e t)
    (pair : VisitScan c (if direct then n-2 else n-3) l ∧ VisitScan c (n-3) r) :
    VisitScan c (if left && direct then n-2 else n-3) e := by
  cases pos <;> simp only [Bool.true_and,Bool.false_and,Bool.false_eq_true,↓reduceIte] <;>
    first | exact pair.1 | exact pair.2

theorem operand {ty} (selected : roots st = .ok rs) (history : TypeHistory rs c)
    (parent : ValuePath rs c (i+6) b (.mk (.binary op l r) s) w n)
    (seen : VisitScan c n (.mk (.binary op l r) s)) (kind : Paired op l)
    (plain : c.wantAtRec c.unit s = none) (checked : CheckedPair i b l r ty)
    (pos : PairPosition i b l r left a e t) : VisitScan c (n-3) e := by
  have mode : PairPlan op l r c false := by
    rcases kind with ⟨_,h⟩ | ⟨h,_⟩ <;> cases h <;> exact ⟨by decide,by simp,fun _ _ _ => rfl⟩
  have pair := pairVisits seen plain mode (by
    intro j lhs rhs
    have all : ∀ {side u x hint}, PairPosition i b l r side u x hint → ValuePath rs c i u x hint (n-3) :=
      fun whereAt => .operand parent kind plain checked whereAt
    cases checked with
    | left order run _ _ _ _ =>
      exact .inl (firstFree selected history (all (.lhs order)) run lhs)
    | right order run _ _ _ =>
      exact .inr (firstFree selected history (all (.rhs order run)) run rhs))
  cases pos <;> first | exact pair.1 | exact pair.2

theorem compared {p q u} (selected : roots st = .ok rs) (history : TypeHistory rs c)
    (parent : ValuePath rs c (i+6) b (.mk (.binary op l r) s) w n)
    (seen : VisitScan c n (.mk (.binary op l r) s)) (kind : ComparisonOp op)
    (plain : c.wantAtRec c.unit s = none) (order : PairOrder i b l r p q u)
    (pos : PairPosition i b l r left a e t) : VisitScan c (comparisonFuel op c l r n left) e := by
  have first := fun j => fromOrder (d := j) (n := n-2) selected history order
    (fun pos => ⟨_,.compared parent kind plain order pos⟩)
  rcases kind with equality | rfl
  · have result := position pos (pairVisits seen plain (widthPlan (.inl equality)) first)
    cases equality <;> cases left <;> exact result
  have mode : PairPlan .le l r c false := ⟨by decide,by simp,fun _ _ _ => rfl⟩
  have result := position pos (pairVisits seen plain mode first)
  cases left <;> exact result

theorem typedOrder {p q u} (selected : roots st = .ok rs) (history : TypeHistory rs c)
    (parent : VisitPath rs c actual (i+6) b (.mk (.binary op l r) s) w n)
    (seen : VisitScan c n (.mk (.binary op l r) s)) (kind : TypedOp op)
    (plain : c.wantAtRec c.unit s = none)
    (infer : (w.map Check.isSetOrSeq).getD false ≠ true) (atomic : sameLeft op l ≠ true)
    (order : PairOrder i b l r p q u) (pos : PairPosition i b l r left a e t) :
    VisitScan c (equalityFuel c l r n left) e :=
  position pos (pairVisits seen plain (widthPlan (.inr kind)) fun _ =>
    fromOrder selected history order (fun pos => ⟨_,.typedOrder parent kind plain infer atomic order pos⟩))

end Ordered

section Chains
variable {l r : SExpr} {op : _root_.Surface.BinaryOp} {actual : Bool}

theorem firstHint {ty} (selected : roots st = .ok rs) (history : TypeHistory rs c)
    (path : ValuePath rs c i b x (some ty) m)
    (run : (Check.exprAt i x (some ty)).run b = .ok (y,z)) (ok : AtTypeScan d c n x)
    (apart : ∀ sg width, Check.compatible (.bv sg width) ty ≠ true) :
    Failure.immediate c x = false := by
  obtain ⟨_,_,_,rfl,trace⟩ := traceExpr run
  obtain ⟨_,inner,_⟩ := trace.continuation
  have exclude {sg width} (hit : typed c x.sp = some (.bv sg width)) : False := by
    have accept := trace.accepts _ rfl
    rw [sourceWidth selected history path inner ok hit] at accept
    exact apart _ _ accept
  unfold Failure.immediate
  split <;> first | rfl | exact False.elim (exclude (by assumption))

private theorem binaryOff {sp} :
    Failure.immediate c (.mk (.binary op l r) sp) = false := by
  unfold Failure.immediate
  split <;> first | rfl | contradiction

/-- A skipped accumulator is itself binary. At the first actual
left operand the checker supplies the unhinted run instead. -/
theorem arith {j t p} (selected : roots st = .ok rs) (history : TypeHistory rs c)
    (parent : VisitPath rs c actual (i+4) b (.mk (.binary op l r) s) w n)
    (seen : VisitScan c n (.mk (.binary op l r) s)) (kind : Arithmetic op)
    (chain : actual = true → sameLeft op l = true) (plain : c.wantAtRec c.unit s = none)
    (left : ArithSpine op i t j b l p a) :
    VisitScan c (n-3) l ∧ VisitScan c (n-3) r := by
  have mode : PairPlan op l r c false := by
    cases kind <;> exact ⟨by decide,by simp,fun _ _ _ => rfl⟩
  refine pairVisits seen plain mode ?_
  intro k lhs _
  left
  have path := VisitPath.arithLeft parent kind chain plain left
  cases left with
  | branch => exact binaryOff
  | leaf _ run _ =>
    rw [show (i == i) = true by simp] at path
    exact firstFree selected history path run lhs

theorem logic {j} (selected : roots st = .ok rs) (history : TypeHistory rs c)
    (parent : VisitPath rs c actual (i+4) b (.mk (.binary op l r) s) w n)
    (seen : VisitScan c n (.mk (.binary op l r) s)) (kind : Logical op)
    (plain : c.wantAtRec c.unit s = none) (ordinary : op = .implies → j = i)
    (left : Spine op i j b l a) :
    VisitScan c (n-3) l ∧ VisitScan c (n-3) r := by
  have mode : PairPlan op l r c false := by
    rcases kind with rfl | rfl | rfl <;> exact ⟨by decide,by simp,fun _ _ _ => rfl⟩
  refine pairVisits seen plain mode ?_
  intro k lhs _
  left
  have path := VisitPath.logicLeft parent kind plain ordinary left
  cases left with
  | branch => exact binaryOff
  | leaf _ run =>
    rw [show (i == i) = true by simp] at path
    exact firstHint selected history path run lhs (by intro _ _ h; contradiction)

end Chains

/-- The recovered typed spine includes the first pair at the original
checker depth, even when this visit skipped its enclosing accumulator. -/
theorem typedChain {l r : SExpr} {op : _root_.Surface.BinaryOp} {actual}
    (selected : roots st = .ok rs) (history : TypeHistory rs c)
    (parent : VisitPath rs c actual (i+5) b (.mk (.binary op l r) s) w n)
    (seen : VisitScan c n (.mk (.binary op l r) s)) (kind : TypedOp op)
    (plain : c.wantAtRec c.unit s = none) :
    VisitScan c (equalityFuel c l r n true) l ∧ VisitScan c (n-3) r := by
  obtain ⟨_,_,tree,_⟩ := parent.typedPair kind (fun path => path.anchored)
  unfold equalityFuel
  rw [Bool.true_and]
  refine pairVisits seen plain (widthPlan (.inr kind)) ?_
  intro j lhs rhs
  cases tree with
  | extend prev =>
    left
    cases prev <;> exact binaryOff
  | start atomic pair _ =>
    unfold TypedOp.first at pair
    split at pair
    · rename_i keep
      obtain ⟨_,_,run,_⟩ := BodyHistory.bindRun pair
      have path := VisitPath.typedLeft parent kind plain keep atomic
      left
      cases w with
      | none => contradiction
      | some ty =>
        refine firstHint selected history path run lhs ?_
        intro sg width accept
        cases ty <;> first | contradiction | skip
        all_goals
          cases kind <;> simp only [Check.operandTy, Check.probeTy] at accept
          all_goals first | contradiction | (split at accept <;> contradiction)
    · rename_i infer
      cases i with
      | zero => rw [Check.pairAt.eq_def] at pair; contradiction
      | succ i =>
        have order := pairOrder pair
        exact fromOrder selected history order
          (fun pos => ⟨_,.typedOrder parent kind plain infer atomic order pos⟩) lhs rhs

section Membership
open BodyLayout.MemberVisit (right Right)
variable {l r : SExpr} {j : Nat} {t hint : Option Check.Ty}

theorem memberInputs (seen : VisitScan c n (.mk (.binary .in_ l r) s))
    (plain : c.wantAtRec c.unit s = none) :
    ∃ q : ScanCx, q.toCx = c ∧ ∃ k, AtTypeScan k c (n-2) l ∧
      (right q l r).run k q (n-2) = .ok () ∧
      (∀ m x, Failure.expected k q m x = .ok () → AtTypeScan k c m x) ∧
      (∀ m x, Failure.visit k q m (.value x) = .ok () → Scanned k c m (.value x)) := by
  obtain ⟨k,scan⟩ := seen.composite (by intro lit; cases lit)
  obtain ⟨q,same,job,expected,_⟩ := BodyRecords.contextOf c
  have ok := (job _ _ _).mpr scan
  obtain ⟨clean,room⟩ := Failure.valueSite ok
  rw [BodyLayout.MemberVisit.valueRun (s := s) clean room,BodyLayout.MemberVisit.run,
    show valueBudget q n s - 1 = n-2 by simp [valueBudget,Failure.charge,same,plain]; omega] at ok
  obtain ⟨_,lhs,rhs⟩ := splitRun ok
  exact ⟨q,same,k,(expected _ _ _).mp lhs,rhs,fun _ _ => (expected _ _ _).mp,
    fun _ _ => (job _ _ _).mp⟩

theorem memberBound {lo hi incl p u} (selected : roots st = .ok rs)
    (parent : ValuePath rs c (i+3+4) b
      (.mk (.binary .in_ l (.mk (.range lo hi incl) p)) s) w n)
    (seen : VisitScan c n (.mk (.binary .in_ l (.mk (.range lo hi incl) p)) s))
    (plain : c.wantAtRec c.unit s = none)
    (order : MemberOrder (i+3) b l (.mk (.range lo hi incl) p) j a t u hint)
    (pos : (x = lo ∧ z = u) ∨
      (x = hi ∧ ∃ v, (Check.exprAt i lo (some .int)).run u = .ok (v,z))) :
    VisitScan c (n-3) x := by
  obtain ⟨q,_,k,_,rhs,expected,_⟩ := memberInputs seen plain
  change (Right.range lo hi).run k q (n-2) = .ok () at rhs
  rw [Right.run] at rhs
  obtain ⟨_,low,high⟩ := splitRun rhs
  rw [show n-3 = n-2-1 by omega]
  refine intChild (n := n-2) (d := k) selected (.memberBound parent plain order pos)
    (parent.anchored.memberBound order pos) (expected _ _ ?_)
  rcases pos with ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact low
  · exact high

private theorem setWidth {u}
    (selected : roots st = .ok rs) (history : TypeHistory rs c)
    (path : ValuePath rs c i u r hint m) (order : MemberOrder i b l r j a t u hint)
    (ok : BodyLimits.site c r.sp = .ok ()) : bvAt c r.sp = none := by
  have checked : ∃ v out elem, (Check.exprAt i r hint).run u = .ok (v,out) ∧
      (hint = some (.set elem) ∨ (hint = none ∧ v.ty = .set elem)) := by
    cases order with
    | bits _ _ _ run | ints _ _ run | context _ _ _ run => exact ⟨_,_,_,run,.inl rfl⟩
    | container _ _ run ty _ => exact ⟨_,_,_,run,.inr ⟨rfl,ty⟩⟩
  obtain ⟨v,out,elem,run,ty⟩ := checked
  obtain ⟨_,raw,_,rfl,trace⟩ := traceExpr run
  obtain ⟨_,inner,_⟩ := trace.continuation
  obtain ⟨_,read,layout⟩ := (history path inner).layout (st := c.st)
    (path.innerRecording selected inner) ok (innerSlot inner)
  have eq : Front.lay c.st Front.layDepth raw.ty = Front.lay c.st Front.layDepth (.set elem) := by
    rcases ty with someTy | ⟨rfl,ty⟩
    · exact compatibleLayout (trace.accepts _ someTy)
    rw [trace.resultEq] at ty
    exact congrArg _ ty
  simp only [bvAt,read,Bind.bind,Option.bind,layout,eq]
  split
  · rename_i hit
    obtain ⟨_,bad,_⟩ := setLayout hit
    contradiction
  rfl

theorem container {u} (selected : roots st = .ok rs) (history : TypeHistory rs c)
    (parent : ValuePath rs c (i+4) b (.mk (.binary .in_ l r) s) w n)
    (seen : VisitScan c n (.mk (.binary .in_ l r) s))
    (plain : c.wantAtRec c.unit s = none) (order : MemberOrder i b l r j a t u hint)
    (interval : ∀ lo hi incl, r.k ≠ .range lo hi incl)
    (list : bvAt c l.sp ≠ none → ∀ x xs, r.k ≠ .set (x::xs)) :
    VisitScan c (if (bvAt c l.sp).isSome then n-3 else n-2) r := by
  obtain ⟨q,same,k,_,rhs,expected,value⟩ := memberInputs seen plain
  have path := VisitPath.container parent plain order interval list
  unfold right at rhs
  split at rhs
  · exact False.elim (interval _ _ _ (by assumption))
  split at rhs
  · rename_i bits
    rw [widthTest,same] at bits
    split at rhs
    · rename_i shape
      have miss : bvAt c l.sp = none := by
        exact Classical.byContradiction fun h => list h _ _ shape
      rw [miss] at bits
      rw [Right.run] at rhs
      obtain ⟨_,_,tail⟩ := splitRun rhs
      obtain ⟨⟨⟩,site,_⟩ := splitRun tail
      rw [same] at site
      rw [setWidth selected history path order site] at bits
      contradiction
    have scan := expected (n-2) r rhs
    have miss := setWidth selected history path order (expectedSlot scan)
    rw [miss] at bits
    cases h : bvAt c l.sp <;> rw [h] at bits
    · contradiction
    rw [show n-3 = n-2-1 by omega]
    exact regular scan (noShortcut scan miss)
  · rename_i no
    rw [widthTest,same] at no
    cases h : bvAt c l.sp <;> rw [h] at no
    · exact .value (value (n-2) r rhs)
    contradiction

theorem positive (seen : VisitScan c n x) : 0 < n := by
  by_cases lit : ScanLiteral x.k
  · cases seen with
    | value ok => exact (BodyRecords.valueRoom ok).2
    | expected _ room => exact room lit
  obtain ⟨_,ok⟩ := seen.composite lit
  exact (BodyRecords.valueRoom ok).2

/-- With a fixed-width probe the sibling's walk supplies room.
A range pays for its lower endpoint, and a nonempty set pays for
the first indexed entry even if that entry is an immediate literal. -/
theorem probe {u} (selected : roots st = .ok rs) (history : TypeHistory rs c)
    (parent : ValuePath rs c (i+4) b (.mk (.binary .in_ l r) s) w n)
    (seen : VisitScan c n (.mk (.binary .in_ l r) s))
    (plain : c.wantAtRec c.unit s = none) (order : MemberOrder i b l r j a t u hint) :
    VisitScan c (n-3) l := by
  obtain ⟨_,_,_,lhs,_⟩ := memberInputs seen plain
  rw [show n-3 = n-2-1 by omega]
  by_cases miss : bvAt c l.sp = none
  · exact regular lhs (noShortcut lhs miss)
  apply withRoom lhs
  suffices 0 < n-3 by omega
  by_cases interval : ∀ lo hi incl, r.k ≠ .range lo hi incl
  · by_cases list : ∀ x xs, r.k ≠ .set (x::xs)
    · have room := (container selected history parent seen plain order interval (fun _ => list)).positive
      cases h : bvAt c l.sp with
      | none => exact False.elim (miss h)
      | some => rw [h] at room; exact room
    simp only [Classical.not_forall] at list
    obtain ⟨x,xs,bad⟩ := list
    have eq := Classical.byContradiction bad
    obtain ⟨kind,p⟩ := r
    change kind = _ at eq
    subst kind
    obtain ⟨k,scan⟩ := seen.composite (by intro lit; cases lit)
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt seen.positive)
    have entry := membershipExpected (i := 0) (e := x) scan plain miss (by simp [List.zipIdx])
    have := ScanTrace.atTypeRoom entry
    omega
  simp only [Classical.not_forall] at interval
  obtain ⟨lo,hi,incl,bad⟩ := interval
  have eq := Classical.byContradiction bad
  obtain ⟨kind,p⟩ := r
  change kind = _ at eq
  subst kind
  obtain ⟨_,_,run⟩ := order.rangeRun
  obtain ⟨depth,_,_,rfl,trace⟩ := traceExpr run
  cases depth with
  | zero => have bad := trace.body; rw [Check.exprBodyAt] at bad; contradiction
  | succ d =>
    exact (memberBound (x := lo) (z := u) selected parent seen plain order (.inl ⟨rfl,rfl⟩)).positive

end Membership

/-- Exactly the negative probe at a committed return, with its original
checker depth. Neither expression budgets nor child scans are inputs. -/
def ReturnDispatch (rs : RequestRoots st) : Prop :=
  ∀ {c : Cx} {i b u n Γ x}, (∃ g model, Check.checkModel g model true = .ok st) →
    StmtPath rs x true (i+1) b [] (n+1) Γ c → Ordinary x →
    (Check.actionCallAt i x).run b = .ok (none,u) →
    directValue x.k ≠ true → Failure.boundKey c x = none

private theorem rootVisit {g model step r u}
    (selected : roots st = .ok rs) (scan : BodyLimits.scan st = .ok ())
    (negative : ReturnDispatch rs) (checked : Check.checkModel g model true = .ok st)
    (entry : BodyEntry.Entry rs step r b c (.graph g model))
    (pos : RootSite rs r b step i u x w n) : VisitScan c n x := by
  apply root selected scan entry pos
  intro action body probe ordinary other
  subst step
  cases pos with
  | returned shape =>
    exact negative (i := checkDepth-2) (n := 998) (Γ := fun _ => none)
      ⟨_,_,checked⟩ (.root (replayEntry checked entry) shape) ordinary probe other
  | guard shape =>
    obtain ⟨_,empty⟩ := body
    rw [shape] at empty
    cases empty

private theorem deeper (seen : VisitScan c n x) : VisitScan c.deeper n x :=
  move (c := c) rfl seen

set_option maxHeartbeats 1600000 in
/-- Project the selected walk by induction on the visit, with a single
return-dispatch proof shared by graph roots and statement suffixes. -/
theorem ofDispatch {actual} (selected : roots st = .ok rs) (scan : BodyLimits.scan st = .ok ())
    (negative : ReturnDispatch rs) (path : VisitPath rs c actual i b x w n) :
    VisitScan c n x := by
  have history := typeHistory selected scan
  induction path with
  | root checked entry pos => exact rootVisit selected scan negative checked entry pos
  | predicate site => exact .value ((canonical (d := 1000)).mp (site.path.scanned selected scan).tail)
  | returned site ordinary miss =>
    exact returned (d := 999) ordinary (site.path.scanned selected scan).tail
      (negative site.checked site.path ordinary miss)
  | guard site => exact statementGuard selected site
  | guardLet site =>
    exact .value ((canonical (d := 1000)).mp (site.path.scanned selected scan).matchGuard.1)
  | seqFilter parent plain enter ih => exact seqFilter selected parent ih plain enter
  | seqValue parent plain enter guard run layout visit ih =>
    exact seqValue selected parent ih plain enter guard run layout visit
  | ifGuard parent plain start run ih => exact ifGuard selected parent ih plain start run
  | ifElseTail _ plain wrapper _ _ ih => exact ifElseTail ih plain wrapper
  | ifThen _ plain _ _ _ pos ih => exact ifThen ih plain pos
  | blockChild _ plain _ pos ih => exact blockChild ih plain pos
  | stored parent plain field ih => exact stored selected parent ih plain field
  | item _ plain pos ih => exact item ih plain pos
  | argument parent plain pos run layout visit ih =>
    exact argument selected parent ih plain pos run layout visit
  | heldField _ _ _ _ _ direct | guarded _ _ _ _ _ _ direct => exact deeper direct
  | component parent plain ih => exact component selected parent ih plain
  | scrutinee _ plain ih => exact scrutinee ih plain
  | indexed _ plain ih => exact (indexed ih plain).1
  | indexKey parent plain base dom layout visit ih =>
    exact indexKey selected parent ih plain base dom layout visit
  | endpoint parent plain child ih => exact endpoint selected parent ih plain child
  | negated parent plain ih => exact negated selected parent ih plain
  | minus parent plain run other ih => exact minus selected parent ih plain run other
  | operand parent kind plain checked pos ih =>
    exact operand selected (history _) parent ih kind plain checked pos
  | compared parent kind plain order pos ih =>
    exact compared selected (history _) parent ih kind plain order pos
  | subset parent plain order pos _ _ ih =>
    exact deeper (compared selected (history _) parent ih (.inr rfl) plain order pos)
  | probe parent plain order ih => exact probe selected (history _) parent ih plain order
  | container parent plain order interval list ih =>
    exact container selected (history _) parent ih plain order interval list
  | memberBound parent plain order pos ih => exact memberBound selected parent ih plain order pos
  | typedPrefix parent kind plain _ ih | typedLeft parent kind plain _ _ ih =>
    exact (typedChain selected (history _) parent ih kind plain).1
  | typedRight parent kind plain _ _ ih | typedSibling parent kind plain _ ih =>
    exact (typedChain selected (history _) parent ih kind plain).2
  | typedOrder parent kind plain infer atomic order pos ih =>
    exact typedOrder selected (history _) parent ih kind plain infer atomic order pos
  | arithLeft parent kind chain plain left ih =>
    exact (arith selected (history _) parent ih kind chain plain left).1
  | arithRight parent kind chain plain left ih =>
    exact (arith selected (history _) parent ih kind chain plain left).2
  | logicLeft parent kind plain ordinary left ih =>
    exact (logic selected (history _) parent ih kind plain ordinary left).1
  | logicRight parent kind plain ordinary left ih =>
    exact (logic selected (history _) parent ih kind plain ordinary left).2
  | arm parent plain child schedule read input row scope seen run layout visit _ =>
    exact arm selected parent plain child schedule read input row scope seen run layout visit
  | getterReceiver _ _ _ seen _ => exact .value seen

open BodyHistory BodyStmt.Branches
open _root_.Surface.Check (St V)
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

/-- A statement path carries the action signature and the recording
address even when its translation environment is arbitrary. -/
theorem actionCaller {Γ ss} (path : StmtPath rs e true d b ss n Γ c) :
    c.st = st ∧ b.cur = c.unit ∧ b.within = some c.key ∧
    ∃ ps, st.callables.get? c.key = some (.action ps rs.state) := by
  generalize act : true = step at path
  induction path with
  | root entry _ =>
    subst step
    obtain ⟨_,_,_,unit,owner,_,_,entered,_⟩ := entry.block
    obtain ⟨final,u,key⟩ := requestedCaller entry.requested
    cases entered
    refine ⟨final,unit.trans u.symm,owner.trans (congrArg some key.symm),?_⟩
    rw [key]
    rcases entry.requested with ⟨_,hit,_⟩ | ⟨_,hit,_⟩ <;> exact ⟨_,hit⟩
  | suffix _ head move ih =>
    subst step
    obtain ⟨final,unit,owner,hit⟩ := ih
    have same := moveCaller move
    have key := congrArg Cx.key same
    have u := congrArg Cx.unit same
    simp only [caller] at key u
    rw [key,u]
    exact ⟨(congrArg Cx.st same).trans final,
      (((Pass.step _).stepStmtAt _).run (b := true) head).cur.trans unit,
      (stepStmtOwner head).trans owner,hit⟩

/-- Keep the actual prefix and the exit from this occurrence together.
A different visit to the same callable cannot supply either endpoint. -/
def ReturnBlock {g model} (h : History g model st) (c : Cx) (e : SExpr) (b z : St) : Prop :=
  ∃ j q ss pos start finish, At h j q ∧ q.sig.action = true ∧
    c.key = q.key ∧ q.start.cur = c.unit ∧ q.item.body = .mk ss e pos ∧
    Check.enter.run q.start = .ok ((),start) ∧ Before (checkDepth-1) start ss b [] ∧
    (checkBlock q.sig q.item).run q.start = .ok ((),finish) ∧
    Check.leave.run z = .ok ((),finish)

theorem returnBlock {Γ g model} (h : History g model st)
    (selected : roots st = .ok rs) (path : StmtPath rs e true d b [] n Γ c) :
    ∃ z, ReturnBlock h c e b z ∧ (Check.stepAt d e rs.state).run b = .ok ((),z) := by
  obtain ⟨_,unit,owner,_,hit⟩ := actionCaller path
  obtain ⟨rfl,j,q,ss,pos,start,atQ,act,body,entered,prev⟩ :=
    path.actionOccurrence h selected rfl
  have prefixOwner {a xs} (h : Before (checkDepth-1) start ss a xs) :
      a.within = some q.key := by
    induction h with
    | here => cases entered; exact atQ.owner
    | next _ head ih => exact (stepStmtOwner head).trans ih
  have key := Option.some.inj (owner.symm.trans (prefixOwner prev))
  rw [key] at hit
  have decl := (declarationPreservation selected atQ).callable
  rw [hit] at decl
  have result : q.sig.result = rs.state := by rw [← Option.some.inj decl]
  have home := (Pass.Safe.enter.run (b := true) entered).cur.symm.trans
    (prev.progress.cur.symm.trans unit)
  obtain ⟨finish,block,_⟩ := Log.afterBlock atQ
  have run := block
  rw [checkBlock,ite_eq_left act,result,body,Check.stepBlock,
    show checkDepth = (checkDepth-1)+1 from rfl,stepBlockRun] at run
  obtain ⟨_,z,entry,loop,leave⟩ := scopeRun run
  rw [entered] at entry
  cases entry
  exact ⟨z,⟨j,q,ss,pos,start,finish,atQ,act,key,home,body,entered,prev,block,leave⟩,
    prev.rest loop⟩

variable {g : Graph} {model : String} {h : History g model st} {u : St}
  {recv : Option SExpr} {args : List _root_.Surface.Arg} {k : String}

/-- The signature and the resolution log survive the suffix after the
return check. This is the statement interval without a pending step. -/
theorem ReturnBlock.interval (selected : roots st = .ok rs) (final : c.st = st)
    (block : ReturnBlock h c e b z) : Interval c b z := by
  obtain ⟨i,q,ss,pos,start,finish,atBlock,action,key,_,_,entered,prev,block,leave⟩ := block
  obtain ⟨_,run,retain⟩ := Calls.blockSignature selected atBlock action
  obtain ⟨_,block',after,_⟩ := Log.afterBlock atBlock
  rw [block] at block'; cases block'
  have mode := (show Log.Safe (checkBlock q.sig q.item) by unfold checkBlock; check_log).run block
  rw [checkBlock,ite_eq_left action,run] at block
  cases block
  constructor
  · constructor
    · rw [final]
      exact (Log.Safe.leave.run leave).toHistory.trans after
    · intro plain i
      rw [final,key]
      exact Log.noShadow selected atBlock (mode.mode.symm.trans
        ((Log.Safe.leave.run leave).mode.trans plain)) i
  · intro a left right k sig found
    rw [final]
    have before := Calls.Link.ofEffect ((Pass.Safe.enter.run entered).trans prev.progress.toEffect)
    exact retain (before.trans left) (right.trans (.ofEffect (Pass.Safe.leave.run leave))) found

/-- If the value check writes its callee, the retained signature is
a function. Only the checker modes and address are needed here. -/
theorem ReturnBlock.regular {Γ} (checked : Check.checkModel g model true = .ok st)
    (selected : roots st = .ok rs) (block : ReturnBlock h c e b z)
    (path : StmtPath rs e true (i+1) b [] n Γ c)
    (probe : (Check.actionCallAt i e).run b = .ok (none,u))
    (site : Calls.CallSite e s recv args)
    (expr : (Check.exprAt i e (some rs.state)).run u = .ok (y,z))
    (regular : ¬ Calls.MaySkip i u (some rs.state) e)
    (clear : Calls.Clear c s) (found : c.resAtRec c.unit s = some (.fn k)) :
    ∃ ps t, c.st.callables.get? k = some (.fn ps t) := by
  obtain ⟨final,unit,owner,_⟩ := actionCaller path
  have interval := block.interval selected final
  have recFlag := (VisitFacts.statement h selected path).recording.1
  have mode := BodySound.checkedModes.onPath ⟨_,_,checked⟩ selected path
  obtain ⟨_,cur,key,record,ordinary⟩ := probePreserves probe
  have pre := ((Pass.step i).actionCallAt e).run (b := true) probe
  obtain ⟨i,raw,a,body,⟨_,tag,note,read⟩,after,history⟩ :=
    Calls.callWrite (ordinary.trans mode) site regular expr
  have effect := ((Pass.step i).exprBodyAt _ _).run (b := true) body
  have write := Calls.written note (effect.record.trans (record.trans recFlag))
    (effect.cur.trans (cur.trans unit)) (fun _ => (exprBodyOwner body).trans (key.trans owner))
  have target := (interval.log.before history).dispatch write clear
  rw [found] at target
  have eq : tag = .fn k := by
    cases tag <;> try contradiction
    cases target; rfl
  obtain ⟨mid,ps,t,first,last,hit⟩ := read k eq
  exact ⟨ps,t,interval.fn (.ofEffect (pre.trans first)) (.ofEffect (last.trans after)) hit⟩

open BodyLimits.Occurrence BodyStmt.Sites

private abbrev watching (c : Cx) (s : Span) (k : String) (mode : Slots.Mode) :=
  BodyStmt.Ordinary.State ⟨⟨c.unit,s,k,true⟩,mode,false⟩

/-- Both resolution tables are protected at the same source span.
The specialized slot starts empty at entry. The ordinary slot uses
the declaration frame, including its recording mode. -/
structure Unwritten (c : Cx) (s : Span) (k : String) (a z : St) : Prop where
  mono : ¬ Hit c s k a → ¬ Hit c s k z
  plain : ∀ {mode}, watching c s k mode a → z.resAt.get? (c.unit,s.lo,s.hi) ≠ some (.fn k)

private theorem childrenClear {mode}
    (receiver : ∀ r, recv = some r → AtMost (resolution s) (visit n (.expr r)) 0)
    (arguments : ∀ x ∈ args, AtMost (resolution s) (argSites n x) 0)
    (path : Calls.Children recv args b z) :
    (¬ Hit c s k b → ¬ Hit c s k z) ∧
    (watching c s k mode b → watching c s k mode z) := by
  induction path with
  | refl => exact ⟨id,id⟩
  | receiver loc run =>
    have room := receiver _ loc
    exact ⟨fun early late => Sites.noChange (c := c) (sp := s) (k := k)
      ⟨_,_,_,_,_,_,⟨_,room⟩,run,early,late⟩,fun h =>
      ((BodyStmt.Ordinary.step _).exprAt _ _ (BodyStmt.Ordinary.child.expr fun _ => room) h run).1⟩
  | argument mem run =>
    have room := arguments _ mem
    exact ⟨fun early late => Sites.noChange (c := c) (sp := s) (k := k)
      ⟨_,_,_,_,_,_,⟨_,room⟩,run,early,late⟩,fun h =>
      ((BodyStmt.Ordinary.step _).exprAt _ _ (BodyStmt.Ordinary.child.expr fun _ => room) h run).1⟩
  | ensure run =>
    constructor
    · unfold Hit
      rw [Calls.Setup.ensure _ _ run]
      exact id
    · exact fun h => ((BodyStmt.Ordinary.step _).ensureMonoAt _ h run).1
  | trans _ _ left right =>
    exact ⟨fun h => right.1 (left.1 h),fun h => right.2 (left.2 h)⟩

theorem skippedReturn (site : Calls.CallSite e s recv args)
    (probe : (Check.actionCallAt i e).run b = .ok (none,u))
    (expr : (Check.exprAt i e (some rs.state)).run u = .ok (y,z))
    (skip : Calls.MaySkip i u (some rs.state) e) (allowed : ¬ Calls.Veto e)
    (room : AtMost (resolution s) (visit n (.expr e)) 1) : Unwritten c s k b z := by
  obtain ⟨receiver,argsClear⟩ := (callee site n).2 room
  obtain ⟨depth,raw,mid,rfl,trace⟩ := traceExpr expr
  have path : Calls.Children recv args b mid := by
    refine (Calls.probeChildren site skip probe).trans ?_
    have body := trace.body
    cases depth with
    | zero => rw [Check.exprBodyAt] at body; contradiction
    | succ depth =>
      cases depth with
      | zero => cases site <;> rw [Check.exprBodyAt.eq_def] at body <;> cases body
      | succ depth =>
        apply Calls.builtinChildren site skip _ body
        rintro _ _ _ rfl
        exact allowed
  obtain ⟨plain,mono⟩ := Calls.wrapperTables trace
  constructor
  · unfold Hit
    rw [mono]
    exact (childrenClear (c := c) (k := k) (mode := Slots.Mode.ofState b) receiver argsClear path).1
  · intro mode h
    rw [plain]
    exact ((childrenClear receiver argsClear path).2 h).stored rfl

theorem Unwritten.prefix {ss}
    (safe : Unwritten c s k b z) (prev : Before d a ss b [])
    (room : ∀ x ∈ ss, AtMost (resolution s) (Slots.statements n x) 0) :
    Unwritten c s k a z := by
  have advance {t xs mode} (pre : Before d a ss t xs)
      (initial : watching c s k mode a) : watching c s k mode t := by
    induction pre with
    | here => exact initial
    | next pre head ih =>
      obtain ⟨_,eq⟩ := Sites.preceding pre
      exact ((BodyStmt.Ordinary.step d).stepStmtAt _ (BodyStmt.Ordinary.child.stmt fun _ =>
        room _ (by rw [eq]; simp)) ih head).1
  refine ⟨fun early => safe.mono ?_,fun start => safe.plain (advance prev start)⟩
  intro hit
  obtain ⟨pre,eq,change⟩ := Sites.earlier (c := c) (sp := s) (k := k) prev
  rw [List.append_nil] at eq
  exact Sites.noChange (change early hit n (by rw [← eq]; exact room))

/-- The returned call consumes the unique source occurrence. Its
children and the preceding action statements cannot have supplied
a function target if the built-in skipped its own write. -/
theorem ReturnBlock.silent (selected : roots st = .ok rs) (finalState : c.st = st)
    (block : ReturnBlock h c e b z)
    (site : Calls.CallSite e s recv args)
    (probe : (Check.actionCallAt i e).run b = .ok (none,u))
    (expr : (Check.exprAt i e (some rs.state)).run u = .ok (y,z))
    (skip : Calls.MaySkip i u (some rs.state) e) (allowed : ¬ Calls.Veto e) :
    c.resAtRec c.unit s ≠ some (.fn k) := by
  obtain ⟨ph⟩ := phases h
  obtain ⟨j,q,ss,loc,start,finish,atQ,action,key,unit,body,entered,prev,run,leave⟩ := block
  obtain ⟨v,pos,hit⟩ := Option.bind_eq_some_iff.mp atQ.position
  have mem := List.mem_of_getElem? pos
  have row := Slots.lines ph (Pass.unique (BodyLimits.roots_distinctDeclarations selected)) mem
  have home : c.unit = Slots.home v.job :=
    unit.symm.trans ((Log.visitLog (h.completed v mem)).block _ hit).1
  have src := row.source
  have lt := row.unit
  rw [← (row.block _ hit).2.1] at src
  rw [← home] at src lt
  have inj := BodyLimits.roots_spanInjective selected
  have paid : AtLeast (resolution s) (Slots.bodySites q.item) 1 := by
    rw [Slots.bodySites,body,show checkDepth = (checkDepth-1)+1 from rfl,Slots.blockSites]
    exact AtLeast.seq (many fun _ => Sites.stmt) (callee site _).1
  have room := Sites.source (k := resolution s) inj lt src
  rw [Slots.bodySites,body,show checkDepth = (checkDepth-1)+1 from rfl,Slots.blockSites] at room
  obtain ⟨before,tail⟩ := room.split (many fun _ => Sites.stmt) (callee site _).1
  have keep : Unwritten c s k start z :=
    (skippedReturn site probe expr skip allowed tail).prefix prev (before.each fun _ => Sites.stmt)
  have ordinary : st.resAt.get? (c.unit,s.lo,s.hi) ≠ some (.fn k) := by
    refine Sites.noOrdinary selected ph atQ action unit paid (Sites.outside inj lt src paid) ?_
    intro mode endState entry checked _
    rw [run] at checked; cases checked
    have first := (BodyStmt.Ordinary.Safe.enter entry entered).1
    cases leave
    exact keep.plain first
  have mono : st.monoRes.get? (c.key,c.unit,s.lo,s.hi) ≠ some (.fn k) := by
    obtain ⟨empty,same⟩ := Log.blockBoundary selected atQ run
    intro final
    rw [key,same] at final
    have late : Hit c s k z := by
      unfold Hit
      rw [key]
      cases leave
      exact final
    refine keep.mono ?_ late
    unfold Hit
    rw [key]
    cases entered
    rw [empty]
    simp
  unfold Cx.resAtRec
  rw [finalState]
  cases eq : st.monoRes.get? (c.key,c.unit,s.lo,s.hi) with
  | none => exact ordinary
  | some r => rw [eq] at mono; exact mono

/-- A missed checker action probe at an ordinary return cannot send
the selected scanner down an action invocation. -/
theorem returnDispatch (selected : roots st = .ok rs) (scan : BodyLimits.scan st = .ok ()) :
    ReturnDispatch rs := by
  intro c i b u n Γ x checked path ordinary miss _
  by_cases has : ∃ sp recv args, Calls.CallSite x sp recv args
  · obtain ⟨sp,recv,args,site⟩ := has
    obtain ⟨g,model,ok⟩ := checked
    obtain ⟨history⟩ := checkedHistory ok
    obtain ⟨z,block,run⟩ := returnBlock history selected path
    obtain ⟨v,expr⟩ := returnedValue ordinary miss run
    have final := (actionCaller path).1
    have pureCall : ∀ k, c.resAtRec c.unit sp = some (.fn k) →
        ∃ ps t, c.st.callables.get? k = some (.fn ps t) := by
      intro k found
      obtain ⟨clear,allowed⟩ := clean site (path.scanned selected scan).tail
      by_cases skip : Calls.MaySkip i u (some rs.state) x
      · exact (block.silent selected final site miss expr skip (allowed found) found).elim
      · exact block.regular ok selected path miss site expr skip clear found
    have key := (site.value ⟨_,_,ok⟩ selected final pureCall).1
    cases site <;> exact key
  · exact noKey (c := c) has

/-- The selected scan covers every checked visit at its actual budget,
including reordered children and ordinary returns after a probe. -/
theorem scans (selected : roots st = .ok rs) (scan : BodyLimits.scan st = .ok ())
    (scope : Cx) : ScanTrace rs scope :=
  trace fun path => ofDispatch selected scan (returnDispatch selected scan) path

end VisitScan

open _root_.Surface.Check (St V)
open TypedTLA
variable {st b z : St} {rs : RequestRoots st} {c : Cx} {w : Option Check.Ty}
  {d n : Nat} {s : Span}

/-- Use the statement lane's block translation at the actual scan
depth, leaving only the checked suffix children to the expression IH. -/
theorem BodyUse.nestedTerm {Φ : FnTyEnv} {Γ : TyEnv} {τ : Ty} {p ss tail raw mid result}
    (here : BodyUse rs (d+1) b (.mk (.block (.mk ss tail p)) s) w raw mid result z (n+1) Φ Γ c τ)
    (plain : c.wantAtRec c.unit s = none)
    (children : ∀ i, Nested.Inputs c Γ n (i+1) (d-1) b w (.mk ss tail p) τ) :
    ∃ term, tr (n+1) Φ Γ c (.mk (.block (.mk ss tail p)) s) = .ok ⟨τ,term⟩ := by
  have seen := (VisitScan.scans here.selected here.scan c).visits here.path
  obtain ⟨i,q,same,pass⟩ := seen.nestedScan plain here.path.unmet
  have run := here.finish.body
  rw [Check.exprBodyAt.eq_def] at run
  change (Check.blockAt d (.mk ss tail p) w).run b = .ok (raw,mid) at run
  have frame : Frame c.st b Γ c := here.finalState.symm ▸ here.toFrame
  have layout : Front.lay c.st Front.layDepth raw.ty = some τ := by
    rw [here.finalState]
    exact (here.finish.layout st Front.layDepth).symm.trans here.layout
  obtain ⟨_,term⟩ := Nested.block frame run layout same pass (children i)
  rw [here.functions]
  exact ⟨_,valueBlock p s plain term⟩

section NestedBindings
variable {Γ : TyEnv} {e : SExpr} {v : V}

/-- A pattern can see the intrinsic slot even when expectedV changed
the checker result. Use the full nested check to recover component
compatibility, which tuple binding needs in addition to layout. -/
theorem Enclosed.bindingRead {g model}
    (atSite : Enclosed rs c d b e w)
    (checked : Check.checkModel g model true = .ok st)
    (selected : roots st = .ok rs) (frame : Frame st b Γ c)
    (run : (Check.exprAt d e w).run b = .ok (v,z)) :
    ∃ raw, c.checkTy e.sp = .ok raw ∧ Check.compatible raw v.ty = true := by
  obtain ⟨history⟩ := BodyHistory.checkedHistory checked
  obtain ⟨_,_,_,_,root,lift⟩ := atSite.lift
  obtain ⟨state,_,q,_,saved⟩ := root.committed history selected (lift (.here run))
  obtain ⟨_,unit,owner,_⟩ := exprPreserves run
  have key : c.key = q.key := Option.some.inj ((owner.trans frame.owner).symm.trans saved.owner)
  have keep := (saved.full run).survives state (unit.trans frame.unit).symm key
  obtain ⟨t,read,compat,_⟩ := TypeWrite.agreement run frame.recording keep
  exact ⟨t,by rw [Cx.checkTy,read]; rfl,compat⟩

/-- Destructuring wrappers read the block result in the scope before
the pattern. Only the recording caller has to agree with the tail. -/
theorem Enclosed.tailRead {g model cx τ}
    (atSite : Enclosed rs c d b e w)
    (checked : Check.checkModel g model true = .ok st)
    (selected : roots st = .ok rs) (frame : Frame st b Γ c)
    (run : (Check.exprAt d e w).run b = .ok (v,z))
    (layout : Front.lay st Front.layDepth v.ty = some τ)
    (same : caller cx = caller c) : cx.tyAt e.sp = .ok τ := by
  obtain ⟨raw,read,compat⟩ := atSite.bindingRead checked selected frame run
  have lay : Front.lay c.st Front.layDepth raw = some τ := by
    rw [frame.finalState,compatibleLayout compat,layout]
  change (caller cx).tyAt e.sp = .ok τ
  rw [same]
  change c.tyAt e.sp = .ok τ
  rw [Cx.tyAt,read]
  simp [Cx.lay,lay,Bind.bind,Except.bind]
  rfl

end NestedBindings

/-- A non-name initializer in a nested value block gives the same
total pattern transition as a statement binding. Keep the exact
temporary environment for the induction over the remaining statements. -/
theorem Frame.nestedPattern {Γ : TyEnv} {Φ : FnTyEnv} {p : _root_.Surface.Pattern} {t raw o σ j}
    {e : SExpr} {ann : BodyStmt.Ann} {q : Cx}
    (frame : Frame st b Γ c) (fresh : MatchScope c) (slots : TupleTargets c)
    (off : b.structLets = false) (pat : (Check.letPatternAt d p t o).run b = .ok ((),z))
    (complex : ¬ Simple p) (read : c.checkTy e.sp = .ok raw)
    (compat : Check.compatible raw t = true) (layout : Front.lay c.st Front.layDepth t = some σ)
    (seen : pattern q true (j+2) raw p = .ok ()) :
    ∃ r, PatternChild Φ c (j+2) p raw σ r ∧
      let Δ := Γ.extend (c.temp "l") σ
      BodyStmt.Ready r.lets Δ ∧ Frame st z (letEnv r.lets Δ) r.cx ∧
      Move Γ c j z false (.let_ p ann e s) 2 (letEnv r.lets Δ) r.cx := by
  have start : BodyStmt.Frame b Γ c := ⟨frame.unit,frame.owner,fresh.active,frame.recording,frame.scope⟩
  have lay := (compatibleLayout compat).trans layout
  have found : ∃ r, PatternChild Φ c (j+2) p raw σ r ∧
      BodyStmt.Ready r.lets (Γ.extend (c.temp "l") σ) ∧
      BodyStmt.Frame z (letEnv r.lets (Γ.extend (c.temp "l") σ)) r.cx := by
    rcases complexBinding off pat complex with ⟨sp,rfl,rfl⟩ | ⟨ps,sp,rfl⟩
    · obtain ⟨r,ok,resume⟩ := start.singleBinding (Φ := Φ) (j := j+1) (raw := raw)
        (o := .none) (p := .mk .wild sp) (bound := false) (name := "_")
        fresh.separate fresh.spare (.inl ⟨rfl,sp,rfl,rfl⟩) layout
      exact ⟨r,ok,resume Γ (fun _ _ => rfl)⟩
    · obtain ⟨r,ok,resume⟩ := TupleLet.binding (Φ := Φ) (bound := false) start
        fresh.separate fresh.spare slots pat compat lay seen
      exact ⟨r,ok,resume Γ (fun _ _ => rfl)⟩
  obtain ⟨r,ok,ready,post⟩ := found
  have ordinary := (((BodyHistory.Pass.step d).letPatternAt _ _ _).run (b := true) pat).staticOnly.trans frame.ordinary
  exact ⟨r,ok,ready,⟨post.scope,(congrArg Cx.st (bindingCaller ok.matched)).trans frame.finalState,
    post.unit,post.owner,post.recording,ordinary⟩,
    .pattern complex (by intro h; contradiction) read lay ok.matched ok.total⟩

/-- The terminal visit supplies both the statement child and the
result read needed by every enclosing destructuring wrapper. -/
theorem NameChildren.terminal {src : Cx} {Γ : TyEnv} {Φ : FnTyEnv} {tail : SExpr} {i depth : Nat} {σ : Ty}
    {v : V} (children : NameChildren rs depth d Φ c b [] tail w n)
    (smaller : d ≤ depth) (site : Enclosed rs c d b tail w)
    (start : Frame st b Γ c) (run : (values d w [] tail).run b = .ok (v,z))
    (layout : Front.lay st Front.layDepth v.ty = some σ) :
    Nested.Children src d i w tail σ [] b Γ c n ∧
      ∀ cx, caller cx = caller c → cx.tyAt tail.sp = .ok σ := by
  obtain ⟨path,_,steps⟩ := children .tailValue
  have go := steps Γ
  obtain ⟨g,model,checked⟩ := path.checkedModel
  simp only [values,List.forIn_nil,pure_bind] at run
  refine ⟨?_,fun _ same => site.tailRead checked go.selected start run layout same⟩
  intro q result out _ check _ _ _
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj (run.symm.trans check))
  rw [← go.functions]
  exact go.child smaller path start run (fun _ _ _ _ => layout)

/-- Project annotation and conversion checks at any let, including
the statement after a tuple binding. The scan's declaration source
must be retained in addition to the underlying translation context. -/
theorem VisitScan.initializerReads {ss tail p}
    (block : Scanned (d+1) c n (.block false (.mk ss tail p))) :
    NameReads c ss := by
  have context : ∃ q : ScanCx, Failure.visit (d+1) q n (.block false (.mk ss tail p)) = .ok () ∧
      q.toCx = c ∧ ∀ te e t, Failure.Fits q false te e t →
        AtDeclaration c te t ∧ PlainReplay c te e t := by
    refine ⟨_,block,rfl,?_⟩
    rintro te e t ⟨src,z,found,checked,replay⟩
    exact ⟨⟨src,z,found,checked⟩,replay⟩
  obtain ⟨q,walk,same,decl⟩ := context
  obtain ⟨_,_,rest⟩ := splitRun walk
  change Failure.suffix d q n false ss tail = .ok () at rest
  intro pat te e sp mem
  obtain ⟨pre,post,rfl⟩ := List.append_of_mem mem
  obtain ⟨⟨_,accepted,rhs,_⟩,_⟩ :=
    VisitScan.bindingHead (BodyLayout.suffixAfter (xs := pre) rest)
  cases accepted with
  | @some _ t fit =>
    obtain ⟨source,read⟩ := decl _ _ _ fit.1
    refine ⟨t,source,read,?_⟩
    intro nested plain src hit
    have nat := (Bool.and_eq_true_iff.mp nested).2
    simp only [Failure.rhs,nat,↓reduceIte,Failure.destinationRun] at rhs
    rw [same,ite_eq_left (by simp [nested,plain])] at rhs
    simp only [typed,hit] at rhs
    obtain ⟨_,ok,_⟩ := splitRun rhs
    exact ⟨c,ok⟩

/-- Recover the site before selecting a visit. An immediate operand
still pays for its type check even if the scanner skipped the value. -/
theorem VisitScan.initializerSite {q : ScanCx} {i p ann e ss tail}
    (fresh : c.met = none) (same : q.toCx = scanCx { c with met := none })
    (walk : Failure.suffix i q n false (.let_ p ann e s :: ss) tail = .ok ()) :
    BodyLimits.site c e.sp = .ok () := by
  obtain ⟨⟨w,_,rhs,_⟩,_⟩ := VisitScan.bindingHead walk
  have ok : BodyLimits.site q e.sp = .ok () := by
    have value (pass : Failure.visit i q (n-2) (.value e) = .ok ()) :
        BodyLimits.site q e.sp = .ok () := by
      cases i with
      | zero => contradiction
      | succ => exact (Failure.valueSite pass).1
    cases w with
    | none => exact value rhs
    | some t =>
      unfold Failure.rhs at rhs
      simp only at rhs
      split at rhs
      · exact BodyStmt.expectedSite (BodyRecords.destinationExpected rhs)
      · exact value rhs
  have eq : scanCx { c with met := none } = scanCx c := by simp [scanCx,caller,fresh]
  rw [same,eq,VisitScan.normalSite] at ok
  exact ok

private theorem initializerSlot {raw} (read : c.checkTy s = .ok raw) :
    c.tyAtRec c.unit s = some raw := by
  unfold Cx.checkTy at read
  split at read <;> try contradiction
  cases read
  assumption

/-- Determine the translation cost from the replayed hint and
the committed slot, before requesting the recursive value visit. -/
theorem NameReads.route {p e ann ss raw} {v : V}
    (reads : NameReads c (.let_ p ann e s :: ss))
    (replay : BodyStmt.Replay c ann e w)
    (run : (Check.exprAt d e w).run b = .ok (v,z))
    (read : c.checkTy e.sp = .ok raw)
    (compat : Check.compatible raw v.ty = true)
    (seen : BodyLimits.site c e.sp = .ok ()) :
    ∃ extra, NameRoute c e ann extra := by
  obtain _ | te := ann
  · exact ⟨_,.direct (by intro te t h; contradiction)⟩
  obtain ⟨t,_,hit,_⟩ := reads (List.mem_cons_self ..)
  by_cases nat : mentionsNat t = true
  case neg =>
    refine ⟨_,.direct ?_⟩
    intro other t' same found
    cases same
    unfold PlainReplay at hit found
    cases Option.some.inj (hit.symm.trans found)
    exact Bool.eq_false_iff.mpr nat
  have eq := BodyStmt.replayRead (c := c) hit
  simp only [BodyStmt.Replay,Option.mapM_some,eq] at replay
  change Except.ok (ε := String) (some t) = .ok w at replay
  cases replay
  obtain ⟨_,_,_,rfl,trace⟩ := traceExpr run
  have slot := initializerSlot read
  obtain ⟨τ,lay⟩ := siteLayout seen slot
  have dest : Front.lay c.st Front.layDepth t = some τ := by
    rw [← trace.expectedLayout,← compatibleLayout compat,lay]
  exact ⟨_,.destination hit nat dest
    (by unfold RecordedLayout; rw [slot]; exact lay)⟩

/-- Replay an initializer at its actual checker input. The committed
read fixes the cost before the recursive call. The translated child
uses the checked hint, even when the recorded raw type differs. -/
theorem NameChildren.initializer {Γ : TyEnv} {Φ : FnTyEnv} {p ann e ss tail depth hint}
    {v : V} {a : St}
    (children : NameChildren rs depth d Φ c b (.let_ p ann e s :: ss) tail w n)
    (smaller : d ≤ depth) (start : Frame st b Γ c)
    (annotation : (ann.mapM (Check.tyAt d)).run b = .ok (hint,a))
    (run : (Check.exprAt d e hint).run a = .ok (v,z))
    (atSite : Enclosed rs c d a e hint)
    (checked : ∃ g model, Check.checkModel g model true = .ok st)
    (selected : roots st = .ok rs)
    (reads : NameReads c (.let_ p ann e s :: ss))
    (replay : BodyStmt.Replay c ann e hint)
    (seen : BodyLimits.site c e.sp = .ok ()) :
    Frame st z Γ c ∧ MatchScope c ∧ TupleTargets c ∧
      (∃ raw, c.checkTy e.sp = .ok raw ∧ Check.compatible raw v.ty = true) ∧
      ∃ σ, BodyStmt.LetChild .empty Γ c (n-1) e hint v.ty σ := by
  obtain ⟨g,model,modelOK⟩ := checked
  have current := start.transport (annotationPreserves annotation)
  obtain ⟨raw,read,compat⟩ := atSite.bindingRead modelOK selected current run
  obtain ⟨extra,route⟩ := reads.route replay run read compat seen
  obtain ⟨visit,_,steps⟩ := children (.rhs route annotation)
  have go := steps Γ
  refine ⟨current.transport (exprPreserves run),visit.matchScope,visit.tupleTargets,⟨_,read,compat⟩,?_⟩
  have slot := initializerSlot read
  obtain ⟨σ,layout⟩ := siteLayout seen slot
  have record : RecordedLayout c e.sp σ := by unfold RecordedLayout; rw [slot]; exact layout
  have ty : Front.lay c.st Front.layDepth v.ty = some σ := (compatibleLayout compat).symm.trans layout
  have ready := go.ready (τ := σ) smaller visit current run (fun _ _ _ _ => start.finalState ▸ ty)
  obtain ⟨other,same,child⟩ := route.child (v := v) reads ty record ready
  unfold BodyStmt.Replay at same replay
  cases Except.ok.inj (same.symm.trans replay)
  have room := (go.budget visit).2.1
  rw [go.functions,show n-2-extra+extra+1 = n-1 by omega] at child
  exact ⟨_,child⟩

/-- The nested type checker runs in the callable's substitution and
receiver context. Replay uses the final cache after the annotation. -/
theorem NameReads.replay {p ann e ss entry} {a : St}
    (reads : NameReads c (.let_ p ann e s :: ss))
    (start : BodyEntry.entryAt c.st c.key = .ok entry)
    (unit : b.cur = c.unit) (sub : b.tySubst = entry.tySubst) (self : b.selfTy? = entry.selfTy?)
    (tables : BodyStmt.Log.indexes true c.st = BodyStmt.Log.indexes true b)
    (run : (ann.mapM (Check.tyAt d)).run b = .ok (w,a))
    (later : Annotation.Caches a c.st) :
    BodyStmt.Replay c ann e w := by
  cases ann with
  | none =>
    cases run
    rfl
  | some te =>
    obtain ⟨t,⟨source,finish,src,checked⟩,hit,_⟩ := reads (List.mem_cons_self ..)
    rw [Option.mapM_some,← bind_pure_comp] at run
    obtain ⟨ty,_,check,ret⟩ := BodyHistory.bindRun run
    cases ret
    change (do
      let start ← (BodyEntry.entryAt c.st c.key).toOption
      guard (start.cur == c.unit && start.within == some c.key)
      return { c.st with tySubst := start.tySubst, selfTy? := start.selfTy?,
                         within := start.within, inMono := start.inMono, synthetic := start.synthetic }
      : Option St) = some source at src
    rw [start] at src
    simp only [Except.toOption,Option.bind_eq_bind,Option.bind_some] at src
    generalize eq : (guard (entry.cur == c.unit && entry.within == some c.key) : Option Unit) = test at src
    cases test <;> cases src
    have same : ty = t := by
      refine (Annotation.checked check).agree (f := checkDepth) (s := b) rfl ?_ check checked ?_
      · exact Annotation.contextEq tables unit.symm sub.symm self.symm
      · exact later.trans ⟨.same rfl rfl rfl rfl rfl rfl rfl,fun _ _ h => h⟩
    subst ty
    have found := BodyStmt.replayRead (c := c) hit
    simp [BodyStmt.Replay,Option.mapM,found]
    rfl

/-- Enter the nested scope before any annotation or binding. -/
theorem VisitPath.enterScope {actual e a}
    (path : VisitPath rs c actual d b e w n) (selected : roots st = .ok rs)
    (enter : Check.enter.run b = .ok ((),a)) : CallableScope st c.key a :=
  (CallableScope.steps st c.key).enter (path.callableScope selected) enter

/-- Tuple destructuring can introduce several locals. The statement
move preserves the caller key, and the checker retains its type scope. -/
theorem CallableScope.afterLet {p ann e Γ j cost Δ next}
    (scope : CallableScope st c.key b)
    (head : (BodyStmt.binding d (.let_ p ann e s)).run b = .ok ((),z))
    (move : Move Γ c j z false (.let_ p ann e s) cost Δ next) :
    CallableScope st next.key z := by
  have key := congrArg Cx.key (moveCaller move)
  change next.key = c.key at key
  rw [key]
  exact (CallableScope.steps st c.key).binding _ _ scope head

/-- Use the propagated callable scope at this initializer. The
remaining cache interval starts immediately after its annotation. -/
theorem NameReads.scopedReplay {p ann e ss Γ}
    (reads : NameReads c (.let_ p ann e s :: ss))
    (scope : CallableScope st c.key b) (frame : Frame st b Γ c)
    (run : (ann.mapM (Check.tyAt d)).run b = .ok (w,z))
    (later : Annotation.Caches z st) :
    BodyStmt.Replay c ann e w := by
  obtain ⟨entry,start,sub,self,tables⟩ := scope
  rw [← frame.finalState] at start tables later
  exact reads.replay start frame.unit sub self tables run later

/-- Restrict the induction hypotheses to the suffix at the actual
post-binding state, matcher scope and remaining fuel. -/
theorem NameChildren.afterLet {Γ Δ next cost Φ tail depth ss p ann e}
    (children : NameChildren rs depth d Φ c b (.let_ p ann e s :: ss) tail w n)
    (head : (binding d (.let_ p ann e s)).run b = .ok ((),z))
    (move : Move Γ c (n-3) z false (.let_ p ann e s) cost Δ next) :
    NameChildren rs depth d Φ next z ss tail w (n-cost) :=
  fun pos => children (.later head move pos)

/-- The declaration source and conversion slots are caller reads.
Pattern locals cannot change the annotations of subsequent lets. -/
theorem NameReads.afterLet {Γ Δ next cost j ss p ann e}
    (reads : NameReads c (.let_ p ann e s :: ss))
    (move : Move Γ c j z false (.let_ p ann e s) cost Δ next) :
    NameReads next ss := by
  change NameReads (caller next) ss
  rw [moveCaller move]
  exact fun mem => reads (List.mem_cons_of_mem _ mem)

/-- Carry a checked non-name initializer into the continuation.
Its matcher ran at n-1, and the next block runs at n-2. -/
theorem NameChildren.afterPattern {Γ Φ tail depth ss p ann e j a t o raw σ}
    (children : NameChildren rs depth d Φ c b (.let_ p ann e s :: ss) tail w (j+3))
    (head : (binding d (.let_ p ann e s)).run b = .ok ((),z))
    (frame : Frame st a Γ c) (fresh : MatchScope c) (slots : TupleTargets c)
    (off : a.structLets = false) (pat : (Check.letPatternAt d p t o).run a = .ok ((),z))
    (complex : ¬ Simple p) (read : c.checkTy e.sp = .ok raw)
    (compat : Check.compatible raw t = true) (layout : Front.lay c.st Front.layDepth t = some σ)
    {q : Cx} (seen : pattern q true (j+2) raw p = .ok ()) :
    ∃ r, PatternChild .empty c (j+2) p raw σ r ∧
      let Δ := Γ.extend (c.temp "l") σ
      BodyStmt.Ready r.lets Δ ∧ Frame st z (letEnv r.lets Δ) r.cx ∧
      Move Γ c j z false (.let_ p ann e s) 2 (letEnv r.lets Δ) r.cx ∧
      NameChildren rs depth d Φ r.cx z ss tail w (j+1) := by
  obtain ⟨r,child,ready,post,step⟩ := frame.nestedPattern (Φ := .empty) (ann := ann)
    (s := s) fresh slots off pat complex read compat layout seen
  exact ⟨r,child,ready,post,step,children.afterLet head step⟩

/-- Every initializer and the tail have a committed checker position,
including before the scanner's destination cost is known. -/
def LetSites (rs : RequestRoots st) (c : Cx) (d : Nat) (b : St)
    (ss : List SStmt) (tail : SExpr) (w : Option Check.Ty) : Prop :=
  ∀ {a e t}, LetPosition d tail w b ss a e t → Enclosed rs c d a e t

theorem Anchored.letSites {ss tail p a}
    (parent : Anchored rs c (d+4) b (.mk (.block (.mk ss tail p)) s) w)
    (enter : Check.enter.run b = .ok ((),a)) :
    LetSites rs c d a ss tail w :=
  fun pos => parent.letPosition enter pos

theorem LetSites.afterLet {Γ Δ next cost j ss p ann e tail}
    (sites : LetSites rs c d b (.let_ p ann e s :: ss) tail w)
    (head : (binding d (.let_ p ann e s)).run b = .ok ((),z))
    (move : Move Γ c j z false (.let_ p ann e s) cost Δ next) :
    LetSites rs next d z ss tail w :=
  fun pos => (sites (.later head pos)).scope (moveCaller move)

/-- Use the committed checker position and the suffix scan before
selecting the recursive visit. The cache interval begins just after
the checked annotation, before the initializer itself runs. -/
theorem LetSites.initializer {Γ Φ p ann e ss tail depth hint a i} {v : V} {q : ScanCx}
    (sites : LetSites rs c d b (.let_ p ann e s :: ss) tail w)
    (children : NameChildren rs depth d Φ c b (.let_ p ann e s :: ss) tail w n)
    (smaller : d ≤ depth) (start : Frame st b Γ c)
    (annotation : (ann.mapM (Check.tyAt d)).run b = .ok (hint,a))
    (run : (Check.exprAt d e hint).run a = .ok (v,z))
    (checked : ∃ g model, Check.checkModel g model true = .ok st)
    (selected : roots st = .ok rs)
    (reads : NameReads c (.let_ p ann e s :: ss))
    (scope : CallableScope st c.key b) (later : Annotation.Caches a st)
    (fresh : c.met = none) (same : q.toCx = scanCx { c with met := none })
    (walk : Failure.suffix i q n false (.let_ p ann e s :: ss) tail = .ok ()) :
    BodyStmt.Replay c ann e hint ∧ Frame st z Γ c ∧ MatchScope c ∧ TupleTargets c ∧
      (∃ raw, c.checkTy e.sp = .ok raw ∧ Check.compatible raw v.ty = true) ∧
      ∃ σ, BodyStmt.LetChild .empty Γ c (n-1) e hint v.ty σ := by
  have replay := reads.scopedReplay scope start annotation later
  exact ⟨replay,children.initializer smaller start annotation run (sites (.rhs annotation))
    checked selected reads replay (VisitScan.initializerSite fresh same walk)⟩

section LetCaches
open BodyHistory
open BodyHistory.Pass (step)
open _root_.Surface.Check (St V)
variable {a : St} {ss : List SStmt} {tail : SExpr} {v : V} {t : Option Check.Ty} {e : SExpr}

/-- Bindings after a selected RHS may allocate additional generic
instances. Both lookup caches retain the entries already installed. -/
theorem valueCaches (run : (values d w ss tail).run b = .ok (v,z)) : Annotation.Caches b z :=
  let post := ExitHistory.values run
  ⟨post.toTables,post.instances⟩

theorem LetPosition.caches (pos : LetPosition d tail w b ss a e t)
    (run : (values d w ss tail).run b = .ok (v,z)) : Annotation.Caches a z := by
  induction pos with
  | tailValue => exact valueCaches run
  | rhs read =>
    obtain ⟨_,head,rest⟩ := valuesCons run
    obtain ⟨_,_,⟨_,_,_,ann,expr,_,pat⟩⟩ := rhsRun head
    rw [read] at ann
    cases ann
    have h := step d
    have log := Log.step d
    have rhs := Annotation.Caches.checked (h.exprAt _ _) (log.exprAt _ _) expr
    have bind := Annotation.Caches.checked (h.letPatternAt _ _ _) (log.letPatternAt _ _ _) pat
    exact rhs.trans (bind.trans (valueCaches rest))
  | later head _ ih =>
    obtain ⟨_,first,rest⟩ := valuesCons run
    rw [head] at first
    cases first
    exact ih rest

theorem LetPosition.blockCaches {p start} (pos : LetPosition d tail w b ss a e t)
    (enter : Check.enter.run start = .ok ((),b))
    (run : (Check.blockAt (d+1) (.mk ss tail p) w).run start = .ok (v,z)) :
    Annotation.Caches a z := by
  rw [blockRun] at run
  obtain ⟨_,_,entered,loop,exit⟩ := scopeRun run
  rw [enter] at entered
  cases entered
  obtain ⟨_,_,body,last⟩ := bindRun loop
  cases last
  exact (pos.caches body).trans (.checked Pass.Safe.leave Log.Safe.leave exit)

end LetCaches

/-- Join the checked position's suffix to the enclosing block's
exit. This includes the complete interval from annotation to model. -/
theorem BodyUse.letCaches {Φ Γ τ p ss tail raw mid result a u e t}
    (here : BodyUse rs (d+2) b (.mk (.block (.mk ss tail p)) s) w raw mid result z (n+1) Φ Γ c τ)
    (enter : Check.enter.run b = .ok ((),a))
    (pos : LetPosition d tail w a ss u e t) :
    Annotation.Caches u st := by
  have post := here.path.exitHistory here.selected here.finish.body
  have run := here.finish.body
  rw [Check.exprBodyAt.eq_def] at run
  change (Check.blockAt (d+1) (.mk ss tail p) w).run b = .ok (raw,mid) at run
  exact (pos.blockCaches enter run).trans ⟨post.toTables,post.instances⟩

/-- Facts needed before choosing the next initializer's translation
route. They are fixed by block entry and advance at each binding. -/
structure LetContext (rs : RequestRoots st) (c : Cx) (d : Nat) (b : St)
    (ss : List SStmt) (tail : SExpr) (w : Option Check.Ty) : Prop where
  sites : LetSites rs c d b ss tail w
  caches : ∀ {a e t}, LetPosition d tail w b ss a e t → Annotation.Caches a st
  scope : CallableScope st c.key b
  reads : NameReads c ss
  plain : b.structLets = false
  fresh : c.met = none

theorem BodyUse.enterLets {Φ Γ τ p ss tail raw mid result a}
    (here : BodyUse rs (d+2) b (.mk (.block (.mk ss tail p)) s) w raw mid result z (n+1) Φ Γ c τ)
    (plain : c.wantAtRec c.unit s = none) (enter : Check.enter.run b = .ok ((),a)) :
    LetContext rs c d a ss tail w := by
  have path := here.path
  have seen := (VisitScan.scans here.selected here.scan c).visits path
  obtain ⟨depth,block⟩ := VisitScan.blockScan seen plain
  have reads : NameReads c ss := by
    cases depth with
    | zero => contradiction
    | succ => exact VisitScan.initializerReads block
  have off : b.structLets = false := congrArg (fun f => f.2.2) (path.facts here.selected).modes
  exact ⟨path.anchored.letSites enter,fun pos => here.letCaches enter pos,
    path.enterScope here.selected enter,reads,
    (BodyHistory.Pass.Safe.enter.run (b := true) enter).structLets.trans off,path.unmet⟩

theorem LetContext.afterLet {Γ Δ next cost j ss p ann e tail}
    (ctx : LetContext rs c d b (.let_ p ann e s :: ss) tail w)
    (head : (binding d (.let_ p ann e s)).run b = .ok ((),z))
    (move : Move Γ c j z false (.let_ p ann e s) cost Δ next) :
    LetContext rs next d z ss tail w := by
  have same := congrArg Cx.met (moveCaller move)
  refine ⟨LetSites.afterLet ctx.sites head move,fun pos => ctx.caches (.later head pos),
    ctx.scope.afterLet head move,NameReads.afterLet ctx.reads move,?_,same.trans ctx.fresh⟩
  exact (headEffect (step := false) (stmt := .let_ p ann e s) (d := d) head).structLets.trans ctx.plain

theorem LetContext.initializer {Γ Φ p ann e ss tail depth hint a i} {v : V} {q : ScanCx}
    (ctx : LetContext rs c d b (.let_ p ann e s :: ss) tail w)
    (children : NameChildren rs depth d Φ c b (.let_ p ann e s :: ss) tail w n)
    (smaller : d ≤ depth) (start : Frame st b Γ c)
    (annotation : (ann.mapM (Check.tyAt d)).run b = .ok (hint,a))
    (run : (Check.exprAt d e hint).run a = .ok (v,z))
    (checked : ∃ g model, Check.checkModel g model true = .ok st)
    (selected : roots st = .ok rs)
    (same : q.toCx = scanCx { c with met := none })
    (walk : Failure.suffix i q n false (.let_ p ann e s :: ss) tail = .ok ()) :
    BodyStmt.Replay c ann e hint ∧ Frame st z Γ c ∧ MatchScope c ∧ TupleTargets c ∧
      (∃ raw, c.checkTy e.sp = .ok raw ∧ Check.compatible raw v.ty = true) ∧
      ∃ σ, BodyStmt.LetChild .empty Γ c (n-1) e hint v.ty σ := by
  exact LetSites.initializer ctx.sites children smaller start annotation run checked selected ctx.reads
    ctx.scope (ctx.caches (.rhs annotation)) ctx.fresh same walk

/-- The statement children quantify over a fresh decomposition of
the initializer. It must end at the same suffix with the same hint
and result type as the binding used for the committed visit. -/
theorem initializerUnique {p ann e hint t hint' t' m}
    (first : Rhs d b z p ann e hint t)
    (again : Rhs d b m p ann e hint' t') :
    m = z ∧ hint' = hint ∧ t' = t := by
  obtain ⟨a,v,u,read,run,rfl,pat⟩ := first.checked
  obtain ⟨a',v',u',read',run',rfl,pat'⟩ := again.checked
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj (read'.symm.trans read))
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj (run'.symm.trans run))
  exact ⟨(Prod.mk.inj (Except.ok.inj (pat'.symm.trans pat))).2,rfl,rfl⟩

/-- The scanner saw the initializer slot in the caller. Match it
against the recorded type and charge the two pattern steps before
descending into the rest of the checked block. -/
theorem VisitScan.patternSuffix {i q p ann e ss tail raw}
    (same : ScanCx.toCx q = scanCx { c with met := none })
    (walk : Failure.suffix (i+1) q n false (.let_ p ann e s :: ss) tail = .ok ())
    (complex : ¬ Simple p) (read : c.checkTy e.sp = .ok raw) :
    3 ≤ n ∧ pattern q true (n-1) raw p = .ok () ∧
      Failure.suffix (i+1) q (n-2) false ss tail = .ok () := by
  obtain ⟨⟨_,_,_,bind⟩,rest⟩ := VisitScan.bindingHead walk
  obtain ⟨t,slot,seen⟩ := bind complex
  rw [same] at slot
  change typed c e.sp = some t at slot
  cases Option.some.inj (slot.symm.trans (initializerSlot read))
  rw [patternCost complex] at rest
  have room := (Failure.valueSite (BodyLayout.suffixTail rest)).2
  exact ⟨by omega,seen,rest⟩

/-- Cons a simple binding onto the statement children. Its body
extends the local environment without changing the recording caller. -/
theorem nestedName {src : Cx} {Γ : TyEnv} {i hint t τ σ ann e ss tail m path pat} {x : Ident}
    (rhs : Rhs d b m (.mk (.path ⟨[x],path⟩) pat) ann e hint t)
    (replay : BodyStmt.Replay c ann e hint)
    (child : LetChild .empty Γ c (n-1) e hint t τ)
    (post : Frame st m (Γ.extend (c.name x.text) τ) (c.bind x.text))
    (rest : Nested.Children src d i w tail σ ss m (Γ.extend (c.name x.text) τ) (c.bind x.text) (n-1)) :
    Nested.Children src d i w tail σ
      (.let_ (.mk (.path ⟨[x],path⟩) pat) ann e s :: ss) b Γ c n := by
  intro q m' hint' t' _ again _ _
  obtain ⟨rfl,rfl,rfl⟩ := initializerUnique rhs again
  have simple : Simple (.mk (.path ⟨[x],path⟩) pat) := ⟨_,_,_,rfl⟩
  refine ⟨⟨replay,fun h => False.elim (h simple)⟩,τ,child,?_,fun h => False.elim (h simple)⟩
  intro y q p eq
  cases eq
  exact ⟨⟨post.scope,rfl,post.unit,post.owner,post.recording,post.ordinary⟩,rest⟩

/-- A destructuring wrapper reads the block result before installing
its temporary. The recursive children use the matched environment. -/
theorem nestedDestructure {src : Cx} {Γ : TyEnv} {i p hint t τ σ ann e ss tail m raw} {r : PRes .empty}
    (rhs : Rhs d b m p ann e hint t)
    (replay : BodyStmt.Replay c ann e hint)
    (child : LetChild .empty Γ c (n-1) e hint t τ)
    (complex : ¬ Simple p) (read : c.checkTy e.sp = .ok raw)
    (compat : Check.compatible raw t = true)
    (matched : PatternChild .empty c (n-1) p raw τ r)
    (ready : BodyStmt.Ready r.lets (Γ.extend (c.temp "l") τ))
    (post : Frame st m (letEnv r.lets (Γ.extend (c.temp "l") τ)) r.cx)
    (rest : Nested.Children src d i w tail σ ss m (letEnv r.lets (Γ.extend (c.temp "l") τ)) r.cx (n-2))
    (result : c.tyAt tail.sp = .ok σ) :
    Nested.Children src d i w tail σ (.let_ p ann e s :: ss) b Γ c n := by
  intro q m' hint' t' _ again _ _
  obtain ⟨rfl,rfl,rfl⟩ := initializerUnique rhs again
  refine ⟨⟨replay,fun _ => ⟨⟨raw,read,compatibleLayout compat⟩,result⟩⟩,τ,child,?_,?_⟩
  · exact fun x path pat eq => False.elim (complex ⟨x,path,pat,eq⟩)
  intro _ other found
  cases Except.ok.inj (read.symm.trans found)
  have same : caller r.cx = caller c := bindingCaller (cx := c.deeper) matched.matched
  have eq : c.st = st := (congrArg Cx.st same.symm).trans post.finalState
  exact ⟨r,matched,ready,eq.symm ▸ post,rest⟩

/-- Follow the actual checker suffix and its scan together. Returning
the tail lookup for every agreeing caller lets each earlier wrapper
read it before introducing its own pattern locals. The children need no
assumption on the depth at which statements later consume them. -/
theorem LetContext.suffix {Γ Φ depth ss tail σ i depthOfChild} {q : ScanCx} {v : V}
    (ctx : LetContext rs c d b ss tail w)
    (children : NameChildren rs depth d Φ c b ss tail w n)
    (smaller : d ≤ depth) (start : Frame st b Γ c)
    (run : (values d w ss tail).run b = .ok (v,z))
    (layout : Front.lay st Front.layDepth v.ty = some σ)
    (checked : ∃ g model, Check.checkModel g model true = .ok st)
    (selected : roots st = .ok rs)
    (same : q.toCx = scanCx { c with met := none })
    (walk : Failure.suffix (i+1) q n false ss tail = .ok ()) :
    Nested.Children (scanCx { c with met := none }) d depthOfChild w tail σ ss b Γ c n ∧
      ∀ cx, caller cx = caller c → cx.tyAt tail.sp = .ok σ := by
  induction ss generalizing b c Γ n with
  | nil => exact children.terminal smaller (ctx.sites .tailValue) start run layout
  | cons stmt ss ih =>
    obtain ⟨m,head,rest⟩ := valuesCons run
    cases stmt with
    | require | requireLet => contradiction
    | let_ p ann e s =>
      obtain ⟨hint,t,rhs⟩ := rhsRun head
      obtain ⟨a,y,u,read,expr,rfl,pat⟩ := rhs.checked
      obtain ⟨replay,frame,fresh,slots,⟨raw,slot,compat⟩,τ,child⟩ :=
        ctx.initializer children smaller start read expr checked selected same walk
      by_cases simple : Simple p
      · obtain ⟨x,path,sp,rfl⟩ := simple
        have post := frame.namedLet fresh pat (start.finalState ▸ child.layout)
        have move : Move Γ c (n-3) m false (.let_ (.mk (.path ⟨[x],path⟩) sp) ann e s) 1
            (Γ.extend (c.name x.text) τ) (c.bind x.text) :=
          .name (by intro h; contradiction) (by intro h; contradiction) post.scope
        obtain ⟨later,result⟩ := ih (ctx.afterLet head move) (children.afterLet head move)
          post rest same (VisitScan.bindingHead walk).2
        exact ⟨nestedName rhs replay child post later,result⟩
      obtain ⟨room,seen,pass⟩ := VisitScan.patternSuffix same walk simple slot
      obtain ⟨j,rfl⟩ : ∃ j, n = j+3 := ⟨n-3,by omega⟩
      have off : u.structLets = false :=
        (((BodyHistory.Pass.step d).exprAt _ _).run (b := true) expr).structLets.trans
          ((BodyHistory.Pass.optMap (fun x => (BodyHistory.Pass.step d).tyAt x true b)
            (.refl b) read).structLets.trans ctx.plain)
      obtain ⟨r,matched,ready,post,move,more⟩ := children.afterPattern head frame fresh slots
        off pat simple slot compat child.layout seen
      have eq := moveCaller move
      have scan : q.toCx = scanCx { r.cx with met := none } := by
        rw [same]
        exact congrArg (fun a => { a with self := none, met := none }) eq.symm
      obtain ⟨later,result⟩ := ih (ctx.afterLet head move) more post rest scan pass
      rw [← scan,same] at later
      exact ⟨nestedDestructure rhs replay child simple slot compat matched ready post later
        (result c eq.symm),fun cx callerEq => result cx (callerEq.trans eq.symm)⟩

/-- Recover the statement inputs from a successful block check and
the induction hypotheses at its actual expression visits. -/
theorem BodyUse.nestedInputs {Φ Γ τ p ss tail raw mid result}
    (here : BodyUse rs (d+2) b (.mk (.block (.mk ss tail p)) s) w raw mid result z (n+1) Φ Γ c τ)
    (plain : c.wantAtRec c.unit s = none)
    (step : ∀ {a cx u e t k}, Check.enter.run b = .ok ((),a) →
      NameVisit d tail w c a ss n cx u e t k → ValuePath rs cx d u e t k →
      LayoutRecording rs cx ∧ ∀ Δ, Descent rs (d+1) Φ Δ cx) :
    ∀ i, Nested.Inputs c Γ n (i+1) d b w (.mk ss tail p) τ := by
  have seen := (VisitScan.scans here.selected here.scan c).visits here.path
  obtain ⟨j,q,same,pass⟩ := seen.nestedScan plain here.path.unmet
  have run := here.finish.body
  have layout := (here.finish.layout st Front.layDepth).symm.trans here.layout
  rw [Check.exprBodyAt.eq_def] at run
  change (Check.blockAt (d+1) (.mk ss tail p) w).run b = .ok (raw,mid) at run
  rw [blockRun] at run
  obtain ⟨a,m,enter,body,_⟩ := BodyHistory.scopeRun run
  obtain ⟨v,_,values,last⟩ := BodyHistory.bindRun body
  cases last
  have ty : Front.lay st Front.layDepth v.ty = some τ := by split at layout <;> exact layout
  have children : NameChildren rs (d+1) d Φ c a ss tail w n := by
    intro cx u e t k pos
    have path := VisitPath.blockChild here.path plain enter pos
    exact ⟨path,step enter pos path⟩
  intro i a' entry
  cases (Prod.mk.inj (Except.ok.inj (entry.symm.trans enter))).2
  cases n with
  | zero => contradiction
  | succ n =>
    rw [BodyLayout.blockSucc] at pass
    exact ((here.enterLets plain enter).suffix (depthOfChild := i+1) children (Nat.le_succ d)
      (here.toFrame.entered enter) values ty here.path.checkedModel here.selected same pass).1

/-- Translate any unmarked block at its checked result layout.
Only the recursive expression visits need the induction hypothesis. -/
theorem BodyUse.checkedBlock {Φ Γ τ p ss tail raw mid result}
    (here : BodyUse rs (d+1) b (.mk (.block (.mk ss tail p)) s) w raw mid result z (n+1) Φ Γ c τ)
    (plain : c.wantAtRec c.unit s = none)
    (step : ∀ {i a cx u e t k}, d = i+1 → Check.enter.run b = .ok ((),a) →
      NameVisit i tail w c a ss n cx u e t k → ValuePath rs cx i u e t k →
      ∀ Δ, Descent rs d Φ Δ cx) :
    ∃ term, tr (n+1) Φ Γ c (.mk (.block (.mk ss tail p)) s) = .ok ⟨τ,term⟩ := by
  cases d with
  | zero =>
    have run := here.finish.body
    rw [Check.exprBodyAt.eq_def] at run
    change (Check.blockAt 0 (.mk ss tail p) w).run b = .ok (raw,mid) at run
    rw [Check.blockAt.eq_1] at run
    contradiction
  | succ i =>
    refine here.nestedTerm plain (here.nestedInputs plain ?_)
    intro a cx u e t k enter pos path
    have history : TypeHistory rs cx := typeHistory here.selected here.scan cx
    have budget : PathBudget rs cx := (VisitScan.scans here.selected here.scan cx).budgetAt
    exact ⟨TypeHistory.layouts history here.selected budget,step rfl enter pos path⟩

/-- The first branch runs after the inference seed and guard. Its
annotation lookups survive the rest of the chain and the enclosing
expression, including when the seed was a later arm. -/
theorem BodyUse.thenLets {Φ Γ τ test p ss tail other raw mid result u hint y a walk}
    (here : BodyUse rs (d+3) b (.mk (.if_ test (.mk ss tail p) (some other)) s)
      w raw mid result z (n+1) Φ Γ c τ)
    (first : IfFirst (d+1) b w test (.mk ss tail p) other u hint y)
    (scan : IfScan walk c n test (.mk ss tail p) other)
    (enter : Check.enter.run u = .ok ((),a)) :
    LetContext rs c d a ss tail hint := by
  have path := here.path
  have steps := CallableScope.steps st c.key
  have scope := steps.enter (steps.ifFirst first (path.callableScope here.selected)) enter
  have reads : NameReads c ss := by
    have branch := scan.branch
    cases walk with
    | zero => contradiction
    | succ =>
      intro _ _ _ _ mem
      exact VisitScan.initializerReads branch mem
  refine ⟨fun pos => path.anchored.thenPosition first enter pos,?_,scope,reads,?_,path.unmet⟩
  · intro a' e t pos
    obtain ⟨_,_,_,start,guard,_⟩ := first
    obtain ⟨_,_,block,later⟩ := start.blockAfter guard here.finish.body
    have post := later.trans (path.exitHistory here.selected here.finish.body)
    exact (pos.blockCaches enter block).trans ⟨post.toTables,post.instances⟩
  obtain ⟨_,_,_,start,guard,_⟩ := first
  have pre := (path.facts here.selected).advance start.progress
  have afterGuard := pre.advance (((BodyHistory.Pass.step (d+1)).exprAt _ _).progress guard)
  exact congrArg (fun f => f.2.2)
    (afterGuard.advance (BodyHistory.Pass.Safe.enter.progress enter)).modes

/-- Translate the entire first then arm at the joined layout.
Every recursive use is an expression visit under the checked prefix,
including the prefix after a tuple pattern. -/
theorem BodyUse.thenTerm {Φ Γ τ test p ss tail other raw mid result u hint y walk}
    (here : BodyUse rs (d+2) b (.mk (.if_ test (.mk ss tail p) (some other)) s)
      w raw mid result z (n+1) Φ Γ c τ)
    (plain : c.wantAtRec c.unit s = none)
    (first : IfFirst d b w test (.mk ss tail p) other u hint y)
    (scan : IfScan walk c n test (.mk ss tail p) other)
    (joined : Front.lay st Front.layDepth y.ty = some τ)
    (step : ∀ {i a cx v e t k}, d = i+1 → Check.enter.run u = .ok ((),a) →
      NameVisit i tail hint c a ss (n-1) cx v e t k → ValuePath rs cx i v e t k →
      ∀ Δ, Descent rs (d+1) Φ Δ cx) :
    ∃ term, trBlock (n-1) Φ Γ c ss tail = .ok ⟨τ,term⟩ := by
  obtain ⟨_,_,_,_,_,block⟩ := id first
  cases d with
  | zero => rw [Check.blockAt.eq_1] at block; contradiction
  | succ i =>
    rw [blockRun] at block
    obtain ⟨a,m,enter,scope,_⟩ := BodyHistory.scopeRun block
    obtain ⟨v,_,values,ret⟩ := BodyHistory.bindRun scope
    cases ret
    have layout : Front.lay st Front.layDepth v.ty = some τ := by
      cases ss <;> exact joined
    have frame := (here.toFrame.transport first.preserves).entered enter
    have ctx := here.thenLets first scan enter
    have children : NameChildren rs (i+2) i Φ c a ss tail hint (n-1) := by
      intro cx v e t k pos
      have path := VisitPath.ifThen here.path plain rfl first enter pos
      have history : TypeHistory rs cx := typeHistory here.selected here.scan cx
      have budget : PathBudget rs cx := (VisitScan.scans here.selected here.scan cx).budgetAt
      exact ⟨path,TypeHistory.layouts history here.selected budget,step rfl enter pos path⟩
    obtain ⟨j,q,same,pass⟩ := VisitScan.scannedBlock scan.branch here.path.unmet
    have suffix : Failure.suffix (j+1) q (n-1) false ss tail = .ok () := by
      generalize n-1 = fuel at pass ⊢
      cases fuel with
      | zero => contradiction
      | succ => exact pass
    have inputs := (ctx.suffix (depthOfChild := j+1) children (by omega) frame values layout
      here.path.checkedModel here.selected same suffix).1
    rw [here.functions]
    exact Nested.sequence (here.finalState.symm ▸ frame) values
      (here.finalState.symm ▸ layout) same suffix inputs

/-- Conditional translation after discharging the entire first
branch. Only the flattened or marked fallback needs a separate term. -/
theorem BodyUse.checkedIf {Φ Γ τ test yes other raw mid result u hint y walk j}
    (here : BodyUse rs (d+1) b (.mk (.if_ test yes (some other)) s)
      w raw mid result z (n+1) Φ Γ c τ)
    (go : Descent rs d Φ Γ c) (plain : c.wantAtRec c.unit s = none)
    (depth : d = j+1) (first : IfFirst j b w test yes other u hint y)
    (scan : IfScan walk c n test yes other)
    (read : c.tyAt s = .ok τ) (joined : Front.lay st Front.layDepth y.ty = some τ)
    (last : ElseRun j b w yes other u hint y)
    (step : ∀ {i ss tail p a cx v e t k}, yes = .mk ss tail p → j = i+1 →
      Check.enter.run u = .ok ((),a) → NameVisit i tail hint c a ss (n-1) cx v e t k →
      ValuePath rs cx i v e t k → ∀ Δ, Descent rs d Φ Δ cx)
    (fallback : (¬ FinalElse other ∨ ∃ e p q, other = .mk (.block (.mk [] e p)) q ∧
      c.wantAtRec c.unit q ≠ none) → ∃ t, trAt n Φ Γ c τ other = .ok t) :
    ∃ t, tr (n+1) Φ Γ c (.mk (.if_ test yes (some other)) s) = .ok ⟨τ,t⟩ := by
  subst d
  refine go.ifTerm plain here.toFrame here.path rfl first scan read joined last ⟨?_,fallback⟩ ?_
  · intro ss tail p eq _
    subst yes
    exact here.thenTerm plain first scan joined (fun h => step rfl h)
  intro i ss tail p a cx v e t k eq smaller enter pos path
  have history : TypeHistory rs cx := typeHistory here.selected here.scan cx
  have budget : PathBudget rs cx := (VisitScan.scans here.selected here.scan cx).budgetAt
  exact ⟨TypeHistory.layouts history here.selected budget,step eq smaller enter pos path⟩

/-- Only translations of the row children and the final alternative
are left once the callable execution has been replayed. -/
structure IfRowChildren (st : St) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx)
    (σ : Ty) (d walk n : Nat) (root last : SExpr) (b a : St) (ty : Check.Ty)
    (start finish z : St) (alt : V) : Prop where
  row : ∀ {pre spans test ss tail p no pos rest ps u mid post x i k},
      RowTail root pre spans (.mk (.if_ test (.mk ss tail p) (some no)) pos) →
      IfChain no rest ps last → LaterBranches d b a ty pre start u →
      Frame st u Γ c → (Check.exprAt d test (some .bool)).run u = .ok (x,mid) →
      Frame st mid Γ c → BranchCheck d b a ty (.mk ss tail p) mid post →
      LaterBranches d b a ty rest.toList post finish →
      i = walk - pre.length - 1 → k = n - 2 * pre.length - 2 →
      IfScan i c k test (.mk ss tail p) no →
      (∃ t, trAt k Φ Γ c .bool test = .ok t) ∧
      (∃ t, trBlockAt k Φ Γ c σ ss tail = .ok t)
  terminal : ∀ {pre spans i k}, RowTail root pre spans last → FinalElse last →
      LaterBranches d b a ty pre start finish → Frame st finish Γ c →
      FinalCheck d b a ty last finish z alt →
      i = walk - pre.length → k = n - 2 * pre.length →
      AtTypeScan i c k last → ∃ t, trAt k Φ Γ c σ last = .ok t

/-- The callable cursor advances with the checker schedule. The shared
translator supplies each row's actual scan, including the site check. -/
theorem IfChain.translate {root rows sites last a ty start finish alt walk Φ Γ σ}
    (chain : IfChain root rows sites last)
    (checks : LaterBranches d b a ty rows.toList start finish)
    (final : FinalCheck d b a ty last finish z alt)
    (entry : Frame st start Γ c)
    (scan : AtTypeScan walk c n root)
    (reads : ∀ p ∈ sites.toList, BodyLimits.site c p = .ok () →
      c.wantAtRec c.unit p = none ∧ c.tyAt p = .ok σ)
    (terms : IfRowChildren st Φ Γ c σ d walk n root last b a ty start finish z alt) :
    ∃ t, trAt n Φ Γ c σ root = .ok t := by
  obtain ⟨q,same,job,atType,_⟩ := BodyRecords.contextOf c
  let P : IfRows.Evidence := fun cx i k other rest ps =>
    cx = c ∧ (∀ p ∈ ps, BodyLimits.site c p = .ok () →
      c.wantAtRec c.unit p = none ∧ c.tyAt p = .ok σ) ∧
    ∃ pre spans u, RowTail root pre spans other ∧
      LaterBranches d b a ty pre start u ∧ LaterBranches d b a ty rest u finish ∧
      i = walk - pre.length ∧ k = n - 2 * pre.length
  refine IfRows.translate (P := P) chain (by rw [same]; exact ⟨rfl,rfl,rfl⟩)
    ((atType _ _ _).mpr scan) ⟨rfl,reads,[],[],_,.here,.nil,checks,rfl,rfl⟩ ?_ ?_
  · rintro cx i j test ss x p no pos rs ps tail
      ⟨rfl,read,pre,spans,u,path,before,after,depth,fuel⟩ _ clean
    rw [same] at clean
    obtain ⟨plain,typed⟩ := read pos List.mem_cons_self clean
    have marker : IfRows.after q cx pos = cx := by simp [IfRows.after,same,plain]
    have paid : BodyLayout.valueBudget q j pos = j-1 := by
      unfold BodyLayout.valueBudget
      rw [same]
      simp [Failure.charge,plain]
    dsimp only
    rw [marker]
    intro testScan yesScan noScan
    cases after with
    | cons guard branch more =>
      have frame := before.transport entry
      have mid := frame.transport (exprPreserves guard)
      have row : IfScan i cx (BodyLayout.valueBudget q j pos) test (.mk ss x p) no :=
        ⟨ScanTrace.atTypeRoom ((atType _ _ _).mp testScan),(atType _ _ _).mp testScan,
          (job _ _ _).mp yesScan,(atType _ _ _).mp noScan⟩
      obtain ⟨testTerm,armTerm⟩ := terms.row path tail before frame guard mid branch more
        (by omega) (by omega) row
      refine ⟨?_,?_,testTerm,armTerm,rfl,fun p mem => read p (.tail _ mem),_,_,_,
        .next path,before.snoc guard branch,more,by simp; omega,by simp; omega⟩
      · rw [same]
        unfold NumericRead
        unfold Cx.tyAt Cx.checkTy Cx.lay at typed
        cases eq : cx.tyAtRec cx.unit pos with
        | none => rw [eq] at typed; contradiction
        | some t =>
          rw [eq] at typed
          cases ly : Front.lay cx.st Front.layDepth t with
          | none => simp [ly,Bind.bind,Except.bind,pure,Except.pure] at typed
          | some τ =>
            simp [ly,Bind.bind,Except.bind,pure,Except.pure] at typed
            exact ly.trans (congrArg some typed)
      · rw [same,plain]
        intro _ bad
        contradiction
  · rintro cx i j stop ⟨rfl,_,_,_,_,path,before,after,depth,fuel⟩ seen
    cases after
    exact terms.terminal path stop before (before.transport entry) final depth fuel ((atType _ _ _).mp seen)

section JoinWrites
local instance : LawfulBEq Check.TypeSite where
  rfl := by intro x; cases x <;> rfl
  eq_of_beq := by intro a b; cases a <;> cases b <;> intro h <;> first | rfl | contradiction

/-- A later pattern write can add a conflict but cannot erase an
expression conflict from the shared table. -/
theorem keepTypeConflict {p} (trail : BodyQuant.PatternTrail b z)
    (hit : b.typeClash.contains p = true) : z.typeClash.contains p = true := by
  induction trail with
  | other _ _ keep => exact keep _ hit
  | trans _ _ left right => exact right (left hit)
  | note run =>
    simp only [Check.notePat,StateT.run_bind,StateT.run_get,pure_bind] at run
    repeat' first | split at run | cases run
    all_goals first | exact hit |
      (simp only [Check.St.afterType]; split <;>
        first | exact hit | rw [Std.HashSet.contains_insert,hit,Bool.or_true])

/-- Combine the saved address with the suffix of the checker run.
In the ordinary mode the owner's table must stay empty as well. -/
theorem SavedAddress.joinRetained {q node}
    (save : SavedAddress q node z st) (finalState : c.st = st)
    (unit : z.cur = c.unit) (owner : z.within = some c.key)
    (later : BodyHistory.Pass.During z st) : Conditional.Retained c z node.sp := by
  have key := Option.some.inj (owner.symm.trans save.owner)
  unfold Conditional.Retained
  dsimp only
  rw [finalState,← unit,key]
  split
  · rename_i mode
    exact ⟨(save.mono mode).2,keepTypeConflict later.patterns⟩
  · rename_i off
    obtain ⟨miss,same⟩ := save.plain (Bool.eq_false_iff.mpr off)
    simp only [Cx.tyAtRec,finalState,key,miss,same]
    rfl

end JoinWrites

/-- Recover each nested type read from the enclosing value visit.
The checker never performs a separate expression check at that site. -/
theorem VisitPath.joinReads {test arm other rows sites last a hint g u m y v σ}
    (path : ValuePath rs c (d+4) b (.mk (.if_ test arm (some other)) s) w n)
    (selected : roots st = .ok rs)
    (body : (Check.exprBodyAt (d+2) (.mk (.if_ test arm (some other)) s) w).run b = .ok (v,z))
    (chain : IfChain other rows sites last)
    (seed : IfSeed d b w (#[(test,arm)] ++ rows) last a hint)
    (guard : (Check.exprAt d test (some .bool)).run a = .ok (g,u))
    (block : (Check.blockAt d arm hint).run u = .ok (y,m))
    (layout : Front.lay c.st Front.layDepth v.ty = some σ)
    (plain : ∀ p ∈ sites.toList, c.wantAtRec c.unit p = none) :
    ∀ p ∈ sites.toList, BodyLimits.site c p = .ok () →
      c.wantAtRec c.unit p = none ∧ c.tyAt p = .ok σ := by
  obtain ⟨_,_,_,_,_,_,_,close⟩ := chain.replay seed guard block body
  have progress := ((BodyHistory.Pass.step (d+2)).exprBodyAt _ _).progress (b := true) body
  obtain ⟨active,unit⟩ := ((path.facts selected).advance progress).recording
  have owner := (((Lexical.step (d+2)).exprBodyAt _ _).run body).2.trans path.owner
  intro p mem clean
  have retained : Conditional.Retained c z p := by
    obtain ⟨_,_,checked⟩ := path.checkedModel
    obtain ⟨h⟩ := BodyHistory.checkedHistory checked
    obtain ⟨full,_,_,_,_,_,boundary,lift⟩ := path.anchored
    obtain ⟨next,yes,no,_,_,_⟩ := chain.nodeAt mem
    have slot := chain.joinDuring (x := .mk (.if_ next yes (some no)) p)
      seed guard block body mem full
    obtain ⟨same,_,_,_,saved⟩ := boundary.committed h selected (lift slot)
    exact saved.joinRetained same unit owner (path.afterExit selected body)
  refine ⟨plain p mem,BodyStmt.markedRead (mark := c.met)
    (retained.read (Conditional.closeWrites close active mem) unit owner ?_ layout)⟩
  rw [VisitScan.normalSite,← path.unmet]
  exact clean

/-- The inactive table cannot introduce a conversion at a saved
address. A generated owner may overlap an ordinary formula signature
but that signature cannot evaluate its body. -/
theorem SavedAddress.inactiveWant {q node}
    (saved : SavedAddress q node z st) (selected : roots st = .ok rs)
    (typed : CoercionsTyped st) :
    let p := (z.cur,node.sp.lo,node.sp.hi)
    if z.inMono || z.synthetic then st.wantAt.get? p = none
    else st.monoWant.get? (q.key,p) = none := by
  dsimp only
  split
  · rename_i mode
    have miss : st.tyAt.get? (z.cur,node.sp.lo,node.sp.hi) = none := by
      cases gen : z.inMono with
      | false => exact saved.fallback gen mode
      | true =>
        apply Classical.byContradiction
        intro hit
        have overlap := Registry.formulaOnly selected (saved.overlap gen hit)
        exact hit (overlap.absent selected (.inl rfl) (BodyQuant.ordinaryRecordings st).1)
    have absent := mt (typed.1 (z.cur,node.sp.lo,node.sp.hi)) (by simpa using miss)
    simpa using absent
  · rename_i off
    have miss := (saved.plain (Bool.eq_false_iff.mpr off)).1
    have absent := mt (typed.2 (q.key,z.cur,node.sp.lo,node.sp.hi)) (by simpa using miss)
    simpa using absent

/-- Only the active destination remains to check at the nested join. -/
theorem SavedAddress.plainOfActive {q node}
    (saved : SavedAddress q node z st) (selected : roots st = .ok rs)
    (typed : CoercionsTyped st) (state : c.st = st)
    (unit : z.cur = c.unit) (owner : z.within = some c.key)
    (active : BodyQuant.wantSlot (BodyHistory.Slots.focus
      (BodyHistory.Slots.Mode.ofState z) node.sp).key st = none) :
    c.wantAtRec c.unit node.sp = none := by
  have key := Option.some.inj (owner.symm.trans saved.owner)
  have other := saved.inactiveWant selected typed
  rw [Cx.wantAtRec,state,← unit,key]
  simp only [BodyQuant.wantSlot,BodyHistory.Slots.focus,BodyHistory.Slots.Mode.owner,
    BodyHistory.Slots.Mode.ofState,saved.owner] at active
  cases mode : (z.inMono || z.synthetic) <;>
    simp only [mode,Bool.false_eq_true,↓reduceIte] at active other <;>
    rw [active,other] <;> rfl

open BodyHistory.RecordingFrame
open BodyHistory.Slots (Focus Good)
open BodyQuant (wantPolicy wantValues wantPassive)

private theorem stampInterval {f : Check.M V} {v r}
    (run : f.run b = .ok (v,z))
    (keep : ∀ a : St, Lexical.Keeps (fun t =>
      t.wantAt = a.wantAt ∧ t.monoWant = a.monoWant) f) :
    CommittedInterval (wantPolicy r) b z := by
  refine .checked run ?_
  intro a x u check
  exact keep a (s := a) ⟨rfl,rfl⟩ check

/-- The closing loop installs types even at the protected span, but
neither the ordinary nor the keyed conversion map changes. -/
theorem joinWant {sites first vs last v r}
    (run : (BodyLayout.Conditions.close sites first vs last).run b = .ok (v,z)) :
    CommittedInterval (wantPolicy r) b z := by
  apply stampInterval run
  intro a
  unfold BodyLayout.Conditions.close
  lexical_effect

/-- Use the shared checker induction for guards, blocks and terminal
expressions, at the checker's fixed depth for all flattened rows. -/
theorem wantCalls (k : Focus) (fuel : d+2 ≤ checkDepth) :
    BlockCalls (wantPolicy k.key) k d := by
  refine BlockCalls.ofBelow ?_ (wantPassive _) (wantValues _)
  intro mode i le e w _ good
  exact Ordinary.intrinsic (wantPassive _) (wantValues _) mode i (by omega) e w good

/-- Account for the seed at its original position, including when
the checker took the last alternative before the first guard. -/
theorem IfSeed.recording {policy k rows last a hint}
    (seed : IfSeed d b w rows last a hint) (calls : BlockCalls policy k d)
    (ok : Passive policy) (branches : Good k rows) (final : Good k (ifElse last)) :
    Carries policy (Active k) b a := by
  cases seed with
  | direct => exact .refl _
  | @search pick _ _ _ _ _ start =>
    cases pick with
    | some i =>
      obtain ⟨_,_,early,_⟩ := start
      have row : Good k rows[i]! := Good.arrayBang branches ⟨.inl rfl,.inr rfl⟩
      exact calls.value ok (Nat.le_refl _) _ _ row.2 early
    | none =>
      obtain ⟨flag,_,choice⟩ := start
      cases flag with
      | true => obtain ⟨rfl,_⟩ := choice; exact .refl _
      | false =>
        obtain ⟨_,early,_⟩ := choice
        exact calls.expr d (Nat.le_refl _) _ _ final early

/-- Guard checks always run. A previously inferred branch contributes
no second interval in the loop. -/
theorem LaterBranches.recording {policy k a ty rows u}
    (later : LaterBranches d b a ty rows u z) (calls : BlockCalls policy k d)
    (ok : Passive policy) (branches : Good k rows) :
    Carries policy (Active k) u z := by
  induction later with
  | nil => exact .refl _
  | @cons test arm _ _ _ _ _ _ guard branch _ ih =>
    have row : Good k (test,arm) := branches _ List.mem_cons_self
    have start := calls.expr d (Nat.le_refl _) _ _ row.1 guard
    refine start.trans (Carries.trans ?_ (ih (Good.tail branches)))
    cases branch with
    | early => exact .refl _
    | current run => exact calls.value ok (Nat.le_refl _) _ _ row.2 run

theorem FinalCheck.recording {policy k a ty last u y}
    (alt : FinalCheck d b a ty last u z y) (calls : BlockCalls policy k d)
    (final : Good k (ifElse last)) : Carries policy (Active k) u z := by
  cases alt with
  | early => exact .refl _
  | current run => exact calls.expr d (Nat.le_refl _) _ _ final run

private theorem stampActive {k : Focus} {v : V} {f : Check.M V}
    (run : f.run b = .ok (v,z)) (h : Active k b)
    (keep : Lexical.Keeps (fun t =>
      t.names = b.names ∧ t.consts = b.consts ∧ t.genericStructs = b.genericStructs ∧
      t.genericTypes = b.genericTypes ∧ t.genericImpls = b.genericImpls ∧
      t.builtinImpls = b.builtinImpls ∧ t.model = b.model ∧ t.specs = b.specs ∧
      t.callables = b.callables ∧ t.units = b.units ∧
      BodyHistory.Slots.Mode.ofState t = BodyHistory.Slots.Mode.ofState b) f) :
    Active k z := by
  obtain ⟨a,c,d,e,g,i,j,l,m,n,mode⟩ :=
    keep (s := b) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ run
  exact ⟨h.sources.same a c d e g i j l m n,mode.trans h.mode⟩

/-- Closing the chain may stamp the protected span. All sources and
the recording mode survive, as do both conversion tables. -/
theorem joinCarries {sites first vs last v} {k : Focus}
    (run : (BodyLayout.Conditions.close sites first vs last).run b = .ok (v,z)) :
    Carries (wantPolicy k.key) (Active k) b z := by
  intro h
  refine ⟨?_,joinWant run⟩
  apply stampActive run h
  unfold BodyLayout.Conditions.close
  lexical_effect

theorem IfChain.joinInterval {test arm other rows sites last a hint g u m y v} {k : Focus}
    (chain : IfChain other rows sites last)
    (seed : IfSeed d b w (#[(test,arm)] ++ rows) last a hint)
    (guard : (Check.exprAt d test (some .bool)).run a = .ok (g,u))
    (block : (Check.blockAt d arm hint).run u = .ok (y,m))
    (body : (Check.exprBodyAt (d+2) (.mk (.if_ test arm (some other)) s) w).run b = .ok (v,z))
    (fuel : d+2 ≤ checkDepth) (testOk : Good k test) (armOk : Good k arm)
    (more : Good k rows) (final : Good k (ifElse last)) :
    Carries (wantPolicy k.key) (Active k) b z := by
  have calls := wantCalls k fuel
  have all : Good k (#[(test,arm)] ++ rows) := by
    change Good k (#[(test,arm)] ++ rows).toList
    simp only [Array.toList_append,List.cons_append,List.nil_append]
    intro row mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨testOk,armOk⟩
    exact more _ later
  obtain ⟨_,_,_,_,_,later,alt,close⟩ := chain.replay seed guard block body
  exact (seed.recording calls (wantPassive _) all final).trans <|
    (calls.expr d (Nat.le_refl _) _ _ testOk guard).trans <|
    (calls.value (wantPassive _) (Nat.le_refl _) _ _ armOk block).trans <|
    (later.recording calls (wantPassive _) more).trans <|
    (alt.recording calls final).trans (joinCarries close)

open BodyHistory BodyHistory.Slots

/-- Spending the occurrence on a flattened join excludes every other
visit at that span, including conversion of the enclosing expression. -/
theorem IfChain.joinBody {test arm other rows sites last} {k : Focus}
    (chain : IfChain other rows sites last) (mem : k.key.span ∈ sites.toList)
    (room : Room k.key.span
      (BodyLimits.Occurrence.visit n (.expr (.mk (.if_ test arm (some other)) s))) 1)
    (fuel : d+2 ≤ checkDepth) :
    k.clear s ∧ Walks (wantPolicy k.key) k (Check.exprBodyAt (d+2) (.mk (.if_ test arm (some other)) s) w) := by
  cases n with
  | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
  | succ n =>
    rw [BodyLimits.Occurrence.visit] at room
    obtain ⟨outer,children⟩ := room.split growsAdd
      (Cost.seq growsVisit (Cost.seq growsVisit (chain.stampCost mem)))
    obtain ⟨guard,rest⟩ := children.split growsVisit (Cost.seq growsVisit (chain.stampCost mem))
    obtain ⟨block,suffix⟩ := rest.split growsVisit (chain.stampCost mem)
    obtain ⟨more,final⟩ := chain.stampChildren (k := k) mem suffix
    have testOk : Good k test := child.expr (d := n) fun _ => guard.none growsVisit
    have armOk : Good k arm := child.block (d := n) fun _ => block.none growsVisit
    refine ⟨fun _ => (outer.none growsAdd).add,?_⟩
    intro start value stop run
    obtain ⟨j,u,hint,y,depth,first,_⟩ := valueChainRun run
    cases Nat.succ.inj depth
    obtain ⟨a,g,m,⟨rs,ps,term,actual,seed⟩,checked,branch⟩ := first
    obtain ⟨same,_,endEq⟩ := chain.shared.unique actual.shared
    have rsEq : rows = rs := Array.toList_inj.mp same
    subst rs
    rw [endEq] at final
    exact actual.joinInterval seed checked branch run fuel testOk armOk more final

theorem IfChain.walkJoin {test arm other rows sites last} {k : Focus}
    (chain : IfChain other rows sites last) (mem : k.key.span ∈ sites.toList)
    (room : Room k.key.span
      (BodyLimits.Occurrence.visit n (.expr (.mk (.if_ test arm (some other)) s))) 1)
    (fuel : d+2 ≤ checkDepth) :
    Walks (wantPolicy k.key) k (Check.exprAt (d+4) (.mk (.if_ test arm (some other)) s) w) := by
  obtain ⟨away,body⟩ := chain.joinBody (w := w) mem room fuel
  exact Walks.exprAtClear (wantValues _) away body

/-- Probes stop before expectedV. Their intrinsic stamp alone keeps
the conversion tables, even at a span that receives a type. -/
theorem innerWantWalk {e : SExpr} {k : Focus}
    (body : Walks (wantPolicy k.key) k (Check.exprBodyAt d e w)) :
    Walks (wantPolicy k.key) k (Check.exprInnerAt (d+1) e w) := by
  intro start val stop run h
  obtain ⟨a,checked⟩ := innerRun run
  obtain ⟨mid,pre⟩ := body checked h
  rw [Check.exprInnerAt,StateT.run_bind,checked,BodyHistory.okBind] at run
  unfold Check.unit Check.err at run
  refine ⟨stampActive run mid ?_,.seq pre (stampInterval run ?_)⟩
  · lexical_effect
  · intro before; lexical_effect

theorem IfChain.walkJoinInner {test arm other rows sites last} {k : Focus}
    (chain : IfChain other rows sites last) (mem : k.key.span ∈ sites.toList)
    (room : BodyHistory.Slots.Room k.key.span
      (BodyLimits.Occurrence.visit n (.expr (.mk (.if_ test arm (some other)) s))) 1)
    (fuel : d+2 ≤ checkDepth) :
    Walks (wantPolicy k.key) k (Check.exprInnerAt (d+3) (.mk (.if_ test arm (some other)) s) w) := by
  obtain ⟨_,body⟩ := chain.joinBody (w := w) mem room fuel
  exact innerWantWalk body

/-- A flattened join need not be a standalone checker call. Charge
its address to the containing declaration and use its actual block run. -/
theorem blockWantVacant {g model} {h : History g model st} {i : Nat} {q : BodyHistory.Block}
    (selected : roots st = .ok rs) (atBlock : At h i q)
    (cost : Cost s (bodySites q.item) 1)
    (inside : let k := focus (Mode.ofState q.start) s
      Room s (bodySites q.item) 1 → ∀ finish,
        (checkBlock q.sig q.item).run q.start = .ok ((),finish) →
        Carries (wantPolicy k.key) (Active k) q.start finish)
    (owner : Option String) (which : owner = none ∨ owner = some q.key) :
    BodyQuant.wantSlot ⟨q.start.cur,owner,s,none,none⟩ st = none := by
  obtain ⟨v,pos,hit⟩ := Option.bind_eq_some_iff.mp atBlock.position
  have mem := List.mem_of_getElem? pos
  obtain ⟨p⟩ := phases h
  have row := lines p (Pass.unique (roots_distinctDeclarations selected)) mem
  have room := sourceRoom (roots_spanInjective selected) row.unit row.source s
  rw [← (row.block _ hit).2.1] at room
  rw [(Registry.blockMode hit).1]
  let r : Address := ⟨home v.job,owner,s,none,none⟩
  let m := localMode v.job q.key
  have rules := BodyQuant.wantRules r
  obtain ⟨start,pre,finish,call,post⟩ :=
    Want.boundary (r := r) p selected mem hit cost (by simp [r]) which rules
  have middle : Want.Across ⟨r,m⟩ q.start finish := by
    by_cases live : m.owner = owner
    · have same : Mode.ofState q.start = m := start.mode
      rw [same] at inside
      have key : focus m s = ⟨r,m⟩ := by
        unfold focus r
        rw [live,show m.cur = home v.job from modeUnit _ _]
      rw [key] at inside
      exact inside room _ call
    · intro active
      exact rules.blocks (j := v.job) (q := q) active (.inl fun on => (live on.2).elim) call
  obtain ⟨done,mid⟩ := middle start
  have interval : Want.Interval r h.source st := .seq pre (.seq mid (post done))
  rw [BodyQuant.wantFrame interval]
  have init := recordingStartOfStable (w := h) (resolvedInputStability h)
  have plain : h.source.wantAt = ∅ := by rw [init]; rfl
  have mono : h.source.monoWant = ∅ := by rw [init]; rfl
  cases owner <;> simp [BodyQuant.wantSlot,r,plain,mono]

/-- The designated occurrence is inside this suffix, with its actual
checker depth and starting state. The declaration supplies the run. -/
structure JoinSuffix (s : Span) (act : Bool) (d : Nat) (b : St)
    (xs : List SStmt) (tail : SExpr) : Prop where
  cost : Cost s (suffixSites (checkDepth-1) xs tail) 1
  keep : ∀ {mode : Slots.Mode} {z out ret}, d = checkDepth-1 →
    Suffixes d ret tail z act out b xs → Room s (suffixSites (checkDepth-1) xs tail) 1 →
    Want.Across (focus mode s) b z

theorem JoinSuffix.before {act : Bool} {stmt a xs tail}
    (head : (if act then Check.stepStmtAt d stmt else BodyStmt.binding d stmt).run b = .ok ((),a))
    (later : JoinSuffix s act d a xs tail) :
    JoinSuffix s act d b (stmt :: xs) tail := by
  constructor
  · rw [suffixCons]; exact Cost.seq growsStmt later.cost
  intro mode z out ret depth trace room
  rw [suffixCons] at room
  obtain ⟨first,rest⟩ := room.split growsStmt later.cost
  cases trace with
  | cons run _ more =>
    rw [head] at run
    cases run
    exact ((Want.localRules (focus mode s)).head (by rw [depth]; decide)
      (child.stmt (d := checkDepth-1) fun _ => first.none growsStmt) head).trans
        (later.keep depth more rest)

theorem JoinSuffix.vacant {g model tail act xs Γ}
    (history : History g model st) (selected : roots st = .ok rs)
    (path : StmtPath rs tail act d b xs n Γ c) (keep : JoinSuffix s act d b xs tail) :
    c.wantAtRec c.unit s = none := by
  induction path with
  | suffix _ head move ih =>
    have same := moveCaller move
    have key := congrArg Cx.key same
    have unit := congrArg Cx.unit same
    have state := congrArg Cx.st same
    simp only [caller] at key unit state
    rw [Cx.wantAtRec,state,key,unit]
    exact ih (keep.before head)
  | root entry body =>
    obtain ⟨_,q,visit,item,action,root,enter,state,unit,key⟩ :=
      RhsSlots.selectedEntry history selected entry
    rw [← item] at body
    rw [← action] at keep
    have cost : Cost s (bodySites q.item) 1 := by
      rw [bodySites,body,show checkDepth = (checkDepth-1)+1 from rfl,blockSites]
      exact keep.cost
    have clear := blockWantVacant selected visit cost (by
      intro k room finish call
      rw [bodySites,body,show checkDepth = (checkDepth-1)+1 from rfl,blockSites] at room
      obtain ⟨_,_,trace,leave⟩ :=
        ordinarySuffixRun (plainAt visit) (ordinaryRoot root) body enter call
      exact (Walks.enter (wantPassive k.key) enter).trans
        ((keep.keep rfl trace room).trans (Walks.leave (wantPassive k.key) leave)))
    have plain := clear none (.inl rfl)
    have mono := clear (some q.key) (.inr rfl)
    simp only [BodyQuant.wantSlot] at plain mono
    rw [Cx.wantAtRec,state,key,unit,plain,mono]
    rfl

/-- An enclosing node must preserve the destination whether the
checker visits its full value, probes its intrinsic type, or first
rules out an action. A bare hole cannot complete a value check. -/
structure JoinFrame (k : Focus) (e : SExpr) : Prop where
  clear : e.k ≠ .hole → k.clear e.sp
  body : ∀ {i hint}, i+2 ≤ checkDepth →
    Walks (wantPolicy k.key) k (Check.exprBodyAt i e hint)
  miss : ∀ {i a u}, i+1 < checkDepth →
    (Check.actionCallAt i e).run a = .ok (none,u) → Want.Across k a u

theorem JoinFrame.disjoint {k : Focus} {e : SExpr} (src : Good k e) : JoinFrame k e := by
  have rules := Want.localRules k
  exact ⟨src.span,fun le => rules.body _ le _ _ src,fun le run => rules.probe le src.ofExpr run⟩

theorem JoinFrame.value {k : Focus} {e : SExpr} (frame : JoinFrame k e)
    (le : d ≤ checkDepth) :
    Walks (wantPolicy k.key) k (Check.exprAt d e w) := by
  by_cases hole : e.k = .hole
  · exact (Want.localRules k).expr _ le _ _ (.inl hole)
  intro start value stop run
  obtain ⟨i,_,_,rfl,_⟩ := traceExpr run
  exact Walks.exprAtClear (wantValues _) (frame.clear hole) (frame.body le) run

theorem JoinFrame.inner {k : Focus} {e : SExpr} (frame : JoinFrame k e)
    (le : d+1 ≤ checkDepth) :
    Walks (wantPolicy k.key) k (Check.exprInnerAt d e w) := by
  cases d with
  | zero => rw [Check.exprInnerAt]; exact Walks.failure _
  | succ d => exact innerWantWalk (frame.body le)

/-- One selected span in an expression, independent of whether
the statement checker supplies a result hint. -/
structure JoinOperand (s : Span) (e : SExpr) : Prop where
  cost : ∀ i, Cost s (BodyLimits.Occurrence.visit i (.expr e)) 1
  frame : ∀ {i : Nat} {mode : Slots.Mode},
    Room s (BodyLimits.Occurrence.visit i (.expr e)) 1 → JoinFrame (focus mode s) e

theorem JoinOperand.walk {e : SExpr} (operand : JoinOperand s e)
    {i j : Nat} {mode : Slots.Mode} {hint} (depth : j+4 ≤ checkDepth)
    (room : Room s (BodyLimits.Occurrence.visit i (.expr e)) 1) :
    Walks (wantPolicy (focus mode s).key) (focus mode s) (Check.exprAt (j+4) e hint) :=
  (operand.frame room).value depth

theorem IfChain.operand {test arm other rows sites last sp}
    (chain : IfChain other rows sites last) (mem : s ∈ sites.toList) :
    JoinOperand s (.mk (.if_ test arm (some other)) sp) := by
  constructor
  · rintro (_|i)
    · intro _ _ run; contradiction
    rw [BodyLimits.Occurrence.visit]
    exact Cost.seq growsAdd (Cost.seq growsVisit (Cost.seq growsVisit (chain.stampCost mem)))
  intro i mode room
  let k := focus mode s
  refine ⟨fun _ => (chain.joinBody (k := k) (w := none) (d := 0) mem room (by decide)).1,?_,?_⟩
  · rintro (_|(_|j)) hint depth
    · rw [Check.exprBodyAt]; exact Walks.failure _
    · intro start value stop run
      obtain ⟨_,_,_,_,bad,_⟩ := valueChainRun run
      contradiction
    exact (chain.joinBody (k := k) (d := j) (w := hint) mem room (by omega)).2
  · rintro (_|j) a u _ miss <;> cases miss
    exact Carries.refl _

/-- Charge the wrapper once. Its own conversion is then disjoint,
and the child interval can account for the entire intrinsic run. -/
theorem JoinOperand.enclose {kind sp} {sites : Nat → BodyLimits.Occurrence.Collect}
    (walk : ∀ i, BodyLimits.Occurrence.visit (i+1) (.expr (.mk kind sp)) =
      (BodyLimits.Occurrence.add .expression sp >>= fun _ => sites i))
    (cost : ∀ i, Cost s (sites i) 1)
    (quiet : ∀ {i a u}, (Check.actionCallAt i (.mk kind sp)).run a = .ok (none,u) → u = a)
    (body : ∀ {i j mode hint}, j+3 ≤ checkDepth → Room s (sites i) 1 →
      let k := focus mode s
      Walks (wantPolicy k.key) k (Check.exprBodyAt (j+1) (.mk kind sp) hint)) :
    JoinOperand s (.mk kind sp) := by
  constructor
  · rintro (_|i)
    · intro _ _ run; contradiction
    rw [walk]
    exact Cost.seq growsAdd (cost i)
  rintro (_|i) mode room
  · obtain ⟨_,_,bad,_⟩ := room; contradiction
  rw [walk] at room
  obtain ⟨root,children⟩ := room.split growsAdd (cost i)
  refine ⟨fun _ _ => (root.none growsAdd).add,?_,?_⟩
  · rintro (_|j) hint depth
    · rw [Check.exprBodyAt]; exact Walks.failure _
    exact body depth children
  · intro j a u _ miss
    cases quiet miss
    exact Carries.refl _

theorem JoinOperand.single {e kind sp} (child : JoinOperand s e)
    (walk : ∀ i, BodyLimits.Occurrence.visit (i+1) (.expr (.mk kind sp)) =
      (BodyLimits.Occurrence.add .expression sp >>= fun _ =>
        BodyLimits.Occurrence.visit i (.expr e)))
    (quiet : ∀ {i a u}, (Check.actionCallAt i (.mk kind sp)).run a = .ok (none,u) → u = a)
    (inside : ∀ {j hint a v z}, (Check.exprBodyAt (j+1) (.mk kind sp) hint).run a = .ok (v,z) →
      ∃ x, (Check.exprAt j e none).run a = .ok (x,z)) :
    JoinOperand s (.mk kind sp) := by
  apply JoinOperand.enclose walk child.cost quiet
  intro n j mode hint le room k a v z run
  obtain ⟨_,call⟩ := inside run
  exact (child.frame (mode := mode) room).value (by omega) call

theorem JoinOperand.component {e i isp sp} (child : JoinOperand s e) :
    JoinOperand s (.mk (.component e i isp) sp) := by
  apply child.single (fun _ => rfl) (by rintro (_|j) a u miss <;> cases miss <;> rfl)
  intro _ _ _ _ _ run
  obtain ⟨_,_,call,_⟩ := componentRun run
  exact ⟨_,call⟩

theorem JoinOperand.unary {e op sp} (child : JoinOperand s e)
    (visit : op = _root_.Surface.UnaryOp.neg → ∀ i, e.k ≠ .int i) :
    JoinOperand s (.mk (.unary op e) sp) :=
  child.single (fun _ => rfl) (by rintro (_|j) a u miss <;> cases miss <;> rfl) (unaryEnd visit)

theorem JoinOperand.initializer {pat sp xs tail e}
    (operand : JoinOperand s e) :
    JoinSuffix s false d b (.let_ pat none e sp :: xs) tail := by
  let i := checkDepth-1
  have empty := growsOpt (sp := s) (o := (none : BodyStmt.Ann))
    (f := fun x => BodyLimits.Occurrence.visit i (.ty x)) fun _ => growsVisit
  have cost := Cost.seq empty (operand.cost i)
  constructor
  · rw [suffixCons,statements]
    exact Cost.seq (Cost.seq growsVisit cost) growsSuffix
  intro mode z out ret depth trace room
  rw [suffixCons,statements] at room
  obtain ⟨head,rest⟩ := room.split (Cost.seq growsVisit cost) growsSuffix
  have expr := ((head.split growsVisit cost).2.split empty (operand.cost i)).2
  cases trace with
  | cons _ hd more =>
    cases hd with
    | value ann run pat _ _ =>
      cases ann
      subst d
      let k := focus mode s
      have rhs := operand.walk (mode := mode) (j := checkDepth-5) (by decide) expr run
      exact rhs.trans ((Walks.letPatternAt (k := k) (wantPassive _) _ _ _ _ pat).trans
        (Want.remaining (Want.localRules k) rfl more (rest.none growsSuffix)))

/-- Direct ordinary let initializer, at any committed statement
boundary. Neither the pattern nor the suffix is restricted. -/
theorem IfChain.letVacant {g model tail pat sp xs Γ test arm other rows sites last}
    (history : History g model st) (selected : roots st = .ok rs)
    (path : StmtPath rs tail false d b
      (.let_ pat none (.mk (.if_ test arm (some other)) s) sp :: xs) n Γ c)
    (chain : IfChain other rows sites last) :
    ∀ p ∈ sites.toList, c.wantAtRec c.unit p = none :=
  fun _ mem => JoinSuffix.vacant history selected path (chain.operand mem).initializer

/-- The last expression runs with the block's result hint. There
is no binding or trailing statement to replay at this cursor. -/
theorem JoinOperand.finalValue {e} (operand : JoinOperand s e) :
    JoinSuffix s false d b [] e := by
  constructor
  · rw [suffixNil]; exact operand.cost _
  intro mode z out ret depth trace room
  subst d
  rw [suffixNil] at room
  cases trace with
  | value run => exact operand.walk (j := checkDepth-5) (by decide) room run

/-- A final value after any prefix, including one which introduced
a local read by a later guard or arm. -/
theorem IfChain.tailVacant {g model Γ test arm other rows sites last}
    (history : History g model st) (selected : roots st = .ok rs)
    (path : StmtPath rs (.mk (.if_ test arm (some other)) s) false d b [] n Γ c)
    (chain : IfChain other rows sites last) :
    ∀ p ∈ sites.toList, c.wantAtRec c.unit p = none :=
  fun _ mem => JoinSuffix.vacant history selected path (chain.operand mem).finalValue

/-- A require and a require-let have the same selected expression.
Only the latter checks a pattern after the expression. -/
theorem JoinOperand.guard {sp xs tail e} (operand : JoinOperand s e)
    (p : Option _root_.Surface.Pattern) :
    JoinSuffix s true (d+1) b
      ((match p with | none => .require e sp | some pat => .requireLet pat e sp) :: xs) tail := by
  let i := checkDepth-1
  have first : Cost s (statements i
      (match p with | none => .require e sp | some pat => .requireLet pat e sp)) 1 := by
    cases p <;> rw [statements]
    · exact operand.cost i
    · exact Cost.seq growsVisit (operand.cost i)
  constructor
  · rw [suffixCons]; exact Cost.seq first growsSuffix
  intro mode z out ret depth trace room
  rw [suffixCons] at room
  let k := focus mode s
  have rules := Want.localRules k
  have step {hint} := operand.walk (hint := hint) (mode := mode) (i := i) (j := checkDepth-6) (by decide)
  have eq : d = checkDepth-6+4 := Nat.succ.inj depth
  subst d
  cases trace with
  | cons _ head more =>
    obtain ⟨node,rest⟩ := room.split first growsSuffix
    refine Carries.trans ?_ (Want.remaining rules depth more (rest.none growsSuffix))
    · cases p <;> rw [statements] at node
      · cases head with
        | guard run => exact step node run
      · cases head with
        | matching run pat miss =>
          obtain rfl := BodyStmt.missingState miss
          exact (step (node.split growsVisit (operand.cost i)).2 run).trans
            (Walks.guardPattern (wantPassive _) (wantValues _) rules.bound _ (by decide) _ _ _ pat)

/-- A conditional may be below an ordinary return, even though it
cannot itself be an ordinary action return. Keep the probe effects. -/
theorem JoinOperand.returned {a e} (operand : JoinOperand s e)
    (ordinary : Ordinary e) (miss : (Check.actionCallAt d e).run b = .ok (none,a)) :
    JoinSuffix s true (d+1) b [] e := by
  constructor
  · rw [suffixNil]; exact operand.cost _
  intro mode z out ret depth trace room
  rw [suffixNil] at room
  have frame := operand.frame (mode := mode) room
  have lt : d+1 < checkDepth := by rw [depth]; decide
  cases trace with
  | action finish =>
    obtain ⟨_,rhs⟩ := returnedValue ordinary miss finish
    exact (frame.miss lt miss).trans (frame.value (by omega) rhs)

/-- A destination in any proper subexpression is protected all
the way back to the chosen declaration. It need not be the span
of a standalone checker visit. -/
def JoinCoverage (c : Cx) (e : SExpr) : Prop :=
  ∀ p, JoinOperand p e → c.wantAtRec c.unit p = none

theorem Boundary.coverJoins {g model e}
    (history : History g model st) (selected : roots st = .ok rs)
    (pos : Boundary rs c d b e w) : JoinCoverage c e := by
  intro p operand
  cases pos with
  | binding path => exact JoinSuffix.vacant history selected path operand.initializer
  | predicate path => exact JoinSuffix.vacant history selected path operand.finalValue
  | matching path => exact JoinSuffix.vacant history selected path (operand.guard (some _))
  | action site =>
    cases site with
    | guard path => exact JoinSuffix.vacant history selected path (operand.guard none)
    | returned path ordinary miss =>
      exact JoinSuffix.vacant history selected path (operand.returned ordinary miss)

theorem JoinCoverage.scope {cx e} (cover : JoinCoverage c e)
    (same : BodyStmt.caller cx = BodyStmt.caller c) : JoinCoverage cx e := by
  intro p operand
  change (BodyStmt.caller cx).wantAtRec (BodyStmt.caller cx).unit p = none
  rw [same]
  exact cover p operand

theorem JoinCoverage.descend {x e} (cover : JoinCoverage c x)
    (lift : ∀ {s}, JoinOperand s e → JoinOperand s x) : JoinCoverage c e :=
  fun p operand => cover p (lift operand)

theorem JoinCoverage.vacant {test arm other rows sites last}
    (cover : JoinCoverage c (.mk (.if_ test arm (some other)) s))
    (chain : IfChain other rows sites last) :
    ∀ p ∈ sites.toList, c.wantAtRec c.unit p = none :=
  fun p mem => cover p (chain.operand mem)

/-- Every direct conditional boundary supplies vacancy. An action
return dispatches a conditional as control flow, never as Ordinary. -/
theorem Boundary.joinVacant {g model test arm other rows sites last}
    (history : History g model st) (selected : roots st = .ok rs)
    (pos : Boundary rs c d b (.mk (.if_ test arm (some other)) s) w)
    (chain : IfChain other rows sites last) :
    ∀ p ∈ sites.toList, c.wantAtRec c.unit p = none :=
  (pos.coverJoins history selected).vacant chain

/-- Replay a flattened conditional directly at its statement boundary.
The closing writes supply layout reads at the same sites for which
the containing statement execution rules out conversions. -/
theorem BodyUse.boundaryRows {test arm other raw mid result Φ Γ σ u hint y walk}
    (here : BodyUse rs (d+2) b (.mk (.if_ test arm (some other)) s)
      w raw mid result z (n+1) Φ Γ c σ)
    (pos : Boundary rs c (d+4) b (.mk (.if_ test arm (some other)) s) w)
    (first : IfFirst d b w test arm other u hint y)
    (scan : IfScan walk c n test arm other)
    (terms : ∀ {a x m rows sites last post stop alt},
      IfChain other rows sites last →
      IfSeed d b w (#[(test,arm)] ++ rows) last a hint →
      (Check.exprAt d test (some .bool)).run a = .ok (x,u) →
      (Check.blockAt d arm hint).run u = .ok (y,m) →
      LaterBranches d b a (inferred hint y) rows.toList m post →
      FinalCheck d b a (inferred hint y) last post stop alt →
      IfRowChildren st Φ Γ c σ d walk n other last b a (inferred hint y) m post stop alt) :
    ∃ t, trAt n Φ Γ c σ other = .ok t := by
  obtain ⟨_,_,checked⟩ := here.path.checkedModel
  obtain ⟨h⟩ := BodyHistory.checkedHistory checked
  have initial := here.toFrame.transport first.preserves
  obtain ⟨_,_,_,⟨_,_,_,chain,seed⟩,guard,block⟩ := first
  have body := here.finish.body
  obtain ⟨_,_,_,_,_,later,final,_⟩ := chain.replay seed guard block body
  have layout : Front.lay c.st Front.layDepth raw.ty = some σ := by
    rw [here.finalState]
    exact (here.finish.layout _ _).symm.trans here.layout
  have reads := here.path.joinReads here.selected body chain seed guard block layout
    (pos.joinVacant h here.selected chain)
  exact chain.translate later final (initial.transport (blockPreserves block)) scan.tail reads
    (terms chain seed guard block later final)

/-- The selected side consumes the only expression stamp. The other
side gets a disjoint frame, independent of evaluation order. -/
theorem JoinOperand.pair {l r kind sp} (pick : JoinOperand s l ∨ JoinOperand s r)
    (walk : ∀ i, BodyLimits.Occurrence.visit (i+1) (.expr (.mk kind sp)) =
      (BodyLimits.Occurrence.add .expression sp >>= fun _ =>
        BodyLimits.Occurrence.visit i (.expr l) >>= fun _ =>
        BodyLimits.Occurrence.visit i (.expr r)))
    (quiet : ∀ {i a u}, (Check.actionCallAt i (.mk kind sp)).run a = .ok (none,u) → u = a)
    (body : ∀ {j hint} {k : Focus}, j+3 ≤ checkDepth → JoinFrame k l → JoinFrame k r →
      Walks (wantPolicy k.key) k (Check.exprBodyAt (j+1) (.mk kind sp) hint)) :
    JoinOperand s (.mk kind sp) := by
  refine JoinOperand.enclose (sites := fun i =>
    BodyLimits.Occurrence.visit i (.expr l) >>= fun _ =>
    BodyLimits.Occurrence.visit i (.expr r)) walk ?_ quiet ?_
  · intro i
    rcases pick with h | h
    · exact Cost.seq (h.cost i) growsVisit
    · exact Cost.seq growsVisit (h.cost i)
  intro i j mode hint le room k
  rcases pick with h | h
  · obtain ⟨left,right⟩ := room.split (h.cost i) growsVisit
    exact body le (h.frame left) (.disjoint (child.expr (d := i) fun _ => right.none growsVisit))
  · obtain ⟨left,right⟩ := room.split growsVisit (h.cost i)
    exact body le (.disjoint (child.expr (d := i) fun _ => left.none growsVisit)) (h.frame right)

theorem JoinOperand.index {l r sp} (pick : JoinOperand s l ∨ JoinOperand s r) :
    JoinOperand s (.mk (.index l r) sp) := by
  apply JoinOperand.pair pick (fun _ => rfl) (by rintro (_|j) a u miss <;> cases miss <;> rfl)
  intro j hint k le left right a v z run
  obtain ⟨_,_,_,_,base,_,key⟩ := indexRun run
  exact (left.value (by omega) base).trans (right.value (by omega) key)

theorem JoinOperand.range {l r inc sp} (pick : JoinOperand s l ∨ JoinOperand s r) :
    JoinOperand s (.mk (.range l r inc) sp) := by
  apply JoinOperand.pair pick (fun _ => rfl) (by rintro (_|j) a u miss <;> cases miss <;> rfl)
  intro j hint k le left right
  rw [Check.exprBodyAt.eq_def]
  dsimp only [_root_.Surface.Expr.k]
  apply Walks.bind (left.value (d := j) (by omega))
  intro _
  apply Walks.bind (right.value (d := j) (by omega))
  intro _; exact Walks.pure _

theorem JoinOperand.field {e f sp} (base : JoinOperand s e) :
    JoinOperand s (.mk (.field e f) sp) := by
  apply JoinOperand.enclose (sites := fun n => BodyLimits.Occurrence.visit n (.expr e) >>=
    fun _ => BodyLimits.Occurrence.add .resolution f.span)
    (fun _ => rfl) (fun n => Cost.seq (base.cost n) growsAdd)
    (by rintro (_|j) a u miss <;> cases miss <;> rfl)
  intro n j mode hint le room k a v z run
  obtain ⟨_,_,_,_,call,_,_,last⟩ := fieldRun run
  have saved := (base.frame (mode := mode) (room.split (base.cost n) growsAdd).1).value
    (by omega) call
  cases last with
  | stored _ _ eq => cases eq; exact saved
  | derived _ _ write => exact saved.trans (BodyExpr.Ordinary.nameRecord (wantPassive _) _ _ write)
/-- Pair checking can stop short of a full visit on the right.
Use the intrinsic frame there, and the full frames in reverse order
when the checker requests a hint from the right operand. -/
theorem JoinFrame.siblings {k l r} (left : JoinFrame k l) (right : JoinFrame k r)
    (le : d ≤ checkDepth) :
    Walks (wantPolicy k.key) k (Check.pairAt d l r) := by
  cases d with
  | zero => rw [Check.pairAt]; exact Walks.failure _
  | succ d =>
    rintro a ⟨_,_⟩ u run
    exact Want.pairSteps run
      (fun {_ _ _ _} h => left.value (by omega) h)
      (fun {_ _ _ _} h => right.value (by omega) h)
      (fun {_ _ _ _} h => right.inner (by omega) h)

theorem JoinOperand.paired {op l r sp} (kind : Paired op l)
    (pick : JoinOperand s l ∨ JoinOperand s r) :
    JoinOperand s (.mk (.binary op l r) sp) := by
  apply JoinOperand.pair pick (fun _ => rfl) (by rintro (_|j) a u miss <;> cases miss <;> rfl)
  intro j hint k le left right a v z run
  obtain ⟨_,_,_,rfl,pair⟩ := Want.pairedRun kind run
  exact left.siblings right (by omega) pair

theorem JoinOperand.compare {op l r sp} (kind : ComparisonOp op)
    (pick : JoinOperand s l ∨ JoinOperand s r) :
    JoinOperand s (.mk (.binary op l r) sp) := by
  apply JoinOperand.pair pick (fun _ => rfl) (by rintro (_|j) a u miss <;> cases miss <;> rfl)
  intro j hint k le left right a v z run
  rcases kind with equal | rfl
  · obtain ⟨_,_,_,rfl,_,pair⟩ := Binary.equalityRun (by cases equal <;> simp [Binary.Equality]) run
    exact left.siblings right (by omega) pair
  · obtain ⟨_,_,_,rfl,_,pair,_⟩ := Binary.orderRun run
    exact left.siblings right (by omega) pair

theorem JoinOperand.member {l r sp} (pick : JoinOperand s l ∨ JoinOperand s r) :
    JoinOperand s (.mk (.binary .in_ l r) sp) := by
  apply JoinOperand.pair pick (fun _ => rfl) (by rintro (_|j) a u miss <;> cases miss <;> rfl)
  rintro (_|j) hint k le left right a v z run
  · rw [Check.exprBodyAt.eq_def] at run; contradiction
  rw [Check.exprBodyAt.eq_def] at run
  change (Check.binaryAt (j+1) .in_ l r hint sp).run a = .ok (v,z) at run
  exact Want.membershipSteps run
    (fun {_ _ _ _} h => left.value (by omega) h)
    (fun {_ _ _ _} h => right.value (by omega) h)
    (fun {_ _ _} h => left.inner (by omega) h)
    (fun {_ _ _ _} h => Walks.expectedInt h)
/-- A skipped prefix is charged for its syntax even when the checker
does not stamp it. Only the leaves of that prefix need a value frame. -/
structure JoinSpine (op : _root_.Surface.BinaryOp) (s : Span) (e : SExpr) : Prop where
  cost : ∀ i, Cost s (BodyLimits.Occurrence.visit i (.expr e)) 1
  support : ∀ {i : Nat} {mode : Slots.Mode},
    Room s (BodyLimits.Occurrence.visit i (.expr e)) 1 →
    (e.k ≠ .hole → (focus mode s).clear e.sp) ∧
    ∀ {x}, Want.ChainLeaf op e x → JoinFrame (focus mode s) x

theorem JoinOperand.stop {op e} (one : JoinOperand s e)
    (stop : op = _root_.Surface.BinaryOp.implies ∨ sameLeft op e ≠ true) :
    JoinSpine op s e := by
  refine ⟨one.cost,?_⟩
  intro i mode room
  refine ⟨(one.frame room).clear,?_⟩
  intro x leaf
  cases leaf with
  | first => exact one.frame room
  | left flat _ | right flat => exact ((stop.resolve_left flat) (by cases op <;> rfl)).elim

theorem JoinSpine.extend {op l r sp} (flat : op ≠ _root_.Surface.BinaryOp.implies)
    (pick : JoinSpine op s l ∨ JoinOperand s r) :
    JoinSpine op s (.mk (.binary op l r) sp) := by
  constructor
  · rintro (_|i)
    · intro _ _ run; contradiction
    rw [BodyLimits.Occurrence.visit]
    rcases pick with h | h
    · exact Cost.seq growsAdd (Cost.seq (h.cost i) growsVisit)
    · exact Cost.seq growsAdd (Cost.seq growsVisit (h.cost i))
  rintro (_|i) mode room
  · obtain ⟨_,_,bad,_⟩ := room; contradiction
  rw [BodyLimits.Occurrence.visit] at room
  rcases pick with h | h
  · obtain ⟨root,rest⟩ := room.split growsAdd (Cost.seq (h.cost i) growsVisit)
    refine ⟨fun _ _ => (root.none growsAdd).add,?_⟩
    intro x leaf
    obtain ⟨left,right⟩ := rest.split (h.cost i) growsVisit
    cases leaf with
    | first stop => exact ((stop.resolve_left flat) (by cases op <;> rfl)).elim
    | left _ prev => exact (h.support left).2 prev
    | right => exact .disjoint (child.expr (d := i) fun _ => right.none growsVisit)
  · obtain ⟨root,rest⟩ := room.split growsAdd (Cost.seq growsVisit (h.cost i))
    refine ⟨fun _ _ => (root.none growsAdd).add,?_⟩
    intro x leaf
    obtain ⟨left,right⟩ := rest.split growsVisit (h.cost i)
    cases leaf with
    | first stop => exact ((stop.resolve_left flat) (by cases op <;> rfl)).elim
    | left _ prev => exact .disjoint (prev.good (child.expr (d := i) fun _ => left.none growsVisit))
    | right => exact h.frame right

/-- The outer expression owns the only expected-value wrapper.
The checker schedule supplies a frame for each leaf it visits. -/
theorem JoinSpine.actual {op l r sp}
    (spine : JoinSpine op s (.mk (.binary op l r) sp))
    (walk : ∀ {k : Focus} {j hint}, j+3 ≤ checkDepth →
      (∀ {x}, Want.ChainLeaf op (.mk (.binary op l r) sp) x → JoinFrame k x) →
      Walks (wantPolicy k.key) k (Check.exprBodyAt (j+1) (.mk (.binary op l r) sp) hint)) :
    JoinOperand s (.mk (.binary op l r) sp) := by
  refine ⟨spine.cost,?_⟩
  intro i mode room
  obtain ⟨clear,leaves⟩ := spine.support (mode := mode) room
  refine ⟨clear,?_,?_⟩
  · rintro (_|j) hint le
    · rw [Check.exprBodyAt]; exact Walks.failure _
    exact walk le leaves
  · rintro (_|j) a u _ miss <;> cases miss
    exact Carries.refl _

theorem JoinSpine.chain {op l r sp} (kind : Logical op ∨ Arithmetic op)
    (other : ¬ Paired op l) (flat : op ≠ _root_.Surface.BinaryOp.implies)
    (spine : JoinSpine op s (.mk (.binary op l r) sp)) :
    JoinOperand s (.mk (.binary op l r) sp) := by
  apply spine.actual
  intro k j hint le leaves a v z run
  exact Want.chainSteps kind other run
    (fun x leaf {_ _ _ _} h => (leaves (.left flat leaf)).value (by omega) h)
    (fun {_ _ _ _} h => (leaves (.right flat)).value (by omega) h)

/-- Forget only the fuel index. Both leaves of an inferred first
pair and the right sibling of each later row use the same spine. -/
theorem typedChainLeaf {op x e cost} (kind : TypedOp op)
    (leaf : Want.TypedLeaf op w e x cost) : Want.ChainLeaf op e x := by
  have flat : op ≠ _root_.Surface.BinaryOp.implies := by cases kind <;> intro bad <;> contradiction
  induction leaf with
  | start atomic side =>
    rcases side with rfl | rfl
    · exact .left flat (.first (.inr atomic))
    · exact .right flat
  | left _ ih => exact .left flat ih
  | later => exact .right flat

theorem JoinSpine.typed {op l r sp} (kind : TypedOp op)
    (spine : JoinSpine op s (.mk (.binary op l r) sp)) :
    JoinOperand s (.mk (.binary op l r) sp) := by
  apply spine.actual
  intro k j hint le leaves a v z run
  obtain ⟨i,rfl,tree⟩ := TypedOp.recover kind run
  apply Want.typedSteps kind tree
  intro x cost leaf
  have frame := leaves (typedChainLeaf kind leaf)
  exact ⟨fun {_ _ _ _} h => frame.value (by omega) h,
    fun {_ _ _ _} h => frame.inner (by omega) h⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
