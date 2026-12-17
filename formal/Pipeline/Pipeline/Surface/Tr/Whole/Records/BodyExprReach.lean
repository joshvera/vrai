import Pipeline.Surface.Tr.Whole.Records.BodyExprElements
import Pipeline.Surface.Tr.Whole.Records.BodyExprOperands
import Pipeline.Surface.Tr.Whole.Records.BodyExprWrites

/-! F0019, #440. Selected expression positions and their target scopes. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyEntry (Entry Requested Scope)
open BodyHistory (bindRun scopeRun)
open BodyStmt (RootLookup)

/-- A checked child passed through trAt. Its final index is the
budget for trAt, before any shortcut for a fixed-width literal. -/
inductive Slot :
    Nat → St → ExprKind → Option Check.Ty → Nat →
    Nat → St → SExpr → Option Check.Ty → Nat → Prop where
  | entry {d b xs w n j s e t}
      (pos : RowPosition d b xs (mapWants w).1 (mapWants w).2 j s e t) :
      Slot (d+3) b (.map xs) w n d s e t (n-1-j)
  | seq {d b xs w n j s t}
      (pos : ListPosition d xs b (seqWant w) j s t) :
      Slot (d+4) b (.seq xs) w n d s xs[j]! t (n-1-j)
  | set {d b xs w n m j s t}
      (pos : ListPosition d xs b (setWant w) j s t)
      (budget : m = n ∨ m = n+1) :
      Slot (d+4) b (.set xs) w n d s xs[j]! t (m-1-j)

variable {st b u : St} {rs : BodyLimits.RequestRoots st} {g : Graph} {model : String}
  {r : BodyLimits.Root} {step : Bool} {c : Cx} {Γ : TyEnv} {d fuel : Nat}
  {x : SExpr} {w : Option Check.Ty}

/-- The indices give the depth of exprAt and the fuel of tr. No
expression check or result is an input to a root position. -/
inductive RootSite (rs : BodyLimits.RequestRoots st) (r : BodyLimits.Root) (b : St) :
    Bool → Nat → St → SExpr → Option Check.Ty → Nat → Prop where
  | predicate {x s} (body : r.fn.body = .mk [] x s) :
      RootSite rs r b false (checkDepth-1) b x (some .bool) 998
  | returned {u x s} (body : r.fn.body = .mk [] x s) (form : Ordinary x)
      (probe : (Check.actionCallAt (checkDepth-2) x).run b = .ok (none,u)) :
      RootSite rs r b true (checkDepth-2) u x (some rs.state) 998
  | guard {x s rest tail t} (body : r.fn.body = .mk (.require x s :: rest) tail t) :
      RootSite rs r b true (checkDepth-2) b x (some .bool) 998
  | firstLet {x p s rest tail t} (body : r.fn.body = .mk (.let_ p none x s :: rest) tail t) :
      RootSite rs r b false (checkDepth-1) b x none 997

private theorem rootSuffix (entry : Entry rs step r b c (.graph g model)) {ss e s}
    (body : r.fn.body = .mk ss e s) :
    ∃ a v, BodyStmt.Suffixes (checkDepth-1) (if step then rs.state else .bool) e a step v b ss := by
  obtain ⟨start,finish,_,_,_,_,_,entered,run⟩ := entry.block
  cases step with
  | false =>
    obtain ⟨v,h,_⟩ := run
    rw [body,Check.block,show checkDepth = (checkDepth-1)+1 from rfl,BodyStmt.blockRun] at h
    obtain ⟨_,_,first,loop,_⟩ := scopeRun h
    rw [entered] at first
    cases first
    obtain ⟨_,_,values,_⟩ := bindRun loop
    exact ⟨_,_,BodyStmt.valueSuffixes values⟩
  | true =>
    change (Check.stepBlock r.fn.body rs.state).run start = .ok ((),finish) at run
    rw [body,Check.stepBlock,show checkDepth = (checkDepth-1)+1 from rfl,BodyStmt.stepBlockRun] at run
    obtain ⟨_,_,first,loop,_⟩ := scopeRun run
    rw [entered] at first
    cases first
    exact ⟨_,_,BodyStmt.actionSuffixes loop⟩

theorem rootTrace (entry : Entry rs step r b c (.graph g model))
    (pos : RootSite rs r b step d u x w fuel) :
    ∃ v a, Traced d u x w v a := by
  cases pos with
  | predicate body =>
    obtain ⟨_,_,suffix⟩ := rootSuffix entry body
    cases suffix with
    | value run => exact ⟨_,_,traceExpr run⟩
  | returned body form probe =>
    obtain ⟨_,_,suffix⟩ := rootSuffix entry body
    cases suffix with
    | action run =>
      rcases stepValue (d := checkDepth-2) run form with ⟨_,_,h⟩ | ⟨_,_,h,checked⟩
      · rw [probe] at h; cases h
      · rw [probe] at h; cases h; exact ⟨_,_,checked⟩
  | @guard x sp _ _ _ body =>
    obtain ⟨_,_,suffix⟩ := rootSuffix entry body
    cases suffix with
    | cons head =>
      obtain ⟨_,test⟩ := BodyStmt.guardRun (sp := sp) (d := checkDepth-2) head
      exact ⟨_,_,traceExpr test⟩
  | @firstLet x _ sp _ _ _ body =>
    obtain ⟨_,_,suffix⟩ := rootSuffix entry body
    cases suffix with
    | cons head =>
      obtain ⟨_,_,⟨_,_,_,ann,run,_⟩⟩ := BodyStmt.rhsRun (sp := sp) head
      cases ann
      exact ⟨_,_,traceExpr run⟩

structure Frame (st b : St) (Γ : TyEnv) (c : Cx) : Prop where
  scope : Scope b Γ c
  finalState : c.st = st
  unit : b.cur = c.unit
  owner : b.within = some c.key
  recording : b.record = true
  ordinary : b.staticOnly = false

/-- The two mode bits at the first committed dispatch. This is a
checker invariant, independent of signature lookup or translation. -/
def RecordingModes (h : BodyHistory.History g model st) : Prop :=
  ∀ k p, BodyHistory.pick h.source k = .ok p →
    p.start.record = true ∧ p.start.staticOnly = false

theorem entryFrame {h : BodyHistory.History g model st}
    (modes : RecordingModes h) (entry : Entry rs step r b c (.graph g model))
    (scope : Scope b Γ c) : Frame st b Γ c := by
  obtain ⟨start,_,committed,unit,owner,_,_,entered,_⟩ := entry.block
  have eq := committed.atEntry
  rw [BodyEntry.entryAt,BodyEntry.Recording.input,h.input,BodyHistory.okBind] at eq
  cases pick : BodyHistory.pick h.source r.key with
  | error err => rw [pick] at eq; contradiction
  | ok p =>
    rw [pick,BodyHistory.okBind] at eq
    cases eq
    obtain ⟨recording,ordinary⟩ := modes _ _ pick
    have identity : c.st = st ∧ c.unit = r.unit ∧ c.key = r.key := by
      have req := entry.requested
      suffices c = Cx.forCall st r.unit r.key r.fn.name.text ∨
          c = (Cx.forCall st r.unit r.key r.fn.name.text).bindState r.fn by
        rcases this with rfl | rfl
        · exact ⟨rfl,rfl,rfl⟩
        · unfold Cx.bindState; split <;> exact ⟨rfl,rfl,rfl⟩
      cases step with
      | false => exact .inr req.2
      | true =>
        rcases req with ⟨_,_,cx⟩ | ⟨_,_,cx⟩
        · exact .inl cx
        · exact .inr cx
    cases entered
    exact ⟨scope,identity.1,unit.trans identity.2.1.symm,
      owner.trans (congrArg some identity.2.2.symm),recording,ordinary⟩

/-- A negative probe need only preserve the scope and its owner. It
may have changed caches and other fields of the recording state. -/
def Preserves (a z : St) : Prop :=
  z.body = a.body ∧ z.cur = a.cur ∧ z.within = a.within ∧
    z.record = a.record ∧ z.staticOnly = a.staticOnly

theorem Frame.transport (frame : Frame st b Γ c) (keep : Preserves b u) : Frame st u Γ c := by
  obtain ⟨body,unit,owner,recFlag,stat⟩ := keep
  refine ⟨?_,frame.finalState,unit.trans frame.unit,owner.trans frame.owner,
    recFlag.trans frame.recording,stat.trans frame.ordinary⟩
  constructor
  · rw [body]; exact frame.scope.receiver
  · rw [body]; exact frame.scope.visible

def minusCost (x : SExpr) : Nat :=
  match x.k with | .bitVec _ => 1 | _ => 2

/-- Ordinary equality translates the left operand directly. All other
operands pass through trAt, costing one extra unit of fuel. -/
def equalityFuel (c : Cx) (l r : SExpr) (n : Nat) (left : Bool) : Nat :=
  if left && (bvAt c l.sp <|> bvAt c r.sp).isNone then n-2 else n-3

/-- The two numerical branches of <= and the subset branch all
translate both children at an expected type. -/
def comparisonFuel (op : BinaryOp) (c : Cx) (l r : SExpr) (n : Nat) (left : Bool) : Nat :=
  if left then
    match op with
    | .le => n-3
    | _ => equalityFuel c l r n true
  else n-3

/-- At an expected bit width trAt can construct a literal directly.
Such a key need not have fuel for an additional value visit. -/
inductive BVLiteral : Ty → SExpr → Prop where
  | pos {s w i sp} : BVLiteral (.bv s w) (.mk (.int i) sp)
  | neg {s w i sp p} : BVLiteral (.bv s w) (.mk (.unary .neg (.mk (.int i) p)) sp)

/-- A path starts in an actual recording, with the very graph that
supplies the selected entry. Child edges retain the parent occurrence. -/
inductive VisitPath (rs : BodyLimits.RequestRoots st) (c : Cx) :
    Bool → Nat → St → SExpr → Option Check.Ty → Nat → Prop where
  | root {g m step r b d u x w fuel}
      (checked : Check.checkModel g m true = .ok st)
      (entry : Entry rs step r b c (.graph g m))
      (pos : RootSite rs r b step d u x w fuel) :
      VisitPath rs c true d u x w fuel
  /-- Statement induction also visits these positions after a prefix.
  The suffix fixes both the checker input and the remaining fuel. -/
  | predicate {i b x n Γ} (site : BodyStmt.StmtReached rs false i b [] x n Γ c) :
      VisitPath rs c true i b x (some .bool) n
  | returned {i b z x n Γ} (site : BodyStmt.StmtReached rs true (i+1) b [] x (n+1) Γ c)
      (ordinary : Ordinary x) (probe : (Check.actionCallAt i x).run b = .ok (none,z)) :
      VisitPath rs c true i z x (some rs.state) n
  | guard {i b x s ss tail n Γ}
      (site : BodyStmt.StmtReached rs true (i+1) b (.require x s :: ss) tail (n+1) Γ c) :
      VisitPath rs c true i b x (some .bool) n
  | guardLet {i b p x s ss tail n Γ}
      (site : BodyStmt.StmtReached rs true (i+1) b (.requireLet p x s :: ss) tail n Γ c) :
      VisitPath rs c true i b x none n
  | stored {i b w n x f s}
      (parent : VisitPath rs c true (i+3) b (.mk (.field x f) s) w (n+1))
      (plain : c.wantAtRec c.unit s = none) (field : c.resAtRec c.unit f.span = none) :
      VisitPath rs c true i b x none (n-1)
  | item {i b w n xs s u e t m}
      (parent : VisitPath rs c true (i+3) b (.mk (.tuple xs) s) w (n+1))
      (plain : c.wantAtRec c.unit s = none)
      (pos : Element i b xs (tupleWants xs w) n u e t m) :
      VisitPath rs c true i u e t m
  | argument {i b kind sp w n d a x t m y z τ}
      (parent : VisitPath rs c true i b (.mk kind sp) w (n+1))
      (plain : c.wantAtRec c.unit sp = none)
      (pos : Slot i b kind w n d a x t m)
      (checked : (Check.exprAt d x t).run a = .ok (y,z))
      (layout : Front.lay st Front.layDepth y.ty = some τ)
      (visit : ¬ BVLiteral τ x) :
      VisitPath rs c true d a x t (m-1)
  | component {i b w n x j js s}
      (parent : VisitPath rs c true (i+3) b (.mk (.component x j js) s) w (n+1))
      (plain : c.wantAtRec c.unit s = none) :
      VisitPath rs c true i b x none (n-1)
  | scrutinee {i b w n x arms s}
      (parent : VisitPath rs c true (i+3) b (.mk (.match_ x arms) s) w (n+1))
      (plain : c.wantAtRec c.unit s = none) :
      VisitPath rs c true i b x none n
  | indexed {i b w n x key s}
      (parent : VisitPath rs c true (i+3) b (.mk (.index x key) s) w (n+1))
      (plain : c.wantAtRec c.unit s = none) :
      VisitPath rs c true i b x none n
  | indexKey {i b w n x key s base a t k κ}
      (parent : VisitPath rs c true (i+3) b (.mk (.index x key) s) w (n+1))
      (plain : c.wantAtRec c.unit s = none)
      (checked : (Check.exprAt i x none).run b = .ok (base,a))
      (domain : Domain t base.ty k) (layout : Front.lay st Front.layDepth k = some κ)
      (visit : ¬ BVLiteral κ key) :
      VisitPath rs c true i a key (some k) (n-1)
  | endpoint {i b w n lo hi incl s u x}
      (parent : VisitPath rs c true (i+3) b (.mk (.range lo hi incl) s) w n)
      (plain : c.wantAtRec c.unit s = none)
      (child : (x = lo ∧ u = b) ∨
        (x = hi ∧ ∃ a, (Check.exprAt i lo (some .int)).run b = .ok (a,u))) :
      VisitPath rs c true i u x (some .int) (n-2)
  | negated {i b w n e s}
      (parent : VisitPath rs c true (i+3) b (.mk (.unary .not e) s) w n)
      (plain : c.wantAtRec c.unit s = none) :
      VisitPath rs c true i b e none (n-2)
  | minus {i b w n e s a u}
      (parent : VisitPath rs c true (i+3) b (.mk (.unary .neg e) s) w n)
      (plain : c.wantAtRec c.unit s = none)
      (evaluated : (Check.exprAt i e none).run b = .ok (a,u))
      (nonliteral : ∀ k, e.k ≠ .int k) :
      VisitPath rs c true i b e none (n - minusCost e)
  | operand {i b w n op l r s ty u e t left}
      (parent : VisitPath rs c true (i+6) b (.mk (.binary op l r) s) w n)
      (kind : Paired op l) (plain : c.wantAtRec c.unit s = none)
      (checked : CheckedPair i b l r ty) (pos : PairPosition i b l r left u e t) :
      VisitPath rs c true i u e t (n-3)
  | compared {i b w n op l r s p q a u e t left}
      (parent : VisitPath rs c true (i+6) b (.mk (.binary op l r) s) w n)
      (kind : ComparisonOp op) (plain : c.wantAtRec c.unit s = none)
      (checked : PairOrder i b l r p q a) (pos : PairPosition i b l r left u e t) :
      VisitPath rs c true i u e t (comparisonFuel op c l r n left)
  | arithLeft {actual i j b w n l r s op t p a}
      (parent : VisitPath rs c actual (i+4) b (.mk (.binary op l r) s) w n)
      (kind : Arithmetic op) (chain : actual = true → sameLeft op l = true)
      (plain : c.wantAtRec c.unit s = none) (left : ArithSpine op i t j b l p a) :
      VisitPath rs c (j == i) j b l none (n-3)
  | arithRight {actual i j b w n l r s op t p a}
      (parent : VisitPath rs c actual (i+4) b (.mk (.binary op l r) s) w n)
      (kind : Arithmetic op) (chain : actual = true → sameLeft op l = true)
      (plain : c.wantAtRec c.unit s = none) (left : ArithSpine op i t j b l p a) :
      VisitPath rs c true i a r (some t) (n-3)
  | logicLeft {actual i j b w n l r s op a}
      (parent : VisitPath rs c actual (i+4) b (.mk (.binary op l r) s) w n)
      (logical : Logical op) (plain : c.wantAtRec c.unit s = none)
      (ordinary : op = .implies → j = i) (left : Spine op i j b l a) :
      VisitPath rs c (j == i) j b l (some .bool) (n-3)
  | logicRight {actual i j b w n l r s op a}
      (parent : VisitPath rs c actual (i+4) b (.mk (.binary op l r) s) w n)
      (logical : Logical op) (plain : c.wantAtRec c.unit s = none)
      (ordinary : op = .implies → j = i) (left : Spine op i j b l a) :
      VisitPath rs c true i a r (some .bool) (n-3)

/-- A flattened left intermediate has index false. The translator
visits its syntax but only a true index can enter the checker IH. -/
abbrev ValuePath (rs : BodyLimits.RequestRoots st) (c : Cx) := VisitPath rs c true

section
variable {s a : St} {v y : V}

/-- The checker uses the ordinary wrapper for an inferred operand. A
left-first sibling instead goes straight from recording to pairCheckedV.
The sibling indices are its value and state immediately after recording.
The enclosing comparison fixes both the left input to the join and the
actual pairCheckedV call, including its output state. -/
inductive Finish (rs : BodyLimits.RequestRoots st) (c : Cx) (fuel d : Nat) (s : St) (x : SExpr) :
    Option Check.Ty → V → St → V → St → Prop where
  | full {w : Option Check.Ty} {v y : V} {a z : St}
      (trace : Trace d s x w v a y z) : Finish rs c fuel d s x w v a y z
  | sibling {l v p q : V} {a u z start : St} {n op e sp want}
      (parent : ValuePath rs c (d+2+6) start (.mk (.binary op e x) sp) want n)
      (kind : ComparisonOp op) (plain : c.wantAtRec c.unit sp = none)
      (order : LeftFirst start e x) (lhs : (Check.exprAt (d+2) e none).run start = .ok (l,s))
      (paid : fuel = n-3)
      (body : (Check.exprBodyAt d x (some (Check.siblingTy l.ty))).run s = .ok (v,a))
      (inner : (Check.exprInnerAt (d+1) x (some (Check.siblingTy l.ty))).run s = .ok (v,u))
      (join : (Check.pairCheckedV l v x.sp).run u = .ok ((p,q),z)) :
      Finish rs c fuel d s x (some (Check.siblingTy l.ty)) v a v u

theorem Finish.body {u} (h : Finish rs c fuel d s x w v a y u) :
    (Check.exprBodyAt d x w).run s = .ok (v,a) := by
  cases h with
  | full trace => exact trace.body
  | sibling _ _ _ _ _ _ body _ _ => exact body

theorem Finish.inner {u} (h : Finish rs c fuel d s x w v a y u) :
    ∃ b, (Check.exprInnerAt (d+1) x w).run s = .ok (v,b) := by
  cases h with
  | full trace =>
    obtain ⟨b,inner,_⟩ := trace.continuation
    exact ⟨b,inner⟩
  | sibling _ _ _ _ _ _ _ inner _ => exact ⟨_,inner⟩

theorem Finish.layout {u} (h : Finish rs c fuel d s x w v a y u) : LayoutEq y.ty v.ty := by
  intro st n
  cases h with
  | sibling => rfl
  | full trace =>
    cases w with
    | none => rw [trace.resultEq]
    | some t => exact trace.expectedLayout.trans (compatibleLayout (trace.accepts t rfl)).symm

end

/-- A checked collection slot includes direct literal arguments. Only
slots that need a value translation become recursive value paths. -/
def SlotPath (rs : BodyLimits.RequestRoots st) (c : Cx) (d : Nat)
    (a : St) (x : SExpr) (t : Option Check.Ty) (m : Nat) : Prop :=
  ∃ i b kind sp w n, ValuePath rs c i b (.mk kind sp) w (n+1) ∧
    c.wantAtRec c.unit sp = none ∧ Slot i b kind w n d a x t m

def SlotStable (rs : BodyLimits.RequestRoots st) (c : Cx) : Prop :=
  ∀ {i b x w n y z}, SlotPath rs c i b x w n →
    (Check.exprAt i x w).run b = .ok (y,z) → Preserves b z

/-- For a flattened left branch the path carries the remaining fuel
but does not provide a ValuePath for a recursive call. -/
theorem flattenedLeft {actual i n op l r s a}
    (parent : VisitPath rs c actual (i+4) b (.mk (.binary op l r) s) w n)
    (logical : Logical op) (flat : op ≠ .implies) (plain : c.wantAtRec c.unit s = none)
    (left : Spine op i (i+4) b l a) :
    VisitPath rs c false (i+4) b l (some .bool) (n-3) := by
  have p := VisitPath.logicLeft parent logical plain (fun h => False.elim (flat h)) left
  rw [show ((i+4) == i) = false from beq_eq_false_iff_ne.mpr (by omega)] at p
  exact p

/-- A skipped arithmetic position comes from the accumulator at
that precise subtree, with its own checker input and output states. -/
theorem VisitPath.skippedArithmetic {cx : Cx} {op i l r sp want n}
    (path : VisitPath rs cx false i b (.mk (.binary op l r) sp) want n)
    (kind : Arithmetic op) :
    ∃ d t v z, ArithSpine op d t i b (.mk (.binary op l r) sp) v z := by
  generalize eq : false = actual at path
  cases path <;> try contradiction
  case arithLeft =>
    rename_i left
    cases left with
    | leaf => simp at eq
    | branch prev right ty combine => exact ⟨_,_,_,_,.branch prev right ty combine⟩
  case logicLeft =>
    rename_i logical _ _ _ left
    cases left
    · simp at eq
    · cases kind <;> simp [Logical] at logical

/-- The local projection of #440 Reached and At. Trace is recovered
from the checker. Frame describes the corresponding target bindings. -/
structure ExprReached (rs : BodyLimits.RequestRoots st) (d : Nat) (b : St) (x : SExpr)
    (w : Option Check.Ty) (raw : V) (mid : St) (result : V) (out : St)
    (fuel : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (τ : Ty) : Prop
    extends Trace d b x w raw mid result out, Frame st b Γ c where
  selected : BodyLimits.roots st = .ok rs
  scan : BodyLimits.scan st = .ok ()
  path : ValuePath rs c (d+2) b x w fuel
  functions : Φ = FnTyEnv.empty
  site : BodyLimits.site c x.sp = .ok ()
  layout : Front.lay st Front.layDepth result.ty = some τ

/-- The selected-root projection of checkedExpressions. Neither the
expression result nor its checker run, receiver or scope is assumed.
The site and result layout are the target side of the induction. -/
theorem checkedReached (hc : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (scan : BodyLimits.scan st = .ok ()) :
    ∃ h : BodyHistory.History g model st, RootLookup h → RecordingModes h →
      ∀ {step r c Γ}, Requested rs step r c → BodyStmt.StateBinding rs r c Γ →
      ∃ b, Entry rs step r b c (.graph g model) ∧ Frame st b Γ c ∧
        ∀ {d u x w fuel}, RootSite rs r b step d u x w fuel →
        ∃ i raw mid v a, d = i+2 ∧ Trace i u x w raw mid v a ∧
          (∀ τ, BodyLimits.site c x.sp = .ok () →
            Front.lay st Front.layDepth v.ty = some τ →
            (step = true → Ordinary x →
              (Check.actionCallAt (checkDepth-2) x).run b = .ok (none,u) → Preserves b u) →
            ExprReached rs i u x w raw mid v a fuel FnTyEnv.empty Γ c τ) := by
  obtain ⟨h,roots⟩ := BodyStmt.checkedRoot hc selected
  refine ⟨h,?_⟩
  intro lookup modes step r c Γ request binding
  obtain ⟨b,entry,_,scope⟩ := roots lookup request
  have frame := entryFrame modes entry (scope Γ binding)
  refine ⟨b,entry,frame,?_⟩
  intro d u x w fuel pos
  obtain ⟨v,a,i,raw,mid,rfl,trace⟩ := rootTrace entry pos
  refine ⟨i,raw,mid,v,a,rfl,trace,?_⟩
  intro τ site result probe
  refine ⟨trace,?_,selected,scan,.root hc entry pos,rfl,site,result⟩
  generalize i + 2 = n at pos
  cases pos with
  | returned _ form miss => exact frame.transport (probe rfl form miss)
  | predicate | guard | firstLet => exact frame

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
