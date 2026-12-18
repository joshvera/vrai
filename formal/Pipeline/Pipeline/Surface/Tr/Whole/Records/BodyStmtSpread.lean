import Pipeline.Surface.Tr.Whole.Records.BodyStmtBinaryTerms
import Pipeline.Surface.Tr.Whole.Records.BodyStmtTuples
import Pipeline.Surface.Tr.Whole.Records.BodyStmtQuantified
import Pipeline.Surface.Tr.Whole.Records.BodyRecordStructScan
import Pipeline.Surface.Tr.Whole.Records.BodyRecordReceiver
import Pipeline.Surface.Tr.Whole.Records.BodyStmtIntervals
import Pipeline.Surface.Tr.Whole.Records.BodyValueTail

/-! F0019, #440. A spread is checked after the explicit entries.
Its exit is the exit of the struct body, before the two outer writes. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyRecords (CheckedSpread ValueSlot)

variable {c : Cx} {Γ : TyEnv} {d n id : Nat} {b z u m st : St} {e x : SExpr}
  {w : Option Check.Ty} {v : V}

/-- The value checker excludes incomplete conditionals and action-only
syntax. A generic path also needs an actual member to produce a value. -/
theorem checkedRhsForm (run : (Check.exprAt d e w).run b = .ok (v,z)) :
    ¬ BodyLayout.NonValue e.k ∧ ¬ ∃ p ts, e.k = .genericPath p ts none := by
  obtain ⟨k,s⟩ := e
  refine ⟨fun bad => BodyLayout.NonValue.impossible bad run,?_⟩
  rintro ⟨p,ts,eq⟩
  change k = .genericPath p ts none at eq
  subst k
  obtain ⟨i,_,_,_,trace⟩ := BodyExpr.traceExpr run
  have checked := trace.body
  cases i with
  | zero => rw [Check.exprBodyAt] at checked; contradiction
  | succ i =>
    rw [Check.exprBodyAt.eq_def] at checked
    simp only [_root_.Surface.Expr.k] at checked
    obtain ⟨_,_,_,bad⟩ := BodyHistory.bindRun checked
    contradiction

namespace Braces

/-- The committed result and the final child share a checker interval,
but have distinct recorded spans. -/
structure Sites (c : Cx) (d : Nat) (b : St) (e : SExpr) (w : Option Check.Ty) (z : St) : Prop where
  active : c.active = [c.key]
  fresh : c.temp "base" ∉ c.live
  parent : TypeWrite.Survives c z e.sp
  spread : ∀ {i p args gs x s m id y u}, d = i+4 → e = .mk (.struct p args gs (some x)) s →
    CheckedSpread i b p args gs s w m x id →
    (Check.exprAt i x (some (.def_ id))).run m = .ok (y,u) →
    ∀ {e t}, BodyLayout.InsideValue m u x e t → TypeWrite.Survives c t e.sp

/-- A nested recording inside the actual child interval also satisfies
the records traversal's slot condition for this checker run. -/
theorem nestedSlot (run : (Check.exprAt d e w).run b = .ok (v,z))
    (nested : BodyLayout.InsideValue b z e x u) : ValueSlot x u d b e w := by
  refine ⟨nested.cost,?_⟩
  intro mode n value finish k h active room actual
  rw [run] at actual
  cases actual
  exact nested.protect h active room

theorem sites {rs : BodyLimits.RequestRoots st} {act pat ann sp xs tail a}
    (here : StmtReached rs act (if act then d+1 else d) a (.let_ pat ann e sp :: xs) tail (n+1) Γ c)
    (selected : BodyLimits.roots st = .ok rs)
    (start : BeforeRhs (p := pat) act d a ann e w b)
    (run : (Check.exprAt d e w).run b = .ok (v,z))
    (slot : TypeWrite.Survives c z e.sp) : Sites c d b e w z := by
  refine ⟨here.frame.active,here.path.recordBaseFresh c,slot,?_⟩
  intro i p args gs x s m id y u depth eq last child
  subst d e
  intro y' t nested
  have pin := (nestedSlot child nested).spread last
  apply here.rhsSlots selected start run trivial
  refine ⟨nested.later.trans ?_,pin.cost,fun h active room => pin.protect h active room run⟩
  obtain ⟨_,_,body,post⟩ := BodyLayout.expressionInterval run
  obtain ⟨actual,_,_,_,_,base⟩ := last
  rw [actual] at body
  cases body
  rw [child] at base
  cases base
  exact post

private theorem nominal {t : Check.Ty} (h : Check.compatible t (.def_ id) = true) :
    t = .def_ id := by
  rw [Check.compatible.eq_def] at h
  split at h
  · exact eq_of_beq (by assumption)
  · cases t <;> contradiction

/-- Neither recording wrapper changes a nominal type. This also
identifies the slot of the base, checked against the same owner. -/
theorem nominalRead {raw mid}
    (trace : BodyExpr.Trace d b e w raw mid v z)
    (active : b.record = true) (keep : TypeWrite.Survives c z e.sp)
    (kind : raw.ty = .def_ id) : c.tyAtRec c.unit e.sp = some (.def_ id) := by
  obtain ⟨_,_,_,run⟩ := trace.continuation
  obtain ⟨t,read,ok,_⟩ := TypeWrite.agreement run active keep
  have eq : v.ty = .def_ id := by
    rw [trace.resultEq]
    cases w with
    | none => exact kind
    | some dst =>
      have accepted := trace.accepts dst rfl
      rw [kind,Check.compatible.eq_def] at accepted
      split at accepted
      · have same : Check.Ty.def_ id = dst := eq_of_beq (by assumption)
        subst dst
        simp [Check.coerce,kind,Check.needsCoerce]
      · cases dst <;> contradiction
  rw [eq] at ok
  exact read.trans (congrArg some (nominal ok))

open BodyLimits (Scanned AtTypeScan)
open Front (lay layDepth)

/-- A set field translated at its expected type gives the element
list one more step than the ordinary literal branch. -/
theorem moreList {k : Nat} {τ} {xs} {terms : List (Tm .empty Γ τ)}
    (run : trListAt k .empty Γ c τ xs = .ok terms) :
    trListAt (k+1) .empty Γ c τ xs = .ok terms := by
  induction xs generalizing k terms with
  | nil =>
    cases k with
    | zero => rw [trListAt] at run; contradiction
    | succ => rw [trListAt] at run ⊢; exact run
  | cons e es ih =>
    cases k with
    | zero => rw [trListAt] at run; contradiction
    | succ k =>
      rw [trListAt] at run ⊢
      cases head : trAt k .empty Γ c τ e with
      | error => rw [head] at run; contradiction
      | ok t =>
        rw [head] at run
        rw [Fuel.atType (Nat.le_succ k) head]
        cases tail : trListAt k .empty Γ c τ es with
        | error => rw [tail] at run; contradiction
        | ok ts => rw [tail] at run; rw [ih tail]; exact run

theorem setList {s : Span} {k : Nat} {sign width xs}
    (skip : c.wantAtRec c.unit s = none ∨ c.met = some (c.unit,s.lo,s.hi))
    (read : BodyExpr.NumericRead c s (.set (.bv sign width)))
    (value : ∃ a, tr k .empty Γ c (.mk (.set xs) s) = .ok ⟨.set (.bv sign width),a⟩) :
    ∃ ts, trListAt k .empty Γ c (.bv sign width) xs = .ok ts := by
  obtain ⟨_,run⟩ := value
  cases k with
  | zero => rw [tr] at run; contradiction
  | succ k =>
    have typed : c.tyAt s = .ok (.set (.bv sign width)) := markedRead (mark := c.met) read
    rcases skipMeeting (mark := c.met) skip with plain | ⟨_,plain,off⟩ <;>
      simp only [tr, *, Bind.bind,Except.bind] at run
    all_goals
      cases list : trListAt k .empty Γ c (.bv sign width) xs with
      | error => rw [list] at run; contradiction
      | ok ts => exact ⟨ts,moreList list⟩

/-- Only an active conversion changes the context used by ordinary
set translation. In that case the expected-type visit still needs the
elements translated in the caller's context. -/
def FieldValue (k : Nat) (Γ : TyEnv) (c : Cx) (e : SExpr) (τ : Ty) : Prop :=
  (∃ a, tr k .empty Γ c e = .ok ⟨τ,a⟩) ∧
  ∀ {xs s sign width}, e = .mk (.set xs) s → τ = .set (.bv sign width) → xs ≠ [] →
    c.wantAtRec c.unit s ≠ none → c.met ≠ some (c.unit,s.lo,s.hi) →
    ∃ ts, trListAt k .empty Γ c (.bv sign width) xs = .ok ts

theorem fieldReady {k τ} (read : BodyExpr.NumericRead c e.sp τ)
    (child : FieldValue k Γ c e τ) : BodyExpr.Ready k .empty Γ c e τ := by
  by_cases set : ∃ es, e.k = .set es
  case neg => exact BodyExpr.readyOfValue set child.1
  obtain ⟨kind,s⟩ := e
  obtain ⟨es,eq⟩ := set
  change kind = .set es at eq
  subst kind
  apply BodyExpr.setReady child.1
  intro sign width layout nonempty
  subst τ
  by_cases skip : c.wantAtRec c.unit s = none ∨ c.met = some (c.unit,s.lo,s.hi)
  · exact setList skip read child.1
  · exact child.2 rfl rfl nonempty (fun h => skip (.inl h)) (fun h => skip (.inr h))

open BodyLimits.Failure (charge)

/-- Ordinary translation runs the checked children under the parent's
conversion marker. A conflicting recorded destination still needs a
separate translation until recording agreement rules it out. -/
def Parts (k : Nat) (Γ : TyEnv) (c : Cx) (e : SExpr) (τ : Ty)
    (children : Option (Nat × Nat × Nat) → Prop) : Prop :=
  match c.wantAtRec c.unit e.sp with
  | none => children c.met
  | some dst =>
    (lay c.st layDepth dst = some τ → children (some (c.unit,e.sp.lo,e.sp.hi))) ∧
    (lay c.st layDepth dst ≠ some τ → ∃ a, tr k .empty Γ c e = .ok ⟨τ,a⟩)

theorem fromParts {k τ} {children : Option (Nat × Nat × Nat) → Prop}
    (fresh : c.met = none) (frame : BodyExpr.Frame c.st m Γ c)
    (run : (Check.exprAt d e w).run m = .ok (v,u))
    (slot : TypeWrite.Survives c u e.sp)
    (seen : Scanned 999 (scanCx c) k (.value e))
    (work : Parts k Γ c e τ children)
    (assemble : ∀ {mark}, (c.wantAtRec c.unit e.sp = none ∨
        mark = some (c.unit,e.sp.lo,e.sp.hi)) → children mark →
      ∃ a, tr (k - charge c e.sp) .empty Γ { c with met := mark } e = .ok ⟨τ,a⟩) :
    ∃ a, tr k .empty Γ c e = .ok ⟨τ,a⟩ := by
  obtain ⟨kind,s⟩ := e
  unfold Parts at work
  simp only [_root_.Surface.Expr.sp] at work assemble
  cases want : c.wantAtRec c.unit s with
  | none =>
    rw [want] at work
    simpa only [charge,want,Option.isSome_none,Bool.false_eq_true,↓reduceIte,Nat.sub_zero]
      using assemble (.inl want) work
  | some dst =>
    rw [want] at work
    obtain ⟨main,other⟩ := work
    by_cases same : lay c.st layDepth dst = some τ
    case neg => exact other same
    have inner := assemble (.inr rfl) (main same)
    obtain ⟨src,source,_⟩ := TypeWrite.agreement run frame.recording slot
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (BodyRecords.valueRoom seen).2)
    rw [show charge c s = 1 by simp [charge,want]] at inner
    exact rhsMeet fresh (scannedSite seen) source want same inner

/-- A marked bit-vector set has two element contexts, since the
expected-type path reads the list without the outer conversion. -/
def ListWork (k d : Nat) (Γ : TyEnv) (c : Cx) (b : St) (seq : Bool) (x : SExpr)
    (xs : List SExpr) (s : Span) (w : Option Check.Ty) (τ : Ty) : Prop :=
  let elements := fun mark => ListChildren 998 c Γ mark (d-4) b (x::xs)
    (if seq then BodyExpr.seqWant w else BodyExpr.setWant w) (k - charge c s - 1)
  Parts k Γ c (.mk (listShape seq (x::xs)) s) τ elements ∧
    (c.wantAtRec c.unit s ≠ none → seq = false → ∀ sign width,
      τ = .set (.bv sign width) → elements c.met)

theorem listReady {k τ seq xs s}
    (fresh : c.met = none) (frame : BodyExpr.Frame c.st m Γ c)
    (run : (Check.exprAt d (.mk (listShape seq (x::xs)) s) w).run m = .ok (v,u))
    (slot : TypeWrite.Survives c u s)
    (seen : Scanned 999 (scanCx c) k (.value (.mk (listShape seq (x::xs)) s)))
    (layout : lay c.st layDepth v.ty = some τ)
    (work : ListWork k d Γ c m seq x xs s w τ) :
    BodyExpr.Ready k .empty Γ c (.mk (listShape seq (x::xs)) s) τ := by
  have read := rhsNumericRead run frame slot layout
  apply fieldReady read
  refine ⟨fromParts fresh frame run slot seen work.1
    (fun skip children => rhsList skip run frame read seen layout children),?_⟩
  intro ys pos sign width eq bits _ marked _
  cases seq with
  | true => cases eq
  | false =>
    cases eq
    obtain ⟨σ,shape,room,ts,terms⟩ :=
      listValues run frame seen layout (work.2 marked rfl sign width bits)
    simp only [Bool.false_eq_true,↓reduceIte] at shape
    cases shape.symm.trans bits
    have cost : charge c s = 1 := by
      cases want : c.wantAtRec c.unit s with
      | none => exact (marked want).elim
      | some => simp [charge,want]
    rw [cost] at room terms
    have extra := moreList (moreList (c := c) terms)
    rw [show k - 1 - 1 + 1 + 1 = k by omega] at extra
    exact ⟨ts,extra⟩

/-- Reduce supported field forms to their checked children. The fallback
still requires the ordinary translation of the whole field. -/
def FieldWork (k d : Nat) (Γ : TyEnv) (c : Cx) (b : St) (e : SExpr)
    (w : Option Check.Ty) (τ : Ty) : Prop :=
  match e.k with
  | .quant .all bs block => Parts k Γ c e τ fun mark =>
      Quantified.Inputs 998 { c with met := mark } Γ (k - charge c e.sp) (d-4) b true bs block e.sp
  | .quant .exists_ bs block => Parts k Γ c e τ fun mark =>
      Quantified.Inputs 998 { c with met := mark } Γ (k - charge c e.sp) (d-4) b false bs block e.sp
  | .match_ x arms => Parts k Γ c e τ fun mark =>
      MatchRhs.Inputs 998 { c with met := mark } Γ (k - charge c e.sp) (d-3) b x arms e.sp w τ
  | .path p => Parts k Γ c e τ fun mark =>
      Paths.ConstantChild 998 c Γ mark (k - charge c e.sp - 2) p e.sp τ
  | .genericPath _ _ (some _) => Parts k Γ c e τ fun _ => True
  | .field x f => Parts k Γ c e τ fun mark =>
      Fields.Inputs 998 { c with met := mark } Γ (k - charge c e.sp) (d-3) b x f τ
  | .binary op l r => Parts k Γ c e τ fun mark =>
      Binary.Inputs 998 { c with met := mark } Γ (k - charge c e.sp) d b op l r e.sp w τ
  | .unary .not x => Parts k Γ c e τ fun mark =>
      EntryChild { c with met := mark } Γ (k - charge c e.sp - 1) (d-3) b x none 998
  | .unary .neg x => Parts k Γ c e τ fun mark =>
      MinusOperand 998 { c with met := mark } Γ (k - charge c e.sp - 1) (d-3) b x
  | .component x _ _ => Parts k Γ c e τ fun mark =>
      EntryChild { c with met := mark } Γ (k - charge c e.sp - 1) (d-3) b x none 998
  | .index x key => Parts k Γ c e τ fun mark =>
      IndexChildren 998 { c with met := mark } Γ (k - charge c e.sp - 1) (d-3) b x key
  | .block blk => Parts k Γ c e τ fun mark =>
      Nested.Inputs { c with met := mark } Γ (k - charge c e.sp - 1) 997 (d-4) b w blk τ
  | .if_ test yes (some no) => Parts k Γ c e τ fun mark =>
      Conditional.Inputs 998 { c with met := mark } Γ (k - charge c e.sp) (d-4)
        b w test yes no e.sp τ
  | .range lo hi _ => Parts k Γ c e τ fun mark =>
      Endpoints 998 { c with met := mark } Γ (k - charge c e.sp - 1) (d-3) b lo hi
  | .map (x::xs) => Parts k Γ c e τ fun mark =>
      ∀ {κ υ}, τ = .map κ υ →
        RowChildren 998 { c with met := mark } Γ (k - charge c e.sp - 1) (d-3) b (x::xs)
          (BodyExpr.mapWants w).1 (BodyExpr.mapWants w).2 κ υ
  | .tuple (x::xs) => Parts k Γ c e τ fun mark =>
      TupleChildren 998 c Γ mark (d-3) b (x::xs) (BodyExpr.tupleWants (x::xs) w)
        (k - charge c e.sp - 1)
  | .set (x::xs) => ListWork k d Γ c b false x xs e.sp w τ
  | .seq (x::xs) => ListWork k d Γ c b true x xs e.sp w τ
  | _ => ¬ BodyLayout.NonValue e.k → (¬ ∃ p ts, e.k = .genericPath p ts none) →
      ∃ a, tr k .empty Γ c e = .ok ⟨τ,a⟩

theorem fieldTerm {k τ} (space : EntrySpace c) (ms : MatchSpace c)
    (support : Quantified.Support c) (depth : k+3 ≤ d) (indices : RhsIndices m w)
    (fresh : c.met = none) (frame : BodyExpr.Frame c.st m Γ c)
    (run : (Check.exprAt d e w).run m = .ok (v,u))
    (slot : TypeWrite.Survives c u e.sp)
    (seen : Scanned 999 (scanCx c) k (.value e))
    (layout : lay c.st layDepth v.ty = some τ)
    (tables : RhsTables c m u) (slots : RhsSlots c m u e)
    (work : FieldWork k d Γ c m e w τ) :
    BodyExpr.Ready k .empty Γ c e τ := by
  obtain ⟨kind,s⟩ := e
  unfold FieldWork at work
  split at work
  · rename_i bs block eq
    change kind = .quant .all bs block at eq
    subst kind
    cases block
    apply BodyExpr.readyOfValue (by rintro ⟨_,h⟩; cases h)
    exact fromParts fresh frame run slot seen work
      (fun skip children => Quantified.rhsBoolean true support fresh skip run frame indices tables slots seen layout children)
  · rename_i bs block eq
    change kind = .quant .exists_ bs block at eq
    subst kind
    cases block
    apply BodyExpr.readyOfValue (by rintro ⟨_,h⟩; cases h)
    exact fromParts fresh frame run slot seen work
      (fun skip children => Quantified.rhsBoolean false support fresh skip run frame indices tables slots seen layout children)
  · rename_i x arms eq
    change kind = .match_ x arms at eq
    subst kind
    apply BodyExpr.readyOfValue (by rintro ⟨_,h⟩; cases h)
    exact fromParts fresh frame run slot seen work
      (fun skip children => MatchRhs.rhsMatch ms.tags fresh ms.scope ⟨ms.unit,depth⟩
        skip run frame tables indices slots seen (rhsNumericRead run frame slot layout) children)
  · rename_i p eq
    change kind = .path p at eq
    subst kind
    apply BodyExpr.readyOfValue (by rintro ⟨_,h⟩; cases h)
    exact fromParts fresh frame run slot seen work
      (fun skip children => Paths.plain skip run frame tables seen layout
        (rhsNumericRead run frame slot layout) children)
  · rename_i p args name eq
    change kind = .genericPath p args (some name) at eq
    subst kind
    apply BodyExpr.readyOfValue (by rintro ⟨_,h⟩; cases h)
    exact fromParts fresh frame run slot seen work
      (fun skip _ => Paths.generic skip run frame tables seen layout)
  · rename_i x f eq
    change kind = .field x f at eq
    subst kind
    apply BodyExpr.readyOfValue (by rintro ⟨_,h⟩; cases h)
    exact fromParts fresh frame run slot seen work
      (fun skip children => Fields.rhsField fresh skip run frame tables slots seen layout children)
  · rename_i op l r eq
    change kind = .binary op l r at eq
    subst kind
    apply BodyExpr.readyOfValue (by rintro ⟨_,h⟩; cases h)
    exact fromParts fresh frame run slot seen work
      (fun skip children => Binary.rhsBinary fresh skip run frame seen layout children)
  · rename_i x eq
    change kind = .unary .not x at eq
    subst kind
    apply BodyExpr.readyOfValue (by rintro ⟨_,h⟩; cases h)
    exact fromParts fresh frame run slot seen work
      (fun skip children => rhsNot fresh skip run frame slots seen layout children)
  · rename_i x eq
    change kind = .unary .neg x at eq
    subst kind
    apply BodyExpr.readyOfValue (by rintro ⟨_,h⟩; cases h)
    exact fromParts fresh frame run slot seen work
      (fun skip children => rhsMinus fresh skip run frame slots
        (rhsNumericRead run frame slot layout) seen layout children)
  · rename_i x j js eq
    change kind = .component x j js at eq
    subst kind
    apply BodyExpr.readyOfValue (by rintro ⟨_,h⟩; cases h)
    exact fromParts fresh frame run slot seen work
      (fun skip children => rhsComponent fresh skip run frame slots seen layout children)
  · rename_i x key eq
    change kind = .index x key at eq
    subst kind
    apply BodyExpr.readyOfValue (by rintro ⟨_,h⟩; cases h)
    exact fromParts fresh frame run slot seen work
      (fun skip children => rhsIndex fresh skip run frame slots seen layout children)
  · rename_i blk eq
    change kind = .block blk at eq
    subst kind
    apply BodyExpr.readyOfValue (by rintro ⟨_,h⟩; cases h)
    exact fromParts fresh frame run slot seen work
      (fun skip children => Nested.rhsBlock fresh skip run frame seen layout children)
  · rename_i test yes no eq
    change kind = .if_ test yes (some no) at eq
    subst kind
    apply BodyExpr.readyOfValue (by rintro ⟨_,h⟩; cases h)
    exact fromParts fresh frame run slot seen work
      (fun skip children => Conditional.rhsIf fresh skip run frame
        (rhsNumericRead run frame slot layout) seen layout children)
  · rename_i lo hi closed eq
    change kind = .range lo hi closed at eq
    subst kind
    apply BodyExpr.readyOfValue (by rintro ⟨_,h⟩; cases h)
    exact fromParts fresh frame run slot seen work
      (fun skip children => rhsRange fresh skip run frame seen layout children)
  · rename_i x xs eq
    change kind = .map (x::xs) at eq
    subst kind
    apply BodyExpr.readyOfValue (by rintro ⟨_,h⟩; cases h)
    exact fromParts fresh frame run slot seen work
      (fun skip children => rhsMap space fresh skip run frame
        (rhsNumericRead run frame slot layout) seen layout children)
  · rename_i x xs eq
    change kind = .tuple (x::xs) at eq
    subst kind
    apply BodyExpr.readyOfValue (by rintro ⟨_,h⟩; cases h)
    exact fromParts fresh frame run slot seen work
      (fun skip children => rhsTuple skip run frame seen layout children)
  · rename_i x xs eq
    change kind = .set (x::xs) at eq
    subst kind
    exact listReady (seq := false) (x := x) (xs := xs) fresh frame run slot seen layout work
  · rename_i x xs eq
    change kind = .seq (x::xs) at eq
    subst kind
    exact listReady (seq := true) (x := x) (xs := xs) fresh frame run slot seen layout work
  · rename_i noSet _
    apply fieldReady (rhsNumericRead run frame slot layout)
    obtain ⟨value,member⟩ := checkedRhsForm run
    refine ⟨work value member,?_⟩
    intro ys pos sign width eq _ ne
    cases eq
    cases ys with
    | nil => contradiction
    | cons => exact (noSet _ _ rfl).elim

/-- A nonempty set literal has a set type and cannot check as the
nominal spread base. An empty set uses ordinary translation even at
a set-of-bits layout. A one-field record can have such a layout. -/
theorem baseAt {y k τ}
    (run : (Check.exprAt d x (some (.def_ id))).run m = .ok (y,u))
    (value : ∃ a, tr k .empty Γ c x = .ok ⟨τ,a⟩) :
    ∃ a, trAt (k+1) .empty Γ c τ x = .ok a := by
  by_cases set : ∃ es, x.k = .set es
  case neg => exact (BodyExpr.readyOfValue set value).2
  obtain ⟨kind,s⟩ := x
  obtain ⟨es,eq⟩ := set
  change kind = .set es at eq
  subst kind
  cases es with
  | nil => exact (BodyExpr.setReady value (by intros; contradiction)).2
  | cons =>
    obtain ⟨i,_,_,_,trace⟩ := BodyExpr.traceExpr run
    have ty := nominal (trace.accepts _ rfl)
    have body := trace.body
    cases i with
    | zero => rw [Check.exprBodyAt] at body; contradiction
    | succ i =>
      obtain ⟨_,_,_,setTy,_⟩ := BodyExpr.setRun body
      rw [ty] at setTy
      contradiction

/-- The name resolution survives the row even when the enclosing
expression spends one step on a recorded conversion. -/
theorem localValue {k τ depth mark s} {p : _root_.Surface.Path}
    (localPath : BodyRecords.LocalPath m p)
    (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi))
    (frame : BodyExpr.Frame c.st m Γ c) (post : RhsSuffix c u)
    (run : (Check.exprAt d (.mk (.path p) s) w).run m = .ok (v,u))
    (seen : Scanned (depth+1) (scanCx c) k (.value (.mk (.path p) s)))
    (layout : lay c.st layDepth v.ty = some τ) :
    ∃ a, tr (k - BodyLimits.Failure.charge c s) .empty Γ { c with met := mark }
      (.mk (.path p) s) = .ok ⟨τ,a⟩ := by
  obtain ⟨room,clean⟩ := Paths.scan .plain seen
  obtain ⟨i,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
  have body := trace.body
  have intrinsic := trace.intrinsicLayout.trans layout
  have later := post.body run body
  cases i with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ i =>
    obtain ⟨x,t,info,seg,visible⟩ := localPath
    rw [Check.exprBodyAt.eq_def] at body
    dsimp only [Expr.k] at body
    obtain ⟨ty,note⟩ := BodyRecords.localPathRun seg visible body
    have eff := (BodyHistory.Pass.Safe.noteRes _ _).run (b := true) note
    have owner := congrArg Prod.fst (BodyLayout.PathVisit.resOwner note)
    have hit := Paths.read later note (eff.record.trans frame.recording)
      (eff.cur.trans frame.unit) (owner.trans frame.owner) clean
    rw [ty] at intrinsic
    obtain ⟨j,eq⟩ : ∃ j, k - BodyLimits.Failure.charge c s = j+2 := ⟨k - BodyLimits.Failure.charge c s - 2,by omega⟩
    rw [eq,Paths.unwrapped .simple skip]
    exact Paths.lexical frame intrinsic visible hit

/-- A direct spread reads the frame after the explicit fields. The
path resolution belongs to the name span, independently of the type
and conversion slots on the enclosing expression. -/
theorem directBase {k τ depth}
    (direct : BodyRecords.DirectReceiver m c x)
    (frame : BodyExpr.Frame c.st m Γ c) (post : RhsSuffix c u)
    (run : (Check.exprAt d x w).run m = .ok (v,u))
    (seen : Scanned (depth+1) (scanCx c) k (.value x))
    (layout : lay c.st layDepth v.ty = some τ) :
    ∃ a, tr k .empty Γ c x = .ok ⟨τ,a⟩ := by
  cases direct with
  | path loc plain =>
    simpa only [BodyLimits.Failure.charge,plain,Option.isSome_none,Bool.false_eq_true,
      ↓reduceIte,Nat.sub_zero] using localValue (mark := c.met) loc (.inl plain) frame post run seen layout
  | self plain =>
    obtain ⟨i,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
    have body := trace.body
    have intrinsic := trace.intrinsicLayout.trans layout
    cases i with
    | zero => rw [Check.exprBodyAt] at body; contradiction
    | succ i =>
      obtain ⟨has,ty⟩ := BodyExpr.selfRun body
      obtain ⟨_,_,read,laid,bound⟩ := frame.scope.receiver has
      rw [ty] at intrinsic
      cases intrinsic.symm.trans laid
      obtain ⟨_,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (BodyRecords.valueRoom seen).2)
      exact ⟨_,BodyExpr.receiver plain read bound⟩

/-- Both explicit fields and spread bases have their own checked
value scan. Direct reads, leaves and empty literals use no recursive
translation hypothesis when there is no conversion to apply. -/
def DirectValue (b : St) (c : Cx) (e : SExpr) : Prop :=
  BodyRecords.DirectReceiver b c e ∨
    (RhsLeaf e ∨ EmptyRhs e.k) ∧ c.wantAtRec c.unit e.sp = none

theorem directReady {k τ depth}
    (direct : DirectValue m c x) (frame : BodyExpr.Frame c.st m Γ c)
    (post : RhsSuffix c u) (run : (Check.exprAt d x w).run m = .ok (v,u))
    (slot : TypeWrite.Survives c u x.sp)
    (seen : Scanned (depth+1) (scanCx c) k (.value x))
    (layout : lay c.st layDepth v.ty = some τ) :
    BodyExpr.Ready k .empty Γ c x τ := by
  rcases direct with receiver | ⟨leaf | empty,plain⟩
  · exact BodyExpr.readyOfValue (by
      cases receiver <;> rintro ⟨_,bad⟩ <;> contradiction)
      (directBase receiver frame post run seen layout)
  · exact rhsLeafReady leaf plain run frame slot seen layout
  · have value := rhsEmpty (m := c.met) empty (.inl plain) run frame slot seen layout
    rw [show k - BodyLimits.Failure.charge c x.sp = k by simp [BodyLimits.Failure.charge,plain]] at value
    apply fieldReady (rhsNumericRead run frame slot layout)
    refine ⟨value,?_⟩
    intro xs s sign width eq _ _ marked
    subst x
    exact (marked plain).elim

/-- A matching destination can be discharged from the scan. This
does not presume that an arbitrary recorded target has this layout. -/
def Converted (m : St) (c : Cx) (x : SExpr) (τ : Ty) : Prop :=
  c.met = none ∧ (∃ dst, c.wantAtRec c.unit x.sp = some dst ∧ lay c.st layDepth dst = some τ) ∧
    (RhsLeaf x ∨ EmptyRhs x.k ∨ ∃ p, x.k = .path p ∧ BodyRecords.LocalPath m p)

theorem convertedReady {k τ depth}
    (direct : Converted m c x τ) (frame : BodyExpr.Frame c.st m Γ c)
    (post : RhsSuffix c u) (run : (Check.exprAt d x w).run m = .ok (v,u))
    (slot : TypeWrite.Survives c u x.sp)
    (seen : Scanned (depth+1) (scanCx c) k (.value x))
    (layout : lay c.st layDepth v.ty = some τ) :
    BodyExpr.Ready k .empty Γ c x τ := by
  obtain ⟨fresh,⟨dst,want,target⟩,form⟩ := direct
  have read := rhsNumericRead run frame slot layout
  apply fieldReady read
  constructor
  · have inner : ∃ a, tr (k-1) .empty Γ { c with met := some (c.unit,x.sp.lo,x.sp.hi) }
        x = .ok ⟨τ,a⟩ := by
      rcases form with leaf | empty | ⟨p,eq,loc⟩
      · exact markedLeaf leaf want run frame slot seen layout
      · simpa only [BodyLimits.Failure.charge,want,Option.isSome_some,↓reduceIte] using
          rhsEmpty (m := some (c.unit,x.sp.lo,x.sp.hi)) empty (.inr rfl) run frame slot seen layout
      · obtain ⟨kind,s⟩ := x
        change kind = .path p at eq
        subst kind
        change c.wantAtRec c.unit s = some dst at want
        simpa only [Expr.sp,BodyLimits.Failure.charge,want,Option.isSome_some,↓reduceIte] using
          localValue (mark := some (c.unit,s.lo,s.hi)) loc (.inr rfl) frame post run seen layout
    obtain ⟨src,source,_⟩ := TypeWrite.agreement run frame.recording slot
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (BodyRecords.valueRoom seen).2)
    obtain ⟨kind,s⟩ := x
    exact rhsMeet fresh (scannedSite seen) source want target inner
  · intro xs s sign width eq _ ne
    subst x
    rcases form with leaf | empty | ⟨_,bad,_⟩
    · exact (leaf.notSet ⟨_,rfl⟩).elim
    · change EmptyRhs (.set xs) at empty
      cases empty
      contradiction
    · contradiction

/-- The scanner visits a computed base at the same depth as an explicit field. -/
def BaseChild (Γ : TyEnv) (c : Cx) (k i : Nat) (m : St) (x : SExpr) (id : Nat) : Prop :=
  ¬ DirectValue m c x → ∀ {y u τ}, BodyExpr.Frame c.st m Γ c →
    RhsSuffix c u →
    (Check.exprAt i x (some (.def_ id))).run m = .ok (y,u) →
    Scanned 999 (scanCx c) k (.value x) →
    TypeWrite.Survives c u x.sp → c.tyAtRec c.unit x.sp = some (.def_ id) →
    lay c.st layDepth y.ty = some τ → ¬ Converted m c x τ →
    FieldWork k i Γ c m x (some (.def_ id)) τ

theorem baseTerm {y k τ} (space : EntrySpace c) (ms : MatchSpace c)
    (support : Quantified.Support c) (depth : k+3 ≤ d) (indices : RhsIndices m (some (.def_ id))) (fresh : c.met = none)
    (frame : BodyExpr.Frame c.st m Γ c) (tables : RhsTables c m u)
    (run : (Check.exprAt d x (some (.def_ id))).run m = .ok (y,u))
    (slot : TypeWrite.Survives c u x.sp)
    (scan : AtTypeScan 999 (scanCx c) (k+1) x)
    (layout : lay c.st layDepth (.def_ id) = some τ)
    (slots : RhsSlots c m u x) (child : BaseChild Γ c k d m x id) :
    ∃ a, trAt (k+1) .empty Γ c τ x = .ok a := by
  obtain ⟨_,_,_,_,trace⟩ := BodyExpr.traceExpr run
  have read := nominalRead trace frame.recording slot (nominal (trace.accepts _ rfl))
  obtain ⟨q,caller,job,atType,_⟩ := BodyRecords.contextOf (scanCx c)
  have passed := (atType _ _ _).mpr scan
  have found : BodyLimits.typed (scanCx c) x.sp = some (.def_ id) := read
  have regular : BodyLimits.Failure.immediate q x = false := by
    simp only [BodyLimits.Failure.immediate,caller,found]
  rw [BodyLimits.Failure.expectedSucc,regular] at passed
  have seen := (job _ _ _).mp passed
  have laid := trace.expectedLayout.trans layout
  have post := tables.toRhsSuffix
  by_cases direct : DirectValue m c x
  · exact (directReady direct frame post run slot seen laid).2
  by_cases converted : Converted m c x τ
  · exact (convertedReady converted frame post run slot seen laid).2
  have work := child direct frame post run seen slot read laid converted
  exact baseAt run (fieldTerm space ms support depth indices fresh frame run slot seen laid tables slots work).1

theorem Sites.extend {τ}
    (sites : Sites c d b e w z) (frame : BodyExpr.Frame c.st b Γ c) :
    BodyExpr.Frame c.st b (Γ.extend (c.temp "base") τ) c.deeper := by
  have root : Frame b Γ c := ⟨frame.unit,frame.owner,sites.active,frame.recording,frame.scope⟩
  have ext : Preserves c Γ (Γ.extend (c.temp "base") τ) := by
    intro y live
    have ne : y ≠ c.temp "base" := fun eq => sites.fresh (eq ▸ live)
    simp [TyEnv.extend,ne]
  have saved := (root.preserve ext).scope
  exact ⟨⟨saved.receiver,saved.visible⟩,rfl,frame.unit,frame.owner,frame.recording,frame.ordinary⟩

/-- A nominal initializer cannot enter the conversion branch. Preserve
the precise marker used at this invocation of the translator. -/
def Unmarked (c : Cx) (mark : Option (Nat × Nat × Nat)) (d : Nat)
    (b : St) (e : SExpr) (w : Option Check.Ty) (v : V) (z : St) : Prop :=
  ∀ {i raw mid id}, d = i+2 → BodyExpr.Trace i b e w raw mid v z →
    raw.ty = .def_ id → c.wantAtRec c.unit e.sp = none ∧ mark = c.met

theorem unmarked {mark}
    (outside : Want.Outside c d b e w v z) (sep : Want.Separated e)
    (ordinary : ¬ RhsLeaf e) (marker : c.wantAtRec c.unit e.sp = none → mark = c.met) :
    Unmarked c mark d b e w v z := by
  intro i raw mid id depth trace kind
  subst d
  obtain ⟨a,inner,check,run⟩ := trace.continuation
  suffices plain : c.wantAtRec c.unit e.sp = none from ⟨plain,marker plain⟩
  cases want : c.wantAtRec c.unit e.sp with
  | none => rfl
  | some dst =>
    apply False.elim
    apply outside.exclude sep want run
    by_cases after : Want.atState c e.sp z = some dst
    case neg => exact .inl after
    refine .inr ⟨after,?_⟩
    by_cases prior : Want.atState c e.sp b = some dst
    · exact .inl prior
    refine .inr ⟨prior,ordinary,i,raw,mid,rfl,trace,?_⟩
    rw [← Want.inner trace.body inner]
    suffices z = a by rw [← this]; exact after
    cases w with
    | none => cases check; rfl
    | some t =>
      have ok := trace.accepts t rfl
      have same : Check.Ty.def_ id = t := by
        rw [kind,Check.compatible.eq_def] at ok
        split at ok
        · exact eq_of_beq (by assumption)
        · cases t <;> contradiction
      subst t
      simp [Check.expectedV,Check.expectTy,kind,TypeWrite.compatibleSelf,Check.needsCoerce,
        Check.narrowsToNat,show (Check.Ty.def_ id == Check.Ty.nat) = false from rfl] at check
      split at check <;> simp only [StateT.run_bind,StateT.run_get,pure_bind] at check
      all_goals repeat' first | split at check | cases check | rfl

/-- A nominal recording also fixes the intrinsic type. The post-check
type is compatible both with the recording and with the body. -/
theorem intrinsic {raw mid}
    (trace : BodyExpr.Trace d b e w raw mid v z)
    (active : b.record = true) (keep : TypeWrite.Survives c z e.sp)
    (found : c.checkTy e.sp = .ok (.def_ id)) : raw.ty = .def_ id := by
  obtain ⟨_,_,_,run⟩ := trace.continuation
  have hit := (TypeWrite.read run active keep found).1
  have typed : v.ty = .def_ id := by
    rw [Check.compatible.eq_def] at hit
    split at hit
    · exact (eq_of_beq (by assumption : (Check.Ty.def_ id == v.ty) = true)).symm
    · cases v.ty <;> contradiction
  apply nominal
  rw [← typed,trace.resultEq]
  cases w with
  | none => exact TypeWrite.compatibleSelf _
  | some t => exact TypeWrite.coerced (trace.accepts t rfl)

end Braces
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
