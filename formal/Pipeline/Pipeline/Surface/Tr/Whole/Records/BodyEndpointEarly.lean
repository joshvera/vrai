import Pipeline.Surface.Tr.Whole.Records.BodyEndpointSkipped
import Pipeline.Surface.Tr.Whole.Records.BodyConstantSlot

/-! F0019, #440. Isolate the earlier declaration writes that could
populate a skipped prefix. Callable bodies and scheduled constant
values spend the occurrence away from all other declarations. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface BodyHistory BodyHistory.Slots
open _root_.Surface.Check (St)
open BodyLimits.Occurrence

variable {st b z : St} {g : Graph} {m : String} {hist : History g m st}
  {rs : BodyLimits.RequestRoots st} {t : Span} {u : Nat} {f : FnItem}

/-- Both physical slots are empty, including the ordinary fallback of
a later specialization. A conversion always has a recorded source type. -/
structure PrefixEmpty (s : St) (u : Nat) (t : Span) : Prop where
  plain : s.tyAt.get? (u,t.lo,t.hi) = none
  mono : ∀ key, s.monoTy.get? (key,u,t.lo,t.hi) = none ∧
    s.monoClash.contains (key,u,t.lo,t.hi) = false
  typed : BodyExpr.CoercionsTyped s

theorem PrefixEmpty.read {cx : Cx} (early : PrefixEmpty cx.st cx.unit t) :
    BodyLimits.typed cx t = none ∧ cx.wantAtRec cx.unit t = none := by
  have missing : cx.tyAtRec cx.unit t = none := by
    rw [Cx.tyAtRec,(early.mono cx.key).1,early.plain]; rfl
  exact ⟨missing,early.typed.absent missing⟩

theorem PrefixEmpty.ofPlain (p : Phases hist)
    (empty : p.declared.tyAt.get? (u,t.lo,t.hi) = none) : PrefixEmpty p.declared u t :=
  ⟨empty,fun k => (declarationSlots p k u t).stored,
    BodyExpr.Coercion.Safe.declarations (BodyExpr.Coercion.start hist.input) p.setup⟩

/-- A body occurrence reserves both physical addresses through setup. -/
theorem PrefixEmpty.body (p : Phases hist) (selected : BodyLimits.roots st = .ok rs)
    (mem : f ∈ sourceFns st u) (regular : Pass.formulaClass f = none)
    (cost : Cost t (bodySites f) 1) :
    Rest (ConstantRows.slot u t) p.declared ∧ PrefixEmpty p.declared u t := by
  have inj := BodyLimits.roots_spanInjective selected
  let a := quiet (ConstantRows.slot u t)
  have paid : 1 ≤ weight t (sourceFns st u) := by
    have used : ¬ Apart t (bodySites f) := by
      rintro ⟨x,y,walk,len⟩
      have := cost x y walk
      omega
    have pos : point t f = 1 := by rw [point,ite_eq_left ⟨regular,used⟩]
    exact pos ▸ point_le mem
  have source : Rest (ConstantRows.slot u t) hist.source := by
    apply startAt (k := a) hist.input rfl
    · rw [recordingStartOfStable (w := hist) (resolvedInputStability hist)]; exact inj
    · rw [recordingStartOfStable (w := hist) (resolvedInputStability hist)]; exact fun _ => paid
  have entry := ConstantRows.setupSlots (a := a) p inj (fun _ => paid) source
  exact ⟨entry,ofPlain p entry.stored⟩

/-- The collector charges the annotation even though the checker
flattens its endpoint. Account for any preceding statements. -/
theorem SkippedType.letCost {te pat value sp xs tail loc}
    (h : SkippedType te t b z)
    (body : f.body = .mk xs tail loc)
    (mem : Stmt.let_ pat (some te) value sp ∈ xs) :
    Cost t (bodySites f) 1 := by
  rw [bodySites,body,show checkDepth = (checkDepth-1)+1 from rfl,blockSites]
  change Cost t (suffixSites (checkDepth-1) xs tail) 1
  clear body
  induction mem with
  | head =>
    rw [suffixCons,statements]
    exact Cost.seq (Cost.seq growsVisit (Cost.seq (h.cost _) growsVisit)) growsSuffix
  | tail _ _ ih =>
    rw [suffixCons]
    exact Cost.seq growsStmt ih

namespace Early
open _root_.Surface.Check (M)
open ConstantRows (Visits checkType checkValue)

/- Only the ordinary table needs a first-writer argument. The instance
table is empty for every key by declarationSlots. -/
open BodyExpr.Lexical (Keeps)

abbrev entries (s : St) := s.tyAt

open Lean Elab Tactic in
elab "early_type_effect" : tactic => do
  let g ← getMainGoal
  BodyExpr.Lexical.preserveProof ((``entries).getPrefix ++ `Safe) (fun goal => goal.assumption) g
  replaceMainGoal []

variable {r : St}
local notation "Tracks" => Keeps (fun s => entries s = entries r)

theorem Safe.inUnit {α : Type} {work : M α} {u} (h : Tracks work) :
    Tracks (Check.inUnit u work) := by unfold Check.inUnit; early_type_effect

theorem Safe.unit : Tracks (Check.unit) := by unfold Check.unit; early_type_effect

theorem Safe.q a : Tracks (Check.q a) := by unfold Check.q; early_type_effect

theorem Safe.scopedPath a : Tracks (Check.scopedPath a) := by
  unfold Check.scopedPath; early_type_effect

theorem Safe.qualify a : Tracks (Check.qualify a) := by unfold Check.qualify; early_type_effect

theorem Safe.pushType a : Tracks (Check.pushType a) := by unfold Check.pushType; early_type_effect

theorem Safe.callableKey a b c : Tracks (Check.callableKey a b c) := by
  unfold Check.callableKey; early_type_effect

theorem Safe.modelHasInductive : Tracks (Check.modelHasInductive) := by
  unfold Check.modelHasInductive; early_type_effect

theorem Safe.declareTypeName a b : Tracks (Check.declareTypeName a b) := by
  unfold Check.declareTypeName; early_type_effect

theorem Safe.givenType a : Tracks (Check.givenType a) := by
  unfold Check.givenType; early_type_effect

theorem Safe.givenConst a : Tracks (Check.givenConst a) := by
  unfold Check.givenConst; early_type_effect

theorem Safe.declareGeneric a b : Tracks (Check.declareGeneric a b) := by
  unfold Check.declareGeneric; early_type_effect

theorem Safe.declareTypes : Tracks (Check.declareTypes) := by
  unfold Check.declareTypes; early_type_effect

theorem Safe.checkGivens : Tracks (Check.checkGivens) := by
  unfold Check.checkGivens; early_type_effect

theorem Safe.declareSpecs : Tracks (Check.declareSpecs) := by
  unfold Check.declareSpecs; early_type_effect

theorem Safe.declareConsts a : Tracks (Check.declareConsts a) := by
  unfold Check.declareConsts; early_type_effect

theorem Safe.declareDerived : Tracks (Check.declareDerived) := by
  unfold Check.declareDerived; early_type_effect

variable {a : St} {ks : List String} {work : St → String → M Unit}

def Written (u : Nat) (t : Span) (s z : St) : Prop :=
  s.tyAt.get? (u,t.lo,t.hi) = none ∧ z.tyAt.get? (u,t.lo,t.hi) ≠ none

/-- Retain the key and the actual states on both sides of a committed
constant check. The type and value passes use the same schedule. -/
def Scheduled (u : Nat) (t : Span) (work : St → String → M Unit)
    (s : St) (ks : List String) (z : St) : Prop :=
  ∃ front k back a b, ks = front ++ k :: back ∧ Visits work s front a ∧
    (work a k).run a = .ok ((),b) ∧ Written u t a b ∧ Visits work b back z

theorem scheduled (run : Visits work a ks z) (write : Written u t a z) :
    Scheduled u t work a ks z := by
  induction run with
  | nil => exact False.elim (write.2 write.1)
  | @cons s k mid rest final one tail ih =>
    by_cases clear : mid.tyAt.get? (u,t.lo,t.hi) = none
    · obtain ⟨front,key,back,x,y,eq,pre,hit,h,post⟩ := ih ⟨clear,write.2⟩
      exact ⟨k :: front,key,back,x,y,congrArg (k :: ·) eq,.cons one pre,hit,h,post⟩
    exact ⟨[],k,rest,s,mid,rfl,.nil,one,⟨write.1,clear⟩,tail⟩

/-- The boundaries come from one recording, so later proofs can use
the declarations visible at an earlier write, even during a fill. -/
structure Passes (st z : St) where
  names : St
  constants : St
  inputs : St
  defined : St
  registered : St
  derived : St
  specs : St
  typed : St
  typesRun : Check.declareTypes.run (BodyEntry.recordingStart st) = .ok ((),names)
  constantsRun : (Check.declareConsts false).run names = .ok ((),constants)
  givenRun : Check.checkGivens.run constants = .ok ((),inputs)
  defineRun : Check.defineTypes.run inputs = .ok ((),defined)
  registerRun : Check.declareCallables.run defined = .ok ((),registered)
  derivedRun : Check.declareDerived.run registered = .ok ((),derived)
  specsRun : Check.declareSpecs.run derived = .ok ((),specs)
  typePass : Visits checkType specs specs.constOrder typed
  valuePass : Visits checkValue typed specs.constOrder z

theorem passes (p : Phases hist) : Nonempty (Passes st p.declared) := by
  have setup := p.setup
  rw [recordingStartOfStable (w := hist) (resolvedInputStability hist)] at setup
  unfold BodyHistory.declarations at setup
  obtain ⟨⟨⟩,a,types,h⟩ := bindRun setup
  obtain ⟨⟨⟩,b,consts,h⟩ := bindRun h
  obtain ⟨⟨⟩,c,givens,h⟩ := bindRun h
  obtain ⟨⟨⟩,d,defs,h⟩ := bindRun h
  obtain ⟨⟨⟩,e,calls,h⟩ := bindRun h
  obtain ⟨⟨⟩,f,derived,h⟩ := bindRun h
  obtain ⟨⟨⟩,g,specs,finish⟩ := bindRun h
  obtain ⟨mid,tys,vals⟩ := ConstantRows.passes finish
  exact ⟨a,b,c,d,e,f,g,mid,types,consts,givens,defs,calls,derived,specs,tys,vals⟩

theorem Passes.initial (h : Passes st z) (u : Nat) (t : Span) :
    h.inputs.tyAt.get? (u,t.lo,t.hi) = none := by
  have a := Safe.declareTypes (r := BodyEntry.recordingStart st) rfl h.typesRun
  have b := Safe.declareConsts _ a h.constantsRun
  have c := Safe.checkGivens b h.givenRun
  unfold entries at c
  rw [c]
  simp [BodyEntry.recordingStart]

theorem Passes.metadata (h : Passes st z) : h.specs.tyAt = h.registered.tyAt :=
  Safe.declareSpecs (Safe.declareDerived (r := h.registered) rfl h.derivedRun) h.specsRun

def Passes.Writer (h : Passes st z) (u : Nat) (t : Span) : Prop :=
  Written u t h.inputs h.defined ∨ Written u t h.defined h.registered ∨
  Scheduled u t checkType h.specs h.specs.constOrder h.typed ∨
  Scheduled u t checkValue h.typed h.specs.constOrder z

theorem Passes.writer (h : Passes st z) (used : z.tyAt.get? (u,t.lo,t.hi) ≠ none) :
    h.Writer u t := by
  by_cases defs : h.defined.tyAt.get? (u,t.lo,t.hi) = none
  · by_cases calls : h.registered.tyAt.get? (u,t.lo,t.hi) = none
    · rw [← h.metadata] at calls
      by_cases types : h.typed.tyAt.get? (u,t.lo,t.hi) = none
      · exact .inr (.inr (.inr (scheduled h.valuePass ⟨types,used⟩)))
      exact .inr (.inr (.inl (scheduled h.typePass ⟨calls,types⟩)))
    exact .inr (.inl ⟨defs,calls⟩)
  exact .inl ⟨h.initial u t,defs⟩

/-- No source-disjointness assumption on the enclosing declaration.
Even a slot in a reusable header must originate in one of these passes. -/
theorem declarationCases (p : Phases hist) (u : Nat) (t : Span) :
    PrefixEmpty p.declared u t ∨ ∃ h : Passes st p.declared, h.Writer u t := by
  by_cases empty : p.declared.tyAt.get? (u,t.lo,t.hi) = none
  · exact .inl (.ofPlain p empty)
  obtain ⟨h⟩ := passes p
  exact .inr ⟨h,h.writer empty⟩

end Early

/-- The address of a skipped prefix inside an assignment is unavailable
to its own header, earlier assignments, and every later ordinary visit. -/
theorem ConstantRows.Visit.skipped {p : Phases hist} {k row x}
    (v : ConstantRows.Visit st p.declared k row x)
    (selected : BodyLimits.roots st = .ok rs) (assigned : row.value = some x)
    (skip : Skipped x t (ConstantRows.entering v.before row) v.after) :
    PrefixEmpty p.declared row.valueUnit t ∧
      st.tyAt.get? (row.valueUnit,t.lo,t.hi) = none := by
  have inj := BodyLimits.roots_spanInjective selected
  let a := focus ⟨row.valueUnit,none,false,false⟩ t
  have cost := skip.cost checkDepth
  have beginPass := v.beforeValue selected assigned cost
  have h := beginPass.atUnit row.valueUnit
  have init : State a (ConstantRows.entering v.before row) :=
    h.keep rfl rfl rfl rfl rfl rfl rfl rfl h.calls rfl h.stored rfl rfl
  have last := skip.keep rfl (v.sourceRoom inj assigned t).1 init
  have restored : Rest (ConstantRows.slot row.valueUnit t)
      {v.after with cur := v.before.cur, body := v.before.body} := by
    refine last.restore (m := ⟨0,none,false,false⟩) ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl .free
    change Mode.mk v.before.cur v.after.within v.after.inMono v.after.synthetic = _
    rw [beginPass.cur,last.within,last.instance_,last.synthetic]
    rfl
  have done := v.otherValues inj assigned cost v.suffixChecks
    (Pass.intervals p).total.constants (v.once selected).2 restored
  exact ⟨.ofPlain p done.stored,v.throughJobs selected assigned cost done⟩

/-- A constant used in a computed endpoint can be scanned under any
caller key. Recover the skipped prefix directly from its assignment. -/
theorem Accumulator.constant {k row op l r s}
    (h : Accumulator op l t) (kind : IntegerOp op)
    (hc : Check.checkModel g m true = .ok st) (selected : BodyLimits.roots st = .ok rs)
    (found : st.consts.get? k = some row)
    (assigned : row.value = some (.mk (.binary op l r) s)) :
    st.tyAt.get? (row.valueUnit,t.lo,t.hi) = none ∧
      ∀ key, st.monoTy.get? (key,row.valueUnit,t.lo,t.hi) = none := by
  obtain ⟨w⟩ := checkedHistory hc
  obtain ⟨p⟩ := phases w
  obtain ⟨v⟩ := ConstantRows.committed p found assigned
  obtain ⟨_,run⟩ := ValueRun.full v.run
  have skip := h.skipped kind v.indices.1 v.indices.2 run
  refine ⟨(v.skipped selected assigned skip).2,?_⟩
  intro key
  rcases ownerCases p key row.valueUnit t with ⟨_,mem,_,hit,eq⟩ | ⟨empty,_⟩
  · rw [eq]
    exact v.valueLookup selected assigned skip.cost mem hit
  exact empty

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
