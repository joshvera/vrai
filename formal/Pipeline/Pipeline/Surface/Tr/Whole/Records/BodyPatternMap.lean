import Pipeline.Surface.Tr.Whole.Records.BodyPatternHistory
import Pipeline.Surface.Tr.Whole.Records.BodyBindingKnown

/-! F0019, #440. A single map key uses domainWantAt with a contextual
key type. Tuple keys use the shared binder loop in an inner scope. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots
open BodyLimits (ScanCx)
open BodyLimits.Occurrence (Collect add)
open Operand Arguments
local notation "walk" => BodyLimits.Occurrence.visit

variable {b a u z : St} {e x : Expr} {sp s loc : Span} {kind : ExprKind}
  {args : List Arg} {name : Option Ident} {f : Ident} {p : _root_.Surface.Path}
  {ts : List TypeExpr} {w : Option Check.Ty} {v : V} {d : Nat} {c : ScanCx}


namespace BinderPath
variable {key : Expr} {bs : List Binder} {kw vw : Option Check.Ty}

open BodyQuant (bindersFrom bindersRun bindersAppend bindersCons)

/-- A tuple binder is checked by the same recursive operation as a
let. The checked syntax excludes constructor tests even when the type
chosen by the scanner differs from the type used at the write. -/
private theorem singleBinding {seq acc out pat dom pos}
    (run : (bindersFrom d seq acc [.mk pat dom pos]).run b = .ok (out,z)) :
    BindingKnown pat := by
  obtain ⟨kind,loc⟩ := pat
  cases dom <;> simp only [bindersFrom,List.forIn_cons,List.forIn_nil,bind_assoc] at run
  all_goals
    obtain ⟨_,_,_,post⟩ := bindRun run
    obtain ⟨⟨⟩,_,_,afterNote⟩ := bindRun post
    obtain ⟨_,_,finish,_⟩ := bindRun afterNote
  case' in_ => split at finish <;> try contradiction
  all_goals
    cases kind <;> try contradiction
    case path => exact BindingKnown.path
    case tuple =>
      obtain ⟨_,_,_,rest⟩ := bindRun finish
      obtain ⟨⟨⟩,_,check,_⟩ := bindRun rest
      exact bindingKnown check

structure CheckedPatterns (c : ScanCx) (bs : List Binder) (exactRead : Bool := true) : Prop where
  sites : Recorded c bs exactRead
  known : ∀ ⦃p dom pos⦄, Binder.mk p dom pos ∈ bs → BindingKnown p

variable {exactRead : Bool}

theorem Loop.checkedPatterns {seq start} (loop : Loop c d seq bs start exactRead) :
    CheckedPatterns c bs exactRead := by
  refine ⟨loop.sites,?_⟩
  intro p dom pos hit
  obtain ⟨prior,rest,rfl⟩ := List.append_of_mem hit
  obtain ⟨_,_,checked,_⟩ := loop.run
  rw [bindersRun] at checked
  obtain ⟨_,_,_,more⟩ := bindersAppend checked
  obtain ⟨_,_,head,_⟩ := bindersCons more
  exact singleBinding head

private theorem single {q : _root_.Surface.Path} {dom pos name}
    (valid : Index.State (Index.extent b) b) (kd : Index.Good (Index.extent b) kw)
    (known : Recording c b exactRead) (later : Pass.During z c.st)
    (run : (Check.scope (do
      let kt ← Check.domainWantAt d dom kw
      Check.notePat sp kt
      Check.bind name kt
      let item ← Check.exprAt d e vw
      pure ({ty := .map kt item.ty} : V))).run b = .ok (v,z)) :
    CheckedPatterns c [.mk (.mk (.path q) sp) dom pos] exactRead := by
  constructor
  case known =>
    intro pat input loc hit
    cases List.mem_singleton.mp hit
    exact BindingKnown.path
  intro pat input loc hit
  cases List.mem_singleton.mp hit
  obtain ⟨_,_,enter,inside,leave⟩ := scopeRun run
  obtain ⟨_,_,first,rest⟩ := bindRun inside
  obtain ⟨⟨⟩,_,note,last⟩ := bindRun rest
  obtain ⟨le,ready,_⟩ := Index.Safe.enter (Index.Extent.refl _) valid enter
  have step := BinderVisit.domainWant (p := .mk (.path q) sp) (s := pos) ready
    (Index.Bound.more le kd) first
  have before := (Pass.Safe.enter.progress (b := true) enter).trans
    (step.progress.trans ((Pass.Safe.notePat _ _).progress note))
  have mode := PathVisit.inactiveOwner (b := b) (z := _) fun {_} off h =>
    (Safe.notePatOther _ _ (step.safe (m := 0) (fun on => (off on).elim)
      (Safe.enter h enter).1) note).1
  have _eff := Pass.step d
  have finish := Pass.Safe.progress (b := true) (by checker_effect) last
  exact ⟨_,_,_,note,known.move before mode,
    (finish.trans (Pass.Safe.leave.progress leave)).during.trans later⟩

private theorem tuple {names : List String}
    (valid : Index.State (Index.extent b) b) (known : Recording c b exactRead)
    (later : Pass.During z c.st)
    (run : (Check.scope (do
      let kt ← Check.scope do
        let _ ← Check.bindersAt d bs false
        return (← Check.exprAt d key none).ty
      let some pts := Check.tupleTys? kt | Check.err key.sp "internal: a tuple of names lowers to a tuple"
      Check.bind "(key)" kt
      for (n,t) in names.zip pts do Check.bind n t
      let item ← Check.exprAt d e vw
      pure ({ty := .map kt item.ty} : V))).run b = .ok (v,z)) :
    CheckedPatterns c bs exactRead := by
  obtain ⟨_,_,enter,inside,leave⟩ := scopeRun run
  obtain ⟨_,_,keys,last⟩ := bindRun inside
  obtain ⟨start,_,nest,check,pop⟩ := scopeRun keys
  obtain ⟨_,_,binders,item⟩ := bindRun check
  have _eff := Pass.step d
  have finish := Pass.Safe.progress (b := true) (by checker_effect) last
  have keyRead := Pass.Safe.progress (b := true) (by checker_effect) item
  have rest := (keyRead.trans (Pass.Safe.leave.progress pop)).trans
    (finish.trans (Pass.Safe.leave.progress leave))
  have ready := (Index.Safe.enter (Index.Extent.refl _) valid enter).2.1
  have good := (Index.Safe.enter (Index.Extent.refl _) ready nest).2.1
  have root := known.move (Pass.Safe.enter.progress enter) (by cases enter; rfl)
  have inner := root.move (Pass.Safe.enter.progress nest) (by cases nest; rfl)
  cases d with
  | zero => rw [Check.bindersAt] at binders; contradiction
  | succ d =>
    exact Loop.checkedPatterns (d := d) (seq := false) (start := start)
      ⟨good,inner,_,_,binders,rest.during.trans later⟩

end BinderPath


open BinderPath (Recorded)
variable {key : Expr} {bs : List Binder} {seq : Bool} {filter : Option Expr}
  {q : Quant} {body : _root_.Surface.Block}

variable {exactRead : Bool}

theorem BinderPath.Entry.checkedMap (seen : BinderPath.Entry c (.mk (.mapOf key e bs) s) exactRead) :
    BinderPath.CheckedPatterns c bs exactRead := by
  obtain ⟨d,_,_,_,_,run,valid,dest,known,later⟩ := seen
  rw [Check.exprBodyAt.eq_def] at run
  dsimp only [Expr.k] at run
  cases d with
  | zero => rw [Check.mapOfAt] at run; contradiction
  | succ d =>
    rw [Check.mapOfAt.eq_def] at run
    dsimp only at run
    split at run
    all_goals
      repeat' first
        | split at run
        | solve | contradiction
        | solve | exact BinderPath.tuple valid known later run
        | solve | exact BinderPath.single valid (by checker_index) known later run

theorem Framed.checkedMap (seen : Framed c (.mk (.mapOf key e bs) s)) :
    BinderPath.CheckedPatterns c bs :=
  BinderPath.Entry.checkedMap seen.patternEntry

theorem Framed.mapPatterns (seen : Framed c (.mk (.mapOf key e bs) s)) : Recorded c bs :=
  seen.checkedMap.sites

theorem Framed.collectionPatterns (seen : Framed c (.mk (BinderVisit.collect seq x bs filter) s)) :
    Recorded c bs := by
  obtain ⟨_,_,_,_,path,known,later⟩ := seen.comprehensionPath
  exact (path.loop known later).sites

theorem Framed.quantifierPatterns (seen : Framed c (.mk (.quant q bs body) s)) :
    Recorded c bs := by
  obtain ⟨_,_,_,_,path,known,later⟩ := seen.quantifierPath
  exact (path.loop known later).sites

theorem BinderPath.actionPatterns {any : AnyBody} (slot : ActionSlot c (.mk (.any bs any) s)) :
    Recorded c bs := by
  obtain ⟨_,_,loop,_⟩ := choice (Choices.trace slot)
  exact loop.sites


/-- Reachable binder failures always have a selected type. The
remaining checks concern that type, its pattern and its range keys. -/
def BinderPath.Present (c : ScanCx) (bs : List Binder) : Prop :=
  ∀ ⦃p dom pos⦄, Binder.mk p dom pos ∈ bs → ∃ t, c.patTyRec c.unit p.sp = some t

theorem BinderPath.Present.resolve {pos : Span} {goal : Prop}
    (sites : BinderPath.Present c bs) (gap : Requirements.BinderGap c bs pos)
    (layout : ∀ {p dom loc t}, Binder.mk p dom loc ∈ bs →
      c.patTyRec c.unit p.sp = some t → Diagnosis c.st t .missingRecord → goal)
    (pattern : ∀ {p dom loc t depth}, Binder.mk p dom loc ∈ bs →
      c.patTyRec c.unit p.sp = some t → PatternIssue c true depth t p pos .missingRecord → goal)
    (bound : ∀ {p dom t depth step before key fuel}, Binder.mk p dom pos ∈ bs →
      c.patTyRec c.unit p.sp = some t →
      (Sizing.ofType c depth step t).targets = before ++ [(key,fuel)] →
      c.st.boundExprs.get? key = none → goal) : goal := by
  cases gap with
  | slot hit absent =>
    obtain ⟨_,read⟩ := sites hit
    exact nomatch (read.symm.trans absent)
  | layout hit read why => exact layout hit read why
  | pattern hit read why => exact pattern hit read why
  | bound hit read order miss => exact bound hit read order miss

theorem BinderPath.Recorded.resolve {pos : Span} {goal : Prop}
    (sites : Recorded c bs) (gap : Requirements.BinderGap c bs pos)
    (layout : ∀ {p dom loc t}, Binder.mk p dom loc ∈ bs →
      c.patTyRec c.unit p.sp = some t → Diagnosis c.st t .missingRecord → goal)
    (pattern : ∀ {p dom loc t depth}, Binder.mk p dom loc ∈ bs →
      c.patTyRec c.unit p.sp = some t → PatternIssue c true depth t p pos .missingRecord → goal)
    (bound : ∀ {p dom t depth step before key fuel}, Binder.mk p dom pos ∈ bs →
      c.patTyRec c.unit p.sp = some t →
      (Sizing.ofType c depth step t).targets = before ++ [(key,fuel)] →
      c.st.boundExprs.get? key = none → goal) : goal :=
  BinderPath.Present.resolve (fun _ _ _ hit => (sites hit).present) gap layout pattern bound

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
