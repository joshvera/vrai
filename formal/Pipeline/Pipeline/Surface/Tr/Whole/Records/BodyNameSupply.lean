import Pipeline.Surface.Tr.Whole.Records.BodyNameField

/-! F0019, #440. Spend a resolution occurrence in the file supplying a
constant assignment. The source can be a declaration, a model entry
or an imported given. -/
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

open BodyLimits.Occurrence
open ConstantRows
variable {g : Graph} {model : String} {st : St} {hist : History g model st}
  {phase : Phases hist} {key : String} {row : Check.ConstDef}
  {rs : BodyLimits.RequestRoots st} {pos : Span}

private theorem signatureAway {k : FocusAt true} {fn : FnItem}
    (h : child k (functionSites fn)) : Good k fn := by
  have sig := (child.split (a := BodyLimits.Occurrence.signature fn.params fn.ret)
    (b := bodySites fn) h ByRole.costSignature ByRole.growsVisit).1.signature (f := fn)
  exact ⟨sig.1,sig.2,fun _ => True.intro⟩

private theorem headersAway {k : FocusAt true} {i : Item}
    (h : child k (itemSites i)) : Good k i := by
  cases i <;> first | exact h.noFunctions rfl | skip
  case fn => exact signatureAway h
  case struct s =>
    rw [itemSites,loop (g := fun f => typeSites f.ty) (by intro; rfl)] at h
    have r := h.split (ByRole.growsList fun _ => ByRole.growsVisit)
      (ByRole.growsList fun _ => ByRole.growsFunction)
    exact ⟨r.1.goodFields,fun _ mem =>
      signatureAway (r.2.each (fun _ => ByRole.growsFunction) _ mem)⟩
  case impl i =>
    rw [itemSites] at h
    have args := (h.split (by site_growth) (by site_growth)).2.split (by site_growth) (by site_growth)
    exact ⟨fun _ mem => child.ty (args.1.each (fun _ => ByRole.growsVisit) _ mem),
      fun _ mem => signatureAway (args.2.each (fun _ => ByRole.growsFunction) _ mem)⟩

theorem nameStart (visit : ConstantRows.Visit st phase.declared key row x)
    (inj : BodyLimits.SpanInjective st) (assigned : row.value = some x)
    (cost : ByRole.Cost pos (exprSites x) 1 .resolution) :
    State (ordinaryName row.valueUnit pos) (BodyEntry.recordingStart st) := by
  have source := hist.input
  rw [recordingStartOfStable (w := hist) (resolvedInputStability hist)] at source
  obtain ⟨lt,i,mem,src⟩ := visit.location assigned
  let k := ordinaryName row.valueUnit pos
  refine Slots.start (k := k) source rfl ?_
  intro u _ j other
  by_cases same : u = row.valueUnit
  · subst u
    have room := ByRole.fileRoom (role := .resolution) inj lt pos
    by_cases eq : i = j
    · subst j
      exact src.supportAt (a := k.home row.valueUnit) (room.each (fun _ => ByRole.growsItem) _ mem) cost
    apply headersAway
    intro _
    have free := separateAt (fun _ => ByRole.growsItem) room mem
      (fun h => Nat.not_succ_le_zero 0 ((src.roomAt h).bound cost)) other eq
    exact free.none ByRole.growsItem
  exact headersAway (fun live => False.elim (same live.1))

theorem otherNames (visit : ConstantRows.Visit st phase.declared key row x)
    (inj : BodyLimits.SpanInjective st) (assigned : row.value = some x)
    (cost : ByRole.Cost pos (exprSites x) 1 .resolution) {ks : List String}
    (visits : Visits checkValue b ks z) (same : st.consts = z.consts)
    (others : key ∉ ks) (start : State (ordinaryName row.valueUnit pos) b) :
    State (ordinaryName row.valueUnit pos) z := by
  refine visits.keepValues (a := ordinaryName row.valueUnit pos) ?_ start
  intro name mem other y found value
  rw [← same] at found
  apply child.expr (d := checkDepth)
  intro live
  exact visit.apartAt inj assigned cost found value live.1 (fun eq => others (eq.symm ▸ mem))


/-- Prefix, supplying RHS, and suffix in the actual assignment order.
The focused interval may start in a different file from the caller. -/
theorem declaredVacancy (visit : ConstantRows.Visit st phase.declared key row x)
    (selected : BodyLimits.roots st = .ok rs) (assigned : row.value = some x)
    (site : Vacant x pos (entering visit.before row) visit.after) :
    State (ordinaryName row.valueUnit pos) phase.declared := by
  have inj := BodyLimits.roots_spanInjective selected
  let k := ordinaryName row.valueUnit pos
  have safe : Slots.Safe (k.home 0) ConstantRows.headers := by
    unfold ConstantRows.headers
    checker_slots
  have first := (safe (nameStart visit inj assigned (site.cost checkDepth)) visit.setup).1
  have same := ((Pass.step checkDepth).exprAt _ _).progress (b := true) visit.run
  have before : State k visit.before := by
    refine otherNames visit inj assigned (site.cost checkDepth) visit.prefixChecks
      (visit.later.constants.trans same.constants) (visit.once selected).1 ?_
    refine visit.types.keep (a := k) ?_ first
    intro b key h
    unfold checkType
    checker_slots
  have h := before.atUnit row.valueUnit
  have init : State (k.home row.valueUnit) (entering visit.before row) :=
    h.keep rfl rfl rfl rfl rfl rfl rfl rfl h.calls rfl h.protectedSite rfl rfl
  have last := site.keep rfl (visit.sourceRoomAt inj assigned pos .resolution).1 init
  refine otherNames visit inj assigned (site.cost checkDepth) visit.suffixChecks
    (Pass.intervals phase).total.constants (visit.once selected).2 ?_
  refine last.restore (t := {visit.after with cur := visit.before.cur, body := visit.before.body})
    (m := ⟨0,none,false,false⟩) ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl .free
  change Mode.mk visit.before.cur visit.after.within visit.after.inMono visit.after.synthetic = _
  rw [before.cur,last.within,last.instance_,last.synthetic]
  rfl

open BodyRecords
open BodyExpr.Registry (registered firstDrain)

/-- Ordinary jobs and model formulas all have a source body, even
when their checks execute after the assignment pass. -/
theorem constantAbsent (visit : ConstantRows.Visit st phase.declared key row x)
    (selected : BodyLimits.roots st = .ok rs) (assigned : row.value = some x)
    (site : Vacant x pos (entering visit.before row) visit.after) :
    st.resAt.get? (row.valueUnit,pos.lo,pos.hi) = none := by
  have inj := BodyLimits.roots_spanInjective selected
  have away := (visit.sourceRoomAt inj assigned pos .resolution).2 (site.cost checkDepth)
  apply afterModel phase
  apply modelExit phase selected
  have log := formulaLogAtModel phase selected
  refine ⟨?_,⟨log.ledger,log.signatures,fun _ _ _ _ => id⟩,?_⟩
  · refine (resolutionDrain phase.first (fun j m => hist.completed j
      (by rw [phase.visits]; simp [m])) ?_).1
    apply resolutionDirect phase (declaredVacancy visit selected assigned site)
    intro j direct initial
    have mem : j ∈ hist.visits := by rw [phase.visits]; simp [direct]
    have line := lines phase (Pass.unique (BodyLimits.roots_distinctDeclarations selected)) mem
    apply resolutionVisit (hist.completed j mem) initial
    intro q hit t run start
    refine (Slots.Safe.checkBlock ?_ start run).1
    left
    intro live
    have same : home j.job = row.valueUnit := (modeUnit j.job q.key).symm.trans live.1
    rw [(line.block _ hit).2.1]
    exact ⟨checkDepth-1,away _ (same ▸ line.source)⟩
  intro name f b j found
  left
  intro live
  have same : j = row.valueUnit := live.1
  subst j
  have listed := (firstDrain phase (registered phase)).1.2.2.2 name f b _ found
  exact ⟨checkDepth-1,away _ ((fromFile st _).subset listed)⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
