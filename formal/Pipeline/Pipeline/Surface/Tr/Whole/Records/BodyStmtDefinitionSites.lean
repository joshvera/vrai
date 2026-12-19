import Pipeline.Surface.Tr.Whole.Records.BodyEndpointEarly
import Pipeline.Surface.Tr.Whole.Records.BodyStmtPaths
import Pipeline.Surface.Tr.Whole.Records.BodyExprCoverage
import Pipeline.Surface.Tr.Whole.Records.BodyStmtWindow
import Pipeline.Surface.Tr.Whole.Records.BodyRecordWantRun
import Pipeline.Surface.Tr.Whole.Records.BodyCollectionSlots
import Pipeline.Surface.Tr.Whole.Records.BodySingleSlots

/-! F0019, #440. Transfer the committed constant assignment's
recordings to its checked operands. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Paths
open _root_.Surface TypedTLA
open _root_.Surface.Check (St)
open BodyHistory
open BodyLimits (ScanCx)
open Front (lay layDepth)

variable {st b : St} {d n : Nat} {c : Cx} {σ : Ty}
  {q : ScanCx} {e : SExpr} {s : Span}

section
open BodyHistory.Slots BodyLayout BodyLayout.Operand BodyLimits.Occurrence
local notation "walk" => BodyLimits.Occurrence.visit

/-- Track a saved slot by span. Conditional joins stamp their
nested sites without an independent expression check. A comparison's
intrinsic RHS can be completed with expectedV for translation, but
the extra conversion conflicts are not part of the committed run. -/
structure AssignmentWrite (b z : St) (e : SExpr) (sp : Span) (u : St) : Prop where
  cost : ∀ n, Cost sp (walk n (.expr e)) 1
  protect : ∀ {mode n}, let k := focus mode sp
    State k b → b.record = true → Room sp (walk n (.expr e)) 1 →
    State (save k u) z ∧ State (save k u) u

open BodyLayout.ConstantRows in
private theorem AssignmentWrite.survives {g model} {h : History g model st} {phase : Phases h}
    {rs : BodyLimits.RequestRoots st} {key item sp u}
    (assignment : ConstantRows.Visit st phase.declared key item e)
    (selected : BodyLimits.roots st = .ok rs) (assigned : item.value = some e)
    (state : c.st = st) (unit : c.unit = item.valueUnit)
    (site : AssignmentWrite (entering assignment.before item) assignment.after e sp u) :
    (u.inMono || u.synthetic) = false ∧ TypeWrite.Survives c u sp := by
  let a := focus ⟨item.valueUnit,none,false,false⟩ sp
  have inj := BodyLimits.roots_spanInjective selected
  have pre := assignment.beforeValue selected assigned (site.cost checkDepth)
  have start := pre.atUnit item.valueUnit
  have init : State a (entering assignment.before item) :=
    start.keep rfl rfl rfl rfl rfl rfl rfl rfl start.calls rfl start.stored rfl rfl
  have flag := ((Pass.step checkDepth).exprAt _ _).progress (b := true) assignment.run
  obtain ⟨last,node⟩ := site.protect (n := checkDepth) init
    (flag.record.symm.trans assignment.active) (assignment.sourceRoom inj assigned sp).1
  have off : (u.inMono || u.synthetic) = false := by
    rw [node.instance_,node.synthetic]; rfl
  refine ⟨off,fun on => by rw [off] at on; contradiction,?_⟩
  rw [unit,assignment.finalLookup selected assigned state site.cost,
    TypeWrite.slot,off,ite_eq_right (by decide),show u.cur = item.valueUnit from node.cur]
  apply assignment.throughJobs selected assigned (site.cost checkDepth)
  apply assignment.otherValues inj assigned (site.cost checkDepth) assignment.suffixChecks
    (Pass.intervals phase).total.constants (assignment.once selected).2
  refine last.restore (t := {assignment.after with cur := assignment.before.cur, body := assignment.before.body})
    (m := ⟨0,none,false,false⟩) ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl .free
  change Mode.mk assignment.before.cur assignment.after.within assignment.after.inMono
    assignment.after.synthetic = _
  rw [pre.cur,last.within,last.instance_,last.synthetic]
  rfl

/-- The checker visits operands but skips the roots of flattened
prefixes. Both observations follow the committed constant assignment. -/
structure DefinitionSites (c : Cx) (b z : St) (e : SExpr) : Prop where
  saved : ∀ {sp u}, AssignmentWrite b z e sp u →
    (u.inMono || u.synthetic) = false ∧ TypeWrite.Survives c u sp ∧
    ∀ {σ}, BodyLimits.site c sp = .ok () → BodyExpr.NumericRead c sp σ →
      ∀ dst, c.wantAtRec c.unit sp = some dst → lay c.st layDepth dst = some σ
  skipped : ∀ {t}, Skipped e t b z →
    c.tyAtRec c.unit t = none ∧ c.wantAtRec c.unit t = none

theorem AssignmentWrite.inside {z x u} (child : InsideValue b z e x u) :
    AssignmentWrite b z e x.sp u := by
  refine ⟨child.cost,?_⟩
  intro mode n k start flag room
  obtain ⟨done,node⟩ := child.protect start flag room
  exact ⟨done,node.atNode⟩

theorem DefinitionSites.checked {z x u} (sites : DefinitionSites c b z e)
    (child : InsideValue b z e x u) : TypeWrite.Survives c u x.sp ∧
    ∀ {σ}, BodyLimits.site c x.sp = .ok () → BodyExpr.NumericRead c x.sp σ →
      ∀ dst, c.wantAtRec c.unit x.sp = some dst → lay c.st layDepth dst = some σ := by
  exact (sites.saved (.inside child)).2

/-- The assignment is outside specialization. A clean conversion therefore
uses a source and destination from the same table, even in a keyed caller. -/
theorem definitionSites {g model} {h : History g model st} {phase : Phases h}
    {rs : BodyLimits.RequestRoots st} {i block key item}
    (assignment : BodyLayout.ConstantRows.Visit st phase.declared key item e)
    (selected : BodyLimits.roots st = .ok rs) (assigned : item.value = some e)
    (caller : At h i block) (state : c.st = st) (owner : c.key = block.key)
    (unit : c.unit = item.valueUnit) :
    DefinitionSites c (BodyLayout.ConstantRows.entering assignment.before item) assignment.after e := by
  have checked : BodyRecords.ConversionSources c.st := by rw [state]; exact BodyRecords.checkedSources h
  constructor
  · intro sp u child
    obtain ⟨ordinary,kept⟩ := child.survives assignment selected assigned state unit
    refine ⟨ordinary,kept,?_⟩
    intro σ site numeric dst want
    obtain ⟨src,slot,layout⟩ := Option.bind_eq_some_iff.mp numeric
    have read : c.checkTy sp = .ok src := by rw [Cx.checkTy,slot]; rfl
    have pair : BodyRecords.ConversionPair src dst := by
      apply (checked.pairOrCrossed site read want).resolve_right
      rintro ⟨specific,_⟩
      obtain ⟨job,pos,hit⟩ := Option.bind_eq_some_iff.mp caller.position
      rw [state,owner,unit] at specific
      exact specific (assignment.valueLookup selected assigned
        child.cost (List.mem_of_getElem? pos) hit)
    rw [← BodyExpr.compatibleLayout pair.compatible]
    exact layout
  · intro t skip
    have vacant : c.tyAtRec c.unit t = none := by
      rw [unit,assignment.finalLookup selected assigned state skip.cost]
      exact (assignment.skipped selected assigned skip).2
    exact ⟨vacant,checked.typed.absent vacant⟩

/-- A full expression may record its root after the body. An interior
accumulator has no such write. Both preserve every proper child. -/
structure Finish (e : SExpr) (mid z : St) : Prop where
  keep : ∀ {k : Focus}, k.clear e.sp → State k mid → State k z

theorem Finish.full {z a w raw} (run : ValueRun d b e w z)
    (body : (Check.exprBodyAt d e w).run b = .ok (raw,a)) : Finish e a z := by
  exact ⟨fun clear held => run.finish body held clear⟩

/-- Transfer either observation through the same two sibling intervals.
No index assumptions on a collection's contextual element types are needed. -/
private theorem DefinitionSites.under {mid z a u x} (sites : DefinitionSites c b z e)
    (exit : Finish e mid z) (flag : a.record = b.record)
    (lift : ∀ {y : SExpr}, (∀ n, Cost y.sp (walk n (.expr x)) 1) →
      (∀ n, Cost y.sp (walk n (.expr e)) 1) ∧ Proper e y ∧
      ∀ n, Room y.sp (walk n (.expr e)) 1 →
        (∃ j, Room y.sp (walk j (.expr x)) 1) ∧
        ∀ {k : Focus}, k.key.span = y.sp → (State k b → State k a) ∧ (State k u → State k mid)) :
    DefinitionSites c a u x := by
  constructor
  · intro y v child
    obtain ⟨cost,proper,cut⟩ := lift (y := .mk .hole y) child.cost
    apply sites.saved
    refine ⟨cost,?_⟩
    intro mode n k start active room
    obtain ⟨⟨_,inner⟩,frame⟩ := cut n room
    obtain ⟨saved,snap⟩ := child.protect ((frame (k := k) rfl).1 start) (flag.trans active) inner
    exact ⟨exit.keep (fun _ => proper n room) ((frame rfl).2 saved),snap⟩
  · intro t skip
    obtain ⟨cost,proper,cut⟩ := lift (y := .mk .hole t) skip.cost
    apply sites.skipped
    refine ⟨cost,?_⟩
    intro k n eq room start
    obtain ⟨⟨_,inner⟩,frame⟩ := cut n room
    obtain ⟨pre,post⟩ := frame (k := k) eq
    exact exit.keep (fun _ clash => proper n room (clash.trans eq))
      (post (skip.keep eq inner (pre start)))

/-- Enter the scope at the enclosing hint. A nonempty block drops
some metadata from the tail value but retains its exact type. -/
theorem valuesBlockRun {mid raw w pos ss}
    (body : (Check.exprBodyAt (d+2) (.mk (.block (.mk ss e pos)) s) w).run b = .ok (raw,mid)) :
    ∃ a u v, Check.enter.run b = .ok ((),a) ∧ (values d w ss e).run a = .ok (v,u) ∧
      Check.leave.run u = .ok ((),mid) ∧ v.ty = raw.ty := by
  rw [Check.exprBodyAt.eq_def] at body
  simp only [Expr.k] at body
  rw [blockRun] at body
  obtain ⟨a,u,enter,seq,leave⟩ := scopeRun body
  obtain ⟨v,y,loop,last⟩ := bindRun seq
  cases last
  refine ⟨_,_,_,enter,loop,leave,?_⟩
  split <;> rfl

open BodyLayout.Conditions in
/-- A conditional may check the final alternative first. Use the
frame of that visit, independently of the source order. -/
theorem DefinitionSites.branch {mid z a u x} (sites : DefinitionSites c b z e)
    (exit : Finish e mid z) (flag : a.record = b.record)
    (frame : PartFrame false b mid e a u (.expr x)) : DefinitionSites c a u x := by
  apply sites.under exit flag
  intro y cost
  obtain ⟨whole,part⟩ := frame (pos := y.sp) cost
  exact ⟨whole,fun n room => (part n room).1 rfl,fun n room => (part n room).2⟩

open BodyLayout.Conditions in
/-- A value loop can finish without a destination during inference.
Apply the statement frame up to that actual tail check. -/
private theorem afterInputs {k : Focus} {ss tail w v z}
    (run : (values d w ss tail).run b = .ok (v,z))
    (apart : Slots.Apart k.key.span (suffixSites n ss tail)) (start : State k b) :
    State k z := by
  induction ss generalizing b with
  | nil =>
    simp only [values,List.forIn_nil,pure_bind] at run
    rw [suffixNil] at apart
    exact ((Slots.step d).exprAt _ _ (child.expr fun _ => apart) start run).1
  | cons stmt ss ih =>
    obtain ⟨_,head,rest⟩ := valuesCons run
    rw [suffixCons] at apart
    obtain ⟨front,back⟩ := apart.seq growsStmt growsSuffix
    exact ih rest back (afterHead (act := false) (stmt := stmt) (d := d)
      (child.stmt fun _ => front) start head).1

open BodyLayout.Conditions in
/-- Isolate either the selected initializer or the final tail. A charged
descendant may be a join stamp or a skipped root with no expression visit. -/
private theorem inputFrame {ss tail a u z sp}
    (pos : InputAt tail b z ss a u e)
    (site : ∀ j, Cost sp (walk j (.expr e)) 1) :
    (∀ j, Cost sp (suffixSites j ss tail) 1) ∧
    ∀ j, Room sp (suffixSites j ss tail) 1 →
      Room sp (walk j (.expr e)) 1 ∧
      ∀ {k : Focus}, k.key.span = sp → (State k b → State k a) ∧ (State k u → State k z) := by
  induction pos with
  | tail =>
    simp only [suffixNil]
    exact ⟨site,fun _ room => ⟨room,fun _ => ⟨id,id⟩⟩⟩
  | next run _ ih =>
    obtain ⟨cost,frame⟩ := ih site
    constructor
    · intro j; rw [suffixCons]; exact Cost.seq growsStmt (cost j)
    intro j room
    rw [suffixCons] at room
    obtain ⟨front,back⟩ := room.split growsStmt (cost j)
    obtain ⟨inner,keep⟩ := frame j back
    refine ⟨inner,?_⟩
    intro k eq
    rw [← eq] at front
    obtain ⟨pre,post⟩ := keep (k := k) eq
    exact ⟨fun h => pre (afterHead (act := false) (child.stmt fun _ => front.none growsStmt)
      h run).1,post⟩
  | @head before after b z a ann d w dest p ss rhs pos v result read pat rest =>
    have grows (j : Nat) := growsOpt (sp := sp) (o := ann) (f := fun x => walk j (.ty x))
      fun _ => growsVisit
    constructor
    · intro j
      rw [suffixCons,statements]
      exact Cost.seq (Cost.seq growsVisit (Cost.seq (grows j) (site j))) growsSuffix
    intro j room
    rw [suffixCons,statements] at room
    have pair := Cost.seq (grows j) (site j)
    obtain ⟨front,back⟩ := room.split (Cost.seq growsVisit pair) growsSuffix
    obtain ⟨annotation,body⟩ := (front.split growsVisit pair).2.split (grows j) (site j)
    refine ⟨body,?_⟩
    intro k eq
    rw [← eq] at annotation back grows
    have clear : Good k ann := fun _ i => child.ty fun _ => (annotation.none (grows j)).opt _ i
    exact ⟨fun h => (optMap clear (fun a ha => (Slots.step d).tyAt a ha) h read).1,
      fun h => afterInputs rest (back.none growsSuffix) ((Slots.step d).letPatternAt _ _ _ h pat).1⟩

open BodyLayout.Conditions in
/-- Enter the actual scope, isolate the selected input, and frame the
remaining bindings and scope exit. The ambient frame may be a branch
that runs before the first guard in source order. -/
theorem DefinitionSites.scopedInput {mid z a u x pos start stop ss tail before after}
    (sites : DefinitionSites c b z e) (exit : Finish e mid z) (flag : a.record = b.record)
    (frame : PartFrame false b mid e a u (.block (.mk ss tail pos)))
    (enter : Check.enter.run a = .ok ((),start)) (leave : Check.leave.run stop = .ok ((),u))
    (input : InputAt tail start stop ss before after x) (on : before.record = start.record) :
    DefinitionSites c before after x := by
  apply sites.under exit (on.trans (by cases enter; exact flag))
  intro y cost
  obtain ⟨suffix,cut⟩ := inputFrame input cost
  have inner : ∀ n, Cost y.sp (walk n (.block (.mk ss tail pos))) 1 := by
    intro n
    cases n with
    | zero => intro _ _ bad; contradiction
    | succ n => rw [blockSites]; exact suffix n
  obtain ⟨whole,part⟩ := frame (pos := y.sp) inner
  refine ⟨whole,fun n room => (part n room).1 rfl,?_⟩
  intro n room
  obtain ⟨_,⟨j,block⟩,keep⟩ := part n room
  cases j with
  | zero => obtain ⟨_,_,bad,_⟩ := block; contradiction
  | succ j =>
    change Room y.sp (walk (j+1) (.block (.mk ss tail pos))) 1 at block
    rw [blockSites] at block
    obtain ⟨child,around⟩ := cut j block
    refine ⟨⟨j,child⟩,?_⟩
    intro k eq
    obtain ⟨pre,post⟩ := keep (k := k) eq
    obtain ⟨front,back⟩ := around (k := k) eq
    exact ⟨fun h => front (Safe.enter (pre h) enter).1,fun h => post (Safe.leave (back h) leave).1⟩

open BodyLayout.Conditions in
/-- A standalone value block contributes its enclosing expression site
in addition to the selected input inside the scope. -/
theorem DefinitionSites.blockInput {mid z raw v w pos a u ss tail before after}
    (sites : DefinitionSites c b z (.mk (.block (.mk ss tail pos)) s))
    (run : (Check.exprAt (d+4) (.mk (.block (.mk ss tail pos)) s) w).run b = .ok (v,z))
    (body : (Check.exprBodyAt (d+2) (.mk (.block (.mk ss tail pos)) s) w).run b = .ok (raw,mid))
    (enter : Check.enter.run b = .ok ((),a)) (leave : Check.leave.run u = .ok ((),mid))
    (input : InputAt tail a u ss before after e) (on : before.record = a.record) :
    DefinitionSites c before after e := by
  refine sites.scopedInput (pos := pos) (.full ⟨_,.inl run⟩ body) rfl ?_ enter leave input on
  intro sp cost
  have steps : ∀ n, walk (n+1) (.expr (.mk (.block (.mk ss tail pos)) s)) =
      (do add .expression s; walk n (.block (.mk ss tail pos))) := by
    intro n
    rw [BodyLimits.Occurrence.visit]
  constructor
  · intro n
    cases n with
    | zero => intro _ _ bad; contradiction
    | succ n => rw [steps]; exact Cost.seq growsAdd (cost n)
  intro n room
  cases n with
  | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
  | succ n =>
    rw [steps] at room
    have split := Room.split room growsAdd (cost n)
    refine ⟨?_,⟨n,split.2⟩,fun _ => ⟨id,id⟩⟩
    intro _ eq
    obtain ⟨before,_,hit,apart⟩ := split.1.none growsAdd
    cases hit
    change s = sp at eq
    rw [eq] at apart
    change (pin sp :: before).count (pin sp) = _ at apart
    simp at apart

open BodyLayout.Conditions in
theorem namePosition {tail w ss cx a t k z v}
    (pos : BodyExpr.NameVisit d tail w c b ss n cx a e t k)
    (run : (values d w ss tail).run b = .ok (v,z)) :
    ∃ y u, (Check.exprAt d e t).run a = .ok (y,u) ∧ InputAt tail b z ss a u e := by
  induction pos with
  | tailValue =>
    simp only [values,List.forIn_nil,pure_bind] at run
    exact ⟨_,_,run,.tail⟩
  | rhs _ read =>
    obtain ⟨_,head,rest⟩ := valuesCons run
    obtain ⟨_,_,⟨_,_,_,ann,expr,_,pat⟩⟩ := rhsRun head
    rw [read] at ann
    cases ann
    exact ⟨_,_,expr,.head read pat rest⟩
  | later head _ ih =>
    obtain ⟨_,first,rest⟩ := valuesCons run
    rw [head] at first
    cases first
    obtain ⟨_,_,expr,sub⟩ := ih rest
    exact ⟨_,_,expr,.next head sub⟩

/-- Follow a translation position in the actual standalone block.
Only the checker result at that position supplies the exit state. -/
theorem DefinitionSites.namedInput {mid z raw v w p start ss tail base cx a t k}
    (sites : DefinitionSites c b z (.mk (.block (.mk ss tail p)) s))
    (run : (Check.exprAt (d+4) (.mk (.block (.mk ss tail p)) s) w).run b = .ok (v,z))
    (body : (Check.exprBodyAt (d+2) (.mk (.block (.mk ss tail p)) s) w).run b = .ok (raw,mid))
    (enter : Check.enter.run b = .ok ((),start))
    (pos : BodyExpr.NameVisit d tail w base start ss n cx a e t k) :
    ∃ y u, (Check.exprAt d e t).run a = .ok (y,u) ∧ DefinitionSites c a u e := by
  obtain ⟨_,_,_,entered,loop,leave,_⟩ := valuesBlockRun body
  rw [enter] at entered
  cases entered
  obtain ⟨_,_,child,input⟩ := namePosition pos loop
  exact ⟨_,_,child,sites.blockInput run body enter leave input pos.progress.record⟩

end

/-- Read the protected root of any assignment subtree. The slot
can contain a more precise type than the checker result. -/
theorem DefinitionSites.root {z v w outer} (sites : DefinitionSites q b z e)
    (run : (Check.exprAt d e w).run b = .ok (v,z)) (active : b.record = true)
    (same : q.toCx = scanCx { c with met := outer }) (site : BodyLimits.site q e.sp = .ok ())
    (layout : lay c.st layDepth v.ty = some σ) :
    ∃ src, c.tyAtRec c.unit e.sp = some src ∧ Check.compatible src v.ty = true ∧
      BodyExpr.NumericRead c e.sp σ ∧
      ∀ dst, c.wantAtRec c.unit e.sp = some dst → lay c.st layDepth dst = some σ := by
  obtain ⟨keep,target⟩ := sites.checked (.here run)
  rw [same] at keep site target
  obtain ⟨src,read,ok,_⟩ := TypeWrite.agreement (c := c) run active keep
  have numeric : BodyExpr.NumericRead c e.sp σ :=
    Option.bind_eq_some_iff.mpr ⟨src,read,(BodyExpr.compatibleLayout ok).trans layout⟩
  exact ⟨src,read,ok,numeric,target site numeric⟩

/-- A unary operator or tuple projection checks a single operand.
Keep the whole descendant interval, including conversions below it. -/
theorem DefinitionSites.single {z mid raw v w kind x} (form : BodyLayout.Operand.Single kind x)
    (sites : DefinitionSites c b z (.mk kind s))
    (run : (Check.exprAt (d+2) (.mk kind s) w).run b = .ok (v,z))
    (body : (Check.exprBodyAt d (.mk kind s) w).run b = .ok (raw,mid)) :
    DefinitionSites c b mid x := by
  apply sites.under (.full ⟨_,.inl run⟩ body) rfl
  intro y cost
  obtain ⟨whole,room,proper⟩ := form.enclose (sp := s) (y := y) cost
  exact ⟨whole,proper,fun n paid => ⟨⟨_,room n paid⟩,fun _ => ⟨id,id⟩⟩⟩

section
open BodyLayout BodyLayout.Operand BodyHistory.Slots
local notation "walk" => BodyLimits.Occurrence.visit

/-- Split the checker at its actual left exit, including when the left
side is itself a flattened accumulator. -/
theorem DefinitionSites.forward {z mid l r a i hint arg}
    (sites : DefinitionSites c b z e) (exit : Finish e mid z)
    (shape : Pair l r e) (flag : a.record = b.record) (first : BodyExpr.FoldStep b a l)
    (last : Binary.CheckChild i a r hint arg mid) :
    DefinitionSites c b a l ∧ a.record = b.record ∧ DefinitionSites c a mid r := by
  have finish : BodyExpr.FoldStep a mid r := by
    cases last with
    | full check => exact BodyExpr.FoldStep.full check
    | inner check => exact fun good h => ((Slots.step i).exprInnerAt _ _ good h check).1
  refine ⟨?_,flag,?_⟩
  · apply sites.under exit rfl
    intro x sub
    have cost : ∀ n, Cost x.sp (walk n (.expr l) >>= fun _ => walk n (.expr r)) 1 :=
      fun n => Cost.seq (sub n) growsVisit
    obtain ⟨whole,proper⟩ := shape.enclose (x := x) cost
    refine ⟨whole,proper,?_⟩
    rintro (_|n) room
    · obtain ⟨_,_,bad,_⟩ := room; contradiction
    rw [shape.walks] at room
    obtain ⟨focus,away⟩ := (room.split growsAdd (cost n)).2.split (sub n) growsVisit
    exact ⟨⟨_,focus⟩,fun eq => ⟨id,finish
      (child.expr (d := n) fun _ => by rw [eq]; exact away.none growsVisit)⟩⟩
  · apply sites.under exit flag
    intro x sub
    have cost : ∀ n, Cost x.sp (walk n (.expr l) >>= fun _ => walk n (.expr r)) 1 :=
      fun n => Cost.seq growsVisit (sub n)
    obtain ⟨whole,proper⟩ := shape.enclose (x := x) cost
    refine ⟨whole,proper,?_⟩
    rintro (_|n) room
    · obtain ⟨_,_,bad,_⟩ := room; contradiction
    rw [shape.walks] at room
    obtain ⟨away,focus⟩ := (room.split growsAdd (cost n)).2.split growsVisit (sub n)
    exact ⟨⟨_,focus⟩,fun eq => ⟨first
      (child.expr (d := n) fun _ => by rw [eq]; exact away.none growsVisit),id⟩⟩

theorem DefinitionSites.pair {z mid raw v w l r a i hint arg}
    (sites : DefinitionSites c b z e)
    (run : (Check.exprAt (d+2) e w).run b = .ok (v,z))
    (body : (Check.exprBodyAt d e w).run b = .ok (raw,mid))
    (shape : Pair l r e) (first : Interval b a l)
    (last : (Check.exprAt i r hint).run a = .ok (arg,mid)) :
    DefinitionSites c b a l ∧ a.record = b.record ∧ DefinitionSites c a mid r := by
  exact sites.forward (.full ⟨_,.inl run⟩ body) shape first.progress.record first.safe (.full last)

/-- A contextual left operand can be checked last. Split the source
occurrence count in syntax order, but carry saved writes in run order. -/
theorem DefinitionSites.reversed {z mid l r a i left right hint}
    (sites : DefinitionSites c b z e)
    (exit : Finish e mid z)
    (shape : Pair l r e)
    (rhs : (Check.exprAt i r none).run b = .ok (right,a))
    (lhs : (Check.exprAt i l hint).run a = .ok (left,mid)) :
    DefinitionSites c a mid l ∧ a.record = b.record ∧ DefinitionSites c b a r := by
  have first := Operand.interval rhs Index.Good.none
  refine ⟨?_,first.progress.record,?_⟩
  · apply sites.under exit first.progress.record
    intro x sub
    have cost : ∀ n, Cost x.sp (walk n (.expr l) >>= fun _ => walk n (.expr r)) 1 :=
      fun n => Cost.seq (sub n) growsVisit
    obtain ⟨whole,proper⟩ := shape.enclose (x := x) cost
    refine ⟨whole,proper,?_⟩
    rintro (_|n) room
    · obtain ⟨_,_,bad,_⟩ := room; contradiction
    rw [shape.walks] at room
    obtain ⟨focus,away⟩ := (room.split growsAdd (cost n)).2.split (sub n) growsVisit
    exact ⟨⟨_,focus⟩,fun eq => ⟨first.safe
      (child.expr (d := n) fun _ => by rw [eq]; exact away.none growsVisit),id⟩⟩
  · apply sites.under exit rfl
    intro x sub
    have cost : ∀ n, Cost x.sp (walk n (.expr l) >>= fun _ => walk n (.expr r)) 1 :=
      fun n => Cost.seq growsVisit (sub n)
    obtain ⟨whole,proper⟩ := shape.enclose (x := x) cost
    refine ⟨whole,proper,?_⟩
    rintro (_|n) room
    · obtain ⟨_,_,bad,_⟩ := room; contradiction
    rw [shape.walks] at room
    obtain ⟨away,focus⟩ := (room.split growsAdd (cost n)).2.split growsVisit (sub n)
    exact ⟨⟨_,focus⟩,fun eq => ⟨id,BodyExpr.FoldStep.full lhs
      (child.expr (d := n) fun _ => by rw [eq]; exact away.none growsVisit)⟩⟩

/-- In a comparison only the right side can end at the intrinsic
check. Keep the exact call and the layout selected by pairCheckedV. -/
def SiblingSite (c : Cx) (d : Nat) (right : Bool) (x : SExpr) (t : Check.Ty) : Prop :=
  ∃ b z w v, ((Check.exprAt d x w).run b = .ok (v,z) ∨
      (right = true ∧ (Check.exprInnerAt (d-1) x w).run b = .ok (v,z) ∧
        ∃ prior, w = some (Check.siblingTy prior) ∧ Check.compatible v.ty (Check.siblingTy prior) = true)) ∧
    b.record = true ∧ DefinitionSites c b z x ∧ ∀ st n, lay st n v.ty = lay st n t

theorem DefinitionSites.siblings {z mid l r op i t}
    (sites : DefinitionSites c b z (.mk (.binary op l r) s))
    (exit : Finish (.mk (.binary op l r) s) mid z)
    (active : b.record = true) (tree : Binary.Siblings i b l r mid t) :
    SiblingSite c i false l t ∧ SiblingSite c i true r t := by
  cases tree with
  | left _ lhs rhs compatible inferred =>
    obtain ⟨ls,flag,rs⟩ := sites.forward exit .binary
      (interval lhs Index.Good.none).progress.record (BodyExpr.FoldStep.full lhs) (.inner rhs)
    refine ⟨⟨_,_,_,_,.inl lhs,active,ls,inferred⟩,⟨_,_,_,_,.inr ⟨rfl,rhs,_,rfl,compatible⟩,flag.trans active,rs,?_⟩⟩
    intro st n
    rw [BodyExpr.compatibleLayout compatible,BodyExpr.siblingLayout,inferred]
  | right _ rhs lhs same inferred =>
    obtain ⟨ls,flag,rs⟩ := sites.reversed exit .binary rhs lhs
    exact ⟨⟨_,_,_,_,.inl lhs,flag.trans active,ls,inferred⟩,
      ⟨_,_,_,_,.inl rhs,active,rs,fun st n => (same st n).symm.trans (inferred st n)⟩⟩

/-- The first typed pair either gets an explicit collection expectation
or follows the same inference schedule as equality. Keep the checker
depth of the actual operands in either case. -/
theorem DefinitionSites.initial {z mid w l r op p h}
    (sites : DefinitionSites c b z (.mk (.binary op l r) s))
    (exit : Finish (.mk (.binary op l r) s) mid z)
    (active : b.record = true)
    (run : (Binary.initial d op w l r).run b = .ok ((p,h),mid)) :
    ∃ i, SiblingSite c i false l p.ty ∧ SiblingSite c i true r p.ty := by
  unfold Binary.initial at run
  cases keep : Binary.keeps w with
  | false =>
    rw [ite_eq_right (by simp [keep])] at run
    cases d with
    | zero => rw [Check.pairAt] at run; contradiction
    | succ d => exact ⟨_,sites.siblings exit active (Binary.siblings run)⟩
  | true =>
    rw [ite_eq_left keep] at run
    obtain ⟨_,_,lhs,more⟩ := bindRun run
    obtain ⟨_,_,rhs,done⟩ := bindRun more
    cases done
    obtain ⟨ls,flag,rs⟩ := sites.forward exit .binary
      (((Pass.step d).exprAt _ _).progress (b := true) lhs).record
      (BodyExpr.FoldStep.full lhs) (.full rhs)
    obtain ⟨_,_,_,_,trace⟩ := BodyExpr.traceExpr rhs
    exact ⟨d,⟨_,_,_,_,.inl lhs,active,ls,fun _ _ => rfl⟩,
      ⟨_,_,_,_,.inl rhs,flag.trans active,rs,fun st n =>
        trace.expectedLayout.trans (BodyExpr.TypedOp.operandLayout op _ st n)⟩⟩

/-- A flattened prefix checks the operands and leaves the prefix
itself untouched. Requiring only its children to be disjoint lets the
same proof watch a later operand or the skipped prefix span. -/
theorem typedInterval {op w v z} (kind : Chain.Typed op)
    (tree : Binary.Fold.Spine d op w b e v z) :
    z.record = b.record ∧ ∀ {k : Focus}, Good k e.k → State k b → State k z := by
  induction tree with
  | first _ run =>
    refine ⟨(((Pass.step (d+1)).defaultBinaryAt _ _ _ _ _).run (b := true) run).record,?_⟩
    intro k kids start
    exact ((Slots.step (d+1)).defaultBinaryAt _ _ _ _ _ kids.1 kids.2 start run).1
  | @step l r pos y a p h u v z tree pair last ih =>
    refine ⟨?_,?_⟩
    · cases d with
      | zero => rw [Check.binaryValuesAt] at last; contradiction
      | succ i =>
        cases (Binary.typedResult kind last).1
        apply Eq.trans _ ih.1
        unfold Binary.Fold.nextPair at pair
        split at pair
        · obtain ⟨_,_,rhs,done⟩ := bindRun pair
          cases done
          exact (((Pass.step (i+1)).exprAt _ _).progress (b := true) rhs).record
        exact (((Pass.step (i+1)).pairRhsAt _ _).run (b := true) pair).record
    intro k kids start
    have parts : Good k l ∧ Good k r := kids
    exact BodyExpr.FoldStep.typed (w := w) pair last parts.2 (ih.2 parts.1.decompose.2 start)

/-- Read the accumulator layout and split off the next operand.
Only the operand has a recorded type. -/
theorem DefinitionSites.typedStep {z mid w l r op a y p h}
    (sites : DefinitionSites c b z (.mk (.binary op l r) s))
    (exit : Finish (.mk (.binary op l r) s) mid z)
    (active : b.record = true) (kind : Chain.Typed op)
    (tree : Binary.Fold.Spine d op w b l y a)
    (run : (Binary.Fold.nextPair d op w y r).run a = .ok ((p,h),mid)) :
    DefinitionSites c b a l ∧ c.tyAtRec c.unit l.sp = none ∧ c.wantAtRec c.unit l.sp = none ∧
      (∀ st n, lay st n y.ty = lay st n p.ty) ∧ SiblingSite c d true r p.ty := by
  obtain ⟨flag,safe⟩ := typedInterval kind tree
  have first : BodyExpr.FoldStep b a l := fun good => safe good.decompose.2
  have empty : DefinitionSites c b a l →
      c.tyAtRec c.unit l.sp = none ∧ c.wantAtRec c.unit l.sp = none := by
    intro sub
    exact sub.skipped ⟨fun n => costRoot n l,fun eq room => safe (Slots.children room eq)⟩
  unfold Binary.Fold.nextPair at run
  split at run
  · obtain ⟨_,_,rhs,done⟩ := bindRun run
    cases done
    obtain ⟨ls,_,rs⟩ := sites.forward exit .binary flag first (.full rhs)
    obtain ⟨_,_,_,_,trace⟩ := BodyExpr.traceExpr rhs
    exact ⟨ls,(empty ls).1,(empty ls).2,fun _ _ => rfl,
      ⟨_,_,_,_,.inl rhs,flag.trans active,rs,fun st n =>
        trace.expectedLayout.trans (BodyExpr.TypedOp.operandLayout op _ st n)⟩⟩
  cases d with
  | zero => rw [Check.pairRhsAt] at run; contradiction
  | succ d =>
    rw [Check.pairRhsAt.eq_def] at run
    obtain ⟨_,_,rhs,done⟩ := bindRun run
    obtain ⟨ok,rfl,ty⟩ := Binary.pairCompatible done
    obtain ⟨ls,_,rs⟩ := sites.forward exit .binary flag first (.inner rhs)
    refine ⟨ls,(empty ls).1,(empty ls).2,ty,⟨_,_,_,_,.inr ⟨rfl,rhs,_,rfl,ok⟩,
      flag.trans active,rs,?_⟩⟩
    intro st n
    rw [BodyExpr.compatibleLayout ok,BodyExpr.siblingLayout,ty]

/-- An intrinsic sibling has no expectedV write. Read its own type
directly and use the same layout equation as for a full operand. -/
theorem SiblingSite.read {right t} (child : SiblingSite c d right e t)
    (site : BodyLimits.site c e.sp = .ok ()) :
    ∃ σ, lay c.st layDepth t = some σ ∧ BodyExpr.NumericRead c e.sp σ := by
  obtain ⟨a,z,w,v,check,active,sites,inferred⟩ := child
  have read : ∃ src, c.tyAtRec c.unit e.sp = some src ∧ Check.compatible src v.ty = true := by
    rcases check with full | ⟨_,inner,_⟩
    · obtain ⟨_,hit,ok,_⟩ := TypeWrite.agreement full active (sites.checked (.here full)).1
      exact ⟨_,hit,ok⟩
    exact ⟨_,Binary.innerRead inner active (sites.checked (.intrinsic inner)).1,
      TypeWrite.compatibleSelf _⟩
  obtain ⟨src,hit,ok⟩ := read
  obtain ⟨σ,layout⟩ := BodyExpr.siteLayout site hit
  rw [← inferred]
  exact ⟨_,(BodyExpr.compatibleLayout ok).symm.trans layout,Option.bind_eq_some_iff.mpr ⟨_,hit,layout⟩⟩

/-- A sibling probe omits expectedV. Replaying that wrapper may add a
conversion, but the sibling hint never narrows to Nat. Transport the type
slots back without claiming the conversion history runs backwards. -/
private theorem siblingExit {z : St} {x : SExpr} {v : Check.V} {t}
    (ok : Check.compatible v.ty (Check.siblingTy t) = true) :
    ∃ u, (Check.expectedV x v (some (Check.siblingTy t))).run z =
        .ok (Check.coerce v (Check.siblingTy t),u) ∧
      ∀ {k : Focus}, State k u → State k z := by
  have nat : (Check.siblingTy t == Check.Ty.nat) = false := by
    cases t <;> simp only [Check.siblingTy] <;> rfl
  have narrow : Check.narrowsToNat v.ty (Check.siblingTy t) = false := by
    simp only [Check.narrowsToNat,nat,Bool.and_false]
  simp only [Check.expectedV,Check.expectTy,ok,nat,narrow,
    Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte]
  split <;> simp only [StateT.run_bind,StateT.run_get,pure_bind]
  repeat' first | refine ⟨_,rfl,?_⟩ | split
  all_goals intro k h; apply State.plain h <;> rfl

/-- Cut a checker interval where the remaining step preserves the
watched type slot. This also transports absence at flattened prefixes. -/
private theorem DefinitionSites.cut {z u} (sites : DefinitionSites c b z e)
    (keep : ∀ {k : Focus}, State k u → State k z) : DefinitionSites c b u e := by
  constructor
  · intro x a child
    apply sites.saved
    refine ⟨child.cost,?_⟩
    intro mode n k h active room
    obtain ⟨held,node⟩ := child.protect h active room
    exact ⟨keep held,node⟩
  · intro x skip
    exact sites.skipped ⟨skip.cost,fun eq room h => keep (skip.keep eq room h)⟩

/-- Only a fixed-width probe against a literal set stops at the
intrinsic call. The integer path completes at the actual expectedV
exit, which can differ from the post-state of the saved type. -/
def ProbeSite (c : Cx) (d : Nat) (b : St) (l : SExpr) (p : Check.V) (m : St) : Prop :=
  (∃ i, SiblingSite c i false l p.ty) ∨
  (Check.isBv p.ty = true ∧ (Check.exprInnerAt d l (some (Check.probeTy .int))).run b =
    .ok (p,m) ∧ DefinitionSites c b m l)

theorem DefinitionSites.member {z mid l r p m t start hint y u}
    (sites : DefinitionSites c b z (.mk (.binary .in_ l r) s))
    (exit : Finish (.mk (.binary .in_ l r) s) mid z)
    (active : b.record = true)
    (order : BodyQuant.ProbeOrder d b l r mid p m t start hint y u) :
    TypeWrite.Survives c m l.sp ∧ ProbeSite c d b l p m ∧ DefinitionSites c start u r := by
  cases order with
  | infer _ test lhs rhs =>
    cases Binary.contextUnchanged test
    have first := interval lhs Index.Good.none
    obtain ⟨ls,_,rs⟩ := sites.forward exit .binary first.progress.record first.safe (.full rhs)
    exact ⟨(ls.checked (.here lhs)).1,
      .inl ⟨_,_,_,_,_,.inl lhs,active,ls,fun _ _ => rfl⟩,rs⟩
  | known _ test rhs _ lhs =>
    cases Binary.contextUnchanged test
    obtain ⟨ls,flag,rs⟩ := sites.reversed exit .binary rhs lhs
    exact ⟨(ls.checked (.here lhs)).1,
      .inl ⟨_,_,_,_,_,.inl lhs,flag.trans active,ls,fun _ _ => rfl⟩,rs⟩
  | literal _ lhs width rhs =>
    rcases BodyQuant.literalProbe width with ⟨bits,rfl,rfl⟩ | ⟨_,rfl,v,meet⟩
    · have flag := (((Pass.step d).exprInnerAt _ _).progress (b := true) lhs).record
      obtain ⟨ls,_,rs⟩ := sites.forward exit .binary flag
        (fun good h => ((Slots.step d).exprInnerAt _ _ good h lhs).1) (.full rhs)
      exact ⟨(ls.checked (.intrinsic lhs)).1,.inr ⟨bits,lhs,ls⟩,rs⟩
    · have full : (Check.exprAt (d+1) l (some (Check.probeTy .int))).run b = .ok (v,start) := by
        rw [Check.exprAt,StateT.run_bind,lhs,okBind]
        exact meet
      have flag := (((Pass.step (d+1)).exprAt _ _).progress (b := true) full).record
      obtain ⟨ls,_,rs⟩ := sites.forward exit .binary flag (BodyExpr.FoldStep.full full) (.full rhs)
      have inner := ls.cut (u := m) (fun h => (Slots.Safe.expectedInt _ _ h meet).1)
      obtain ⟨_,_,_,_,trace⟩ := BodyExpr.traceExpr full
      refine ⟨(inner.checked (.intrinsic lhs)).1,.inl ⟨_,_,_,_,_,.inl full,active,ls,?_⟩,rs⟩
      intro st n
      exact trace.expectedLayout.trans
        (BodyExpr.compatibleLayout ((BodyExpr.expectedResult meet).1 _ rfl)).symm

theorem DefinitionSites.completeSibling {z v t}
    (sites : DefinitionSites c b z e)
    (inner : (Check.exprInnerAt (d-1) e (some (Check.siblingTy t))).run b = .ok (v,z))
    (ok : Check.compatible v.ty (Check.siblingTy t) = true) :
    ∃ u, (Check.exprAt d e (some (Check.siblingTy t))).run b =
      .ok (Check.coerce v (Check.siblingTy t),u) ∧ DefinitionSites c b u e := by
  cases d with
  | zero => rw [Check.exprInnerAt] at inner; contradiction
  | succ d =>
    simp only [Nat.add_sub_cancel] at inner
    obtain ⟨u,hit,keep⟩ := siblingExit (x := e) (z := z) ok
    refine ⟨u,?_,sites.cut keep⟩
    rw [Check.exprAt.eq_def]
    dsimp only
    rw [StateT.run_bind,inner,okBind]
    exact hit

/-- Recover a full input for the translation induction. This replay
preserves layouts and type slots. Its coercion writes can differ. -/
theorem SiblingSite.asFull {right t} (child : SiblingSite c d right e t) :
    ∃ a z w v, (Check.exprAt d e w).run a = .ok (v,z) ∧ a.record = true ∧
      DefinitionSites c a z e ∧ ∀ st n, lay st n v.ty = lay st n t := by
  obtain ⟨a,z,w,v,check,active,sites,inferred⟩ := child
  rcases check with full | ⟨_,inner,prior,rfl,ok⟩
  · exact ⟨_,_,_,_,full,active,sites,inferred⟩
  obtain ⟨_,full,sub⟩ := sites.completeSibling (d := d) inner ok
  refine ⟨_,_,_,_,full,active,sub,?_⟩
  intro st n
  exact (BodyExpr.coerceLayout (v := v) (BodyExpr.compatibleLayout ok)).trans
    ((BodyExpr.compatibleLayout ok).symm.trans (inferred st n))

/-- One recorded operand, with the expectation chosen by the checker. -/
structure OperandSites (c : Cx) (first : Bool) (d : Nat) (t : Check.Ty)
    (b : St) (e : SExpr) (z : St) : Prop where
  item : Binary.Operand first d t b e z
  active : b.record = true
  sites : DefinitionSites c b z e

/-- Only the left input of the outer operation can be an accumulator.
Each internal step carries the vacancy of its own span. -/
inductive ChainSites (c : Cx) (op : _root_.Surface.BinaryOp) (d : Nat) (t : Check.Ty) (b : St) :
    SExpr → St → Prop where
  | first {x z} (atomic : op = .implies ∨ BodyExpr.sameLeft op x ≠ true)
      (item : OperandSites c true d t b x z) : ChainSites c op d t b x z
  | step {l r a z s} (flat : op ≠ .implies)
      (left : ChainSites c op d t b l a) (right : OperandSites c false d t a r z)
      (absent : c.tyAtRec c.unit s = none ∧ c.wantAtRec c.unit s = none) :
      ChainSites c op d t b (.mk (.binary op l r) s) z

private theorem operandInterval {z first t} (item : Binary.Operand first d t b e z) :
    Interval b z e := by
  cases item with
  | logic _ run => exact interval run (wantBool _)
  | numeric want run ty =>
    subst_vars
    apply interval run
    split
    · exact Index.Good.none
    · exact wantScalar _ ty

private theorem DefinitionSites.splitChain {z mid op l r a t}
    (sites : DefinitionSites c b z (.mk (.binary op l r) s))
    (exit : Finish (.mk (.binary op l r) s) mid z) (active : b.record = true)
    (first : Interval b a l) (right : Binary.Operand false d t a r mid) :
    DefinitionSites c b a l ∧ OperandSites c false d t a r mid := by
  have pair : DefinitionSites c b a l ∧ a.record = b.record ∧ DefinitionSites c a mid r := by
    cases right with
    | logic _ run | numeric _ run _ => exact sites.forward exit .binary first.progress.record first.safe (.full run)
  exact ⟨pair.1,right,pair.2.1.trans active,pair.2.2⟩

/-- Build the prefix interval along with the observations it transports.
At an interior node only its two children run. The shared skipped-slot
lemma handles the rest of the constant pass and all later visits. -/
theorem DefinitionSites.flat {op t j z} (tree : Binary.Chain op d t b j e z) :
    Interval b z e ∧ (b.record = true → DefinitionSites c b z e →
      (op = .implies → j = d) → ChainSites c op d t b e z) := by
  induction tree with
  | first atomic item =>
    exact ⟨operandInterval item,fun active sites _ => .first atomic ⟨item,active,sites⟩⟩
  | @step j l r a z pos rest _ right ih =>
    have last := operandInterval right
    refine ⟨Pair.binary.chain ih.1 last,?_⟩
    intro active sites ordinary
    obtain ⟨ls,rs⟩ := sites.splitChain ⟨fun _ h => h⟩ active ih.1 right
    refine .step (fun eq => by specialize ordinary eq; omega) (ih.2 active ls rest) rs ?_
    apply sites.skipped
    refine ⟨fun n => costRoot n (.mk (.binary op l r) pos),?_⟩
    intro k n eq room start
    have kids : Good k l ∧ Good k r := Slots.children (e := .mk (.binary op l r) pos) room eq
    exact last.safe kids.2 (ih.1.safe kids.1 start)

/-- Separate the full outer write from its flattened left input and
the last checked operand. Implication keeps its left input intact. -/
theorem DefinitionSites.chain {z mid op l r t raw w i v}
    (sites : DefinitionSites c b z (.mk (.binary op l r) s))
    (run : (Check.exprAt (i+2) (.mk (.binary op l r) s) w).run b = .ok (v,z))
    (body : (Check.exprBodyAt i (.mk (.binary op l r) s) w).run b = .ok (raw,mid))
    (active : b.record = true)
    (tree : Binary.Chain op d t b (d+4) (.mk (.binary op l r) s) mid) :
    ∃ a, ChainSites c op d t b l a ∧ OperandSites c false d t a r mid := by
  cases tree with
  | step ordinary left right =>
    obtain ⟨first,recorded⟩ := DefinitionSites.flat (c := c) left
    obtain ⟨ls,rs⟩ := sites.splitChain (.full ⟨_,.inl run⟩ body) active first right
    exact ⟨_,recorded active ls ordinary,rs⟩

/-- Pair checks abstract away their final state. Recover each operand
from the same pairAt call before descending into its assignment sites. -/
def NumericOperand (c : Cx) (d : Nat) (x : SExpr) (t : Check.Ty) : Prop :=
  ∃ b v w z, (Check.exprAt d x w).run b = .ok (v,z) ∧ b.record = true ∧
    DefinitionSites c b z x ∧ BodyExpr.scalar v.ty = some t

theorem DefinitionSites.paired {z mid raw v w l r op}
    (kind : BodyExpr.Paired op l)
    (sites : DefinitionSites c b z (.mk (.binary op l r) s))
    (run : (Check.exprAt (d+3) (.mk (.binary op l r) s) w).run b = .ok (v,z))
    (body : (Check.exprBodyAt (d+1) (.mk (.binary op l r) s) w).run b = .ok (raw,mid))
    (active : b.record = true) :
    ∃ i t, d = i+3 ∧ Binary.Result op t raw.ty ∧
      NumericOperand c i l t ∧ NumericOperand c i r t := by
  obtain ⟨i,t,rfl,tree,result⟩ := Binary.pairRun kind body
  obtain ⟨j,p,h,eq,call⟩ := Want.pairedRun kind body
  cases eq
  have actual := BodyExpr.pairOrder call
  refine ⟨_,_,rfl,result,?_⟩
  cases tree with
  | left order lhs inner rhs lt rt =>
    obtain ⟨_,_,left,last⟩ := actual.leftRuns order
    rw [lhs] at left
    cases left
    cases i with
    | zero => rw [Check.pairRhsAt] at last; contradiction
    | succ i =>
      rw [Check.pairRhsAt.eq_def] at last
      obtain ⟨_,_,hit,join⟩ := bindRun last
      simp only [Nat.add_sub_cancel] at inner
      rw [inner] at hit
      cases hit
      cases BodyExpr.joinedState join
      have pre := Operand.interval lhs Index.Good.none
      obtain ⟨ls,flag,rs⟩ := sites.pair run body .binary pre rhs
      exact ⟨⟨_,_,_,_,lhs,active,ls,lt⟩,⟨_,_,_,_,rhs,flag.trans active,rs,rt⟩⟩
  | right order rhs lhs lt rt =>
    obtain ⟨_,left⟩ := actual.rightRun order rhs
    rw [lhs] at left
    cases left
    obtain ⟨ls,flag,rs⟩ := sites.reversed (.full ⟨_,.inl run⟩ body) .binary rhs lhs
    exact ⟨⟨_,_,_,_,lhs,flag.trans active,ls,lt⟩,⟨_,_,_,_,rhs,active,rs,rt⟩⟩

/-- Implication always checks its left operand. For conjunction and
disjunction this two-call schedule applies at the base of a chain. -/
theorem DefinitionSites.logical {z mid raw v w l r op}
    (kind : BodyExpr.Logical op) (single : op = .implies ∨ BodyExpr.sameLeft op l ≠ true)
    (sites : DefinitionSites c b z (.mk (.binary op l r) s))
    (run : (Check.exprAt (d+3) (.mk (.binary op l r) s) w).run b = .ok (v,z))
    (body : (Check.exprBodyAt (d+1) (.mk (.binary op l r) s) w).run b = .ok (raw,mid)) :
    raw.ty = .bool ∧ ∃ i a x y, d = i+1 ∧
      (Check.exprAt i l (some .bool)).run b = .ok (x,a) ∧
      (Check.exprAt i r (some .bool)).run a = .ok (y,mid) ∧
      DefinitionSites c b a l ∧ a.record = b.record ∧ DefinitionSites c a mid r := by
  obtain ⟨i,rfl,ty,tree⟩ := BodyExpr.logicRun kind body
  cases tree with
  | branch ordinary left rhs =>
    cases left with
    | leaf _ lhs =>
      have good : Index.Good (Index.extent b) (some Check.Ty.bool) :=
        Index.Good.some (Index.Nominal.scalar trivial)
      exact ⟨ty,_,_,_,_,rfl,lhs,rhs,sites.pair run body .binary (Operand.interval lhs good) rhs⟩
    | branch =>
      rcases single with yes | no
      · have := ordinary yes
        omega
      · exact (no (by cases op <;> rfl)).elim

end

section
open BodyLayout BodyLayout.Operand
open BodyExpr (Items Element tupleWants)
open BodyHistory.Slots

private theorem itemsProgress {xs ws vs z} (rows : Items d b xs ws z vs) :
    Pass.Progress true b z := by
  induction rows with
  | nil => exact .refl _
  | cons run _ ih => exact (((Pass.step d).exprAt _ _).progress run).trans ih

private theorem itemsSafe {xs ws vs z} {k : Focus} (rows : Items d b xs ws z vs)
    (away : Good k xs) (initial : State k b) : State k z := by
  induction rows with
  | nil => exact initial
  | cons run _ ih =>
    exact ih (fun _ mem => away _ (.tail _ mem))
      (((Slots.step d).exprAt _ _ (away _ (.head _)) initial run).1)

/-- Align the position used for the translation budget with the
actual checked siblings on both sides of this occurrence. -/
private theorem splitItems {xs ws vs a w i z v u}
    (rows : Items d b xs ws z vs) (pos : Element d b xs ws n a e w i)
    (run : (Check.exprAt d e w).run a = .ok (v,u)) :
    ∃ ls rs lw rw lv rv, xs = ls ++ e :: rs ∧
      Items d b ls lw a lv ∧ Items d u rs rw z rv := by
  induction pos generalizing vs with
  | here =>
    cases rows with
    | cons first more =>
      rw [run] at first
      cases first
      exact ⟨[],_,[],_,[],_,rfl,.nil,more⟩
  | later before _ ih =>
    cases rows with
    | cons first more =>
      rw [before] at first
      cases first
      obtain ⟨ls,rs,lw,rw,lv,rv,rfl,pre,post⟩ := ih more run
      exact ⟨_ :: ls,rs,_ :: lw,rw,_ :: lv,rv,rfl,.cons before pre,post⟩

/-- A permutation changes checker order but preserves the occurrence
budget. The prefix and suffix come from that same checker order. -/
private theorem checkedItem {xs kind w z a u mid ls rs lw rw lv rv raw i}
    (sites : DefinitionSites c b z (.mk kind s))
    (parent : ValueRun i b (.mk kind s) w z)
    (body : (Check.exprBodyAt i (.mk kind s) w).run b = .ok (raw,mid))
    (form : Operand.Elements kind xs) (perm : xs.Perm (ls ++ e :: rs))
    (pre : Items d b ls lw a lv) (post : Items d u rs rw mid rv) :
    a.record = b.record ∧ DefinitionSites c a u e := by
  have flag := (itemsProgress pre).record
  refine ⟨flag,?_⟩
  apply sites.under (.full parent body) flag
  intro y sub
  obtain ⟨cost,proper,cut⟩ := form.isolate (s := s) (y := y) perm sub
  refine ⟨cost,proper,?_⟩
  intro j room
  obtain ⟨here,away⟩ := cut j room
  exact ⟨here,fun eq => ⟨itemsSafe pre (away eq).1,itemsSafe post (away eq).2⟩⟩

/-- Pass the constant's recording to a checked tuple component.
The element may itself contain arbitrarily deep operands. -/
theorem DefinitionSites.tuple {xs w z v a t i arg u}
    (sites : DefinitionSites c b z (.mk (.tuple xs) s))
    (run : (Check.exprAt (d+3) (.mk (.tuple xs) s) w).run b = .ok (v,z))
    (pos : Element d b xs (tupleWants xs w) n a e t i)
    (checked : (Check.exprAt d e t).run a = .ok (arg,u)) :
    a.record = b.record ∧ DefinitionSites c a u e ∧ a.cur = b.cur ∧ Pass.During u z := by
  have parent : ValueRun (d+1) b (.mk (.tuple xs) s) w z := ⟨_,.inl run⟩
  obtain ⟨_,_,body,exit⟩ := parent.body
  obtain ⟨_,rows,_⟩ := BodyExpr.tupleRun body
  obtain ⟨ls,rs,_,_,_,_,order,pre,post⟩ := splitItems rows pos checked
  have perm : xs.Perm (ls ++ e :: rs) := by rw [order]
  obtain ⟨flag,sub⟩ := checkedItem sites parent body .tuple perm pre post
  exact ⟨flag,sub,(itemsProgress pre).cur,(itemsProgress post).during.trans exit⟩

/-- A seed has already been checked before the loop. The remaining
runs are the ones with a fresh index, in the original list order. -/
private def remaining (pre : Option (Nat × Check.V)) (indices : List Nat) :=
  match pre with
  | none => indices
  | some (i,_) => indices.filter (· != i)

private theorem checkedSteps {xs pre ty is w z}
    (steps : BodyExpr.Steps d xs pre ty b is w z) :
    ∃ ws vs, Items d b ((remaining pre is).map fun j => xs[j]!) ws z vs ∧
      ∀ v ∈ vs, BodyExpr.LayoutEq v.ty ty := by
  induction steps with
  | nil => cases pre <;> exact ⟨[],[],.nil,by simp⟩
  | @check b i is w y a z fresh run layout _ ih =>
    obtain ⟨ws,vs,rows,good⟩ := ih
    have keep : remaining pre (i::is) = i :: remaining pre is := by
      cases pre with
      | none => rfl
      | some pair =>
        obtain ⟨j,p⟩ := pair
        have diff := (fresh j p rfl).symm
        simp [remaining,diff]
    rw [keep,List.map_cons]
    refine ⟨_,_,.cons run rows,?_⟩
    intro v mem
    rcases List.mem_cons.mp mem with rfl | hit
    · exact layout
    exact good _ hit
  | reuse hit _ ih =>
    subst pre
    simp only [remaining,List.filter_cons,bne_self_eq_false,Bool.false_eq_true,↓reduceIte] at ih ⊢
    exact ih

private theorem checkedSchedule {xs ty w z}
    (schedule : BodyExpr.Schedule d xs b ty z w) :
    ∃ ys ws vs, xs.Perm ys ∧ Items d b ys ws z vs ∧
      ∀ v ∈ vs, BodyExpr.LayoutEq v.ty ty := by
  have original : ((List.range xs.length).map fun i => xs[i]!) = xs := by
    apply List.ext_getElem (by simp)
    intro i h lt
    simp [List.getElem?_eq_getElem lt]
  cases schedule with
  | direct _ steps =>
    obtain ⟨_,_,rows,good⟩ := checkedSteps steps
    simp only [remaining,original] at rows
    exact ⟨_,_,_,.refl _,rows,good⟩
  | @seed i y a pick run layout steps =>
    obtain ⟨_,_,rows,good⟩ := checkedSteps steps
    have order := (BodyRecords.inferFirst ((BodyExpr.seedIndexRun pick).2 i rfl)).symm.map
      (fun j => xs[j]!)
    rw [original,List.map_cons] at order
    refine ⟨_,_,_,order,.cons run rows,?_⟩
    intro v mem
    rcases List.mem_cons.mp mem with rfl | hit
    · exact layout
    exact good _ hit

private theorem selectItem {ls rs ws z vs}
    (rows : Items d b (ls ++ e :: rs) ws z vs) :
    ∃ a t v u lw rw lv rv, Items d b ls lw a lv ∧
      (Check.exprAt d e t).run a = .ok (v,u) ∧ v ∈ vs ∧ Items d u rs rw z rv := by
  induction ls generalizing b ws vs with
  | nil =>
    cases rows with
    | cons first post => exact ⟨_,_,_,_,[],_,[],_,.nil,first,.head _,post⟩
  | cons _ _ ih =>
    cases rows with
    | cons first rest =>
      obtain ⟨_,_,_,_,_,_,_,_,pre,run,mem,post⟩ := ih rest
      exact ⟨_,_,_,_,_,_,_,_,.cons first pre,run,.tail _ mem,post⟩

/-- The scanner uses source order for fuel. Given any source member,
recover a check at the common layout in the actual inference order.
The entire permutation participates in the disjointness proof. -/
theorem DefinitionSites.collection {xs kind w z mid raw ty hint}
    (sites : DefinitionSites c b z (.mk kind s))
    (parent : ValueRun (d+2) b (.mk kind s) w z)
    (body : (Check.exprBodyAt (d+2) (.mk kind s) w).run b = .ok (raw,mid))
    (form : Operand.Elements kind xs) (schedule : BodyExpr.Schedule d xs b ty mid hint)
    (mem : e ∈ xs) :
    ∃ a t v u, (Check.exprAt d e t).run a = .ok (v,u) ∧ BodyExpr.LayoutEq v.ty ty ∧
      a.record = b.record ∧ DefinitionSites c a u e := by
  obtain ⟨ys,_,_,perm,rows,layouts⟩ := checkedSchedule schedule
  obtain ⟨ls,rs,rfl⟩ := List.append_of_mem (perm.mem_iff.mp mem)
  obtain ⟨_,_,_,_,_,_,_,_,pre,hit,entry,post⟩ := selectItem rows
  exact ⟨_,_,_,_,hit,layouts _ entry,checkedItem sites parent body form perm pre post⟩

private theorem rowItems {kt vt xs kw vw z} (rows : BodyExpr.Rows d kt vt b xs kw vw z) :
    ∃ ws vs, Items d b (entries xs) ws z vs := by
  induction rows with
  | nil => exact ⟨[],[],.nil⟩
  | cons key value _ _ _ ih =>
    obtain ⟨_,_,rest⟩ := ih
    exact ⟨_,_,.cons key (.cons value rest)⟩

/-- A row consumes one list step, but has two distinct checker intervals.
For a key the value belongs to the suffix. For a value the key belongs
to the prefix, even if the translator later guards that value. -/
private theorem splitRow {kt vt xs kw vw z i a t v u}
    (rows : BodyExpr.Rows d kt vt b xs kw vw z)
    (pos : BodyExpr.RowPosition d b xs kw vw i a e t)
    (run : (Check.exprAt d e t).run a = .ok (v,u)) :
    ∃ ls rs lw rw lv rv, entries xs = ls ++ e :: rs ∧
      Items d b ls lw a lv ∧ Items d u rs rw z rv := by
  induction pos with
  | key =>
    cases rows with
    | cons first second _ _ tail =>
      rw [run] at first
      cases first
      obtain ⟨_,_,rest⟩ := rowItems tail
      exact ⟨[],_,[],_,[],_,rfl,.nil,.cons second rest⟩
  | value key =>
    cases rows with
    | cons first second _ _ tail =>
      rw [key] at first
      cases first
      rw [run] at second
      cases second
      obtain ⟨_,_,rest⟩ := rowItems tail
      exact ⟨[_],_,_,_,_,_,rfl,.cons key .nil,rest⟩
  | @later _ k x _ _ _ _ _ _ _ _ _ _ _ key value _ ih =>
    cases rows with
    | cons first second _ _ tail =>
      rw [key] at first
      cases first
      rw [value] at second
      cases second
      obtain ⟨ls,rs,_,_,_,_,order,pre,post⟩ := ih tail run
      refine ⟨_ :: _ :: ls,rs,_,_,_,_,?_,.cons key (.cons value pre),post⟩
      exact congrArg (fun ys => k :: x :: ys) order

theorem DefinitionSites.mapEntry {xs w z v a t i arg u}
    (sites : DefinitionSites c b z (.mk (.map xs) s))
    (run : (Check.exprAt (d+3) (.mk (.map xs) s) w).run b = .ok (v,z))
    (pos : BodyExpr.RowPosition d b xs (BodyExpr.mapWants w).1 (BodyExpr.mapWants w).2 i a e t)
    (checked : (Check.exprAt d e t).run a = .ok (arg,u)) :
    e ∈ entries xs ∧ a.record = b.record ∧ DefinitionSites c a u e := by
  have parent : ValueRun (d+1) b (.mk (.map xs) s) w z := ⟨_,.inl run⟩
  obtain ⟨_,_,body,_⟩ := parent.body
  obtain ⟨_,_,_,rows⟩ := BodyExpr.mapRun body
  obtain ⟨ls,rs,_,_,_,_,order,pre,post⟩ := splitRow rows pos checked
  refine ⟨?_,checkedItem sites parent body .map (order ▸ .refl _) pre post⟩
  rw [order]
  exact List.mem_append_right _ List.mem_cons_self

end

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Paths
