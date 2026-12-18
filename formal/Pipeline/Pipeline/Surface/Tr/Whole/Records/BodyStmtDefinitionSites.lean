import Pipeline.Surface.Tr.Whole.Records.BodyStmtPaths
import Pipeline.Surface.Tr.Whole.Records.BodyExprCoverage
import Pipeline.Surface.Tr.Whole.Records.BodyStmtWindow
import Pipeline.Surface.Tr.Whole.Records.BodyConstantSlot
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
open BodyHistory.Slots BodyLayout BodyLayout.ConstantRows BodyLimits.Occurrence

/-- A constant is checked in its declaration unit outside specialization.
An operand saves its ordinary type. A skipped prefix preserves the
initially empty slot. Both use the same sibling intervals. -/
structure AssignmentSite (unit : Nat) (b z : St) (e x : SExpr)
    (ty : Option Check.Ty) (fact : Prop) : Prop where
  cost : ∀ n, Cost x.sp (BodyLimits.Occurrence.visit n (.expr e)) 1
  protect : ∀ {n}, let k := focus ⟨unit,none,false,false⟩ x.sp
    State k b → b.record = true → Room x.sp (BodyLimits.Occurrence.visit n (.expr e)) 1 →
    State (k.expect ty) z ∧ fact

/-- Follow a saved or absent slot out of the assignment and through
the remaining declaration and callable visits. -/
theorem AssignmentSite.finalRead {g model} {h : History g model st} {phase : Phases h}
    {rs : BodyLimits.RequestRoots st} {i block key item x ty fact}
    (assignment : ConstantRows.Visit st phase.declared key item e)
    (selected : BodyLimits.roots st = .ok rs) (assigned : item.value = some e)
    (caller : At h i block) (state : c.st = st) (owner : c.key = block.key)
    (unit : c.unit = item.valueUnit)
    (site : AssignmentSite c.unit (entering assignment.before item) assignment.after e x ty fact) :
    fact ∧ c.tyAtRec c.unit x.sp = ty := by
  rw [unit] at site ⊢
  let a := focus ⟨item.valueUnit,none,false,false⟩ x.sp
  have inj := BodyLimits.roots_spanInjective selected
  have pre := assignment.beforeValue selected assigned (site.cost checkDepth)
  have start := pre.atUnit item.valueUnit
  have init : State a (entering assignment.before item) :=
    start.keep (t := entering assignment.before item) rfl rfl rfl rfl rfl rfl rfl rfl start.calls rfl start.stored rfl rfl
  have flag := ((Pass.step checkDepth).exprAt _ _).progress (b := true) assignment.run
  obtain ⟨last,proof⟩ := site.protect (n := checkDepth) init
    (flag.record.symm.trans assignment.active) (assignment.sourceRoom inj assigned x.sp).1
  refine ⟨proof,?_⟩
  rw [assignment.finalLookup selected assigned caller state owner site.cost]
  apply assignment.throughJobs selected assigned (site.cost checkDepth)
  apply assignment.otherValues inj assigned (site.cost checkDepth) assignment.suffixChecks
    (Pass.intervals phase).total.constants (assignment.once selected).2
  refine last.restore (t := {assignment.after with cur := assignment.before.cur, body := assignment.before.body})
    (m := ⟨0,none,false,false⟩) ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl .free
  change Mode.mk assignment.before.cur assignment.after.within assignment.after.inMono
    assignment.after.synthetic = _
  rw [pre.cur,last.within,last.instance_,last.synthetic]
  rfl

end

/-- Every protected child of the assignment retains its type slot.
The scanner checks for conflicting conversions separately at each site. -/
def DefinitionSites (c : Cx) (b z : St) (e : SExpr) : Prop :=
  ∀ {x ty fact}, AssignmentSite c.unit b z e x ty fact →
    fact ∧ c.tyAtRec c.unit x.sp = ty ∧ (ty = none → c.wantAtRec c.unit x.sp = none) ∧
    ∀ {σ}, BodyLimits.site c x.sp = .ok () → BodyExpr.NumericRead c x.sp σ →
      ∀ dst, c.wantAtRec c.unit x.sp = some dst → lay c.st layDepth dst = some σ

/-- The assignment is outside specialization. A clean conversion therefore
uses a source and destination from the same table, even in a keyed caller. -/
theorem definitionSites {g model} {h : History g model st} {phase : Phases h}
    {rs : BodyLimits.RequestRoots st} {i block key item}
    (assignment : BodyLayout.ConstantRows.Visit st phase.declared key item e)
    (selected : BodyLimits.roots st = .ok rs) (assigned : item.value = some e)
    (caller : At h i block) (state : c.st = st) (owner : c.key = block.key)
    (unit : c.unit = item.valueUnit) :
    DefinitionSites c (BodyLayout.ConstantRows.entering assignment.before item) assignment.after e := by
  intro x ty fact child
  obtain ⟨proof,read⟩ := child.finalRead assignment selected assigned caller state owner unit
  have checked : BodyRecords.ConversionSources c.st := by rw [state]; exact BodyRecords.checkedSources h
  refine ⟨proof,read,fun empty => checked.typed.absent (read.trans empty),?_⟩
  intro σ site numeric dst want
  obtain ⟨src,slot,layout⟩ := Option.bind_eq_some_iff.mp numeric
  have read : c.checkTy x.sp = .ok src := by rw [Cx.checkTy,slot]; rfl
  have pair : BodyRecords.ConversionPair src dst := by
    apply (checked.pairOrCrossed site read want).resolve_right
    rintro ⟨specific,_⟩
    obtain ⟨job,pos,hit⟩ := Option.bind_eq_some_iff.mp caller.position
    rw [state,owner,unit] at specific
    exact specific (assignment.valueLookup selected assigned
      child.cost (List.mem_of_getElem? pos) hit)
  rw [← BodyExpr.compatibleLayout pair.compatible]
  exact layout

theorem DefinitionSites.checked {z x u} (sites : DefinitionSites c b z e)
    (child : BodyLayout.InsideValue b z e x u) :
    TypeWrite.Survives c u x.sp ∧
    ∀ {σ}, BodyLimits.site c x.sp = .ok () → BodyExpr.NumericRead c x.sp σ →
      ∀ dst, c.wantAtRec c.unit x.sp = some dst → lay c.st layDepth dst = some σ := by
  let k := BodyHistory.Slots.focus ⟨c.unit,none,false,false⟩ x.sp
  have saved : AssignmentSite c.unit b z e x (k.key.value u) (Slots.Recorded k x u) := by
    exact ⟨child.cost,fun h active room => child.protect (mode := ⟨c.unit,none,false,false⟩) h active room⟩
  obtain ⟨node,read,_,target⟩ := sites saved
  have off : (u.inMono || u.synthetic) = false := by
    rw [node.atNode.instance_,node.atNode.synthetic]; rfl
  refine ⟨⟨fun on => by rw [off] at on; contradiction,?_⟩,target⟩
  rw [TypeWrite.slot,off,ite_eq_right (by decide),show u.cur = c.unit from node.atNode.cur]
  exact read

open BodyHistory.Slots in
/-- A flattened operator is never passed through exprAt. Its snapshot
is the entry state, so the initial vacancy itself survives. -/
theorem DefinitionSites.skipped {z w x v}
    (sites : DefinitionSites c b z e)
    (run : (Check.exprAt d e w).run b = .ok (v,z))
    (skip : BodyExpr.Nested d b e w x b) :
    c.tyAtRec c.unit x.sp = none ∧ c.wantAtRec c.unit x.sp = none := by
  have site : AssignmentSite c.unit b z e x none True := by
    refine ⟨skip.cost,?_⟩
    intro n k h active room
    have held := (skip.keep h active room run).1
    have empty : k.key.value b = none := h.stored
    rw [save,empty] at held
    exact ⟨held,trivial⟩
  obtain ⟨_,ty,clear,_⟩ := sites site
  exact ⟨ty,clear rfl⟩

/-- Apply the expression family's prefix traversal at the checker
depth of the containing binary expression. -/
theorem DefinitionSites.flat {z w x v op l r}
    (sites : DefinitionSites c b z (.mk (.binary op l r) s))
    (run : (Check.exprAt (d+4) (.mk (.binary op l r) s) w).run b = .ok (v,z))
    (kind : (op = .and ∨ op = .or) ∨ BodyExpr.Arithmetic op)
    (pos : BodyExpr.ArithPrefix op x l) :
    c.tyAtRec c.unit x.sp = none ∧ c.wantAtRec c.unit x.sp = none := by
  rcases kind with logic | num
  · exact sites.skipped run (BodyExpr.During.boolean true logic pos)
  · exact sites.skipped run (BodyExpr.During.arithmetic true num pos)

open BodyLayout in
theorem AssignmentSite.wrap {z a w raw x ty fact}
    (run : ValueRun d b e w z)
    (body : (Check.exprBodyAt d e w).run b = .ok (raw,a))
    (site : AssignmentSite c.unit b a e x ty fact) (proper : Operand.Proper e x) :
    AssignmentSite c.unit b z e x ty fact := by
  refine ⟨site.cost,?_⟩
  intro n k h active room
  obtain ⟨held,proof⟩ := site.protect h active room
  exact ⟨run.finish body held (fun _ => proper n room),proof⟩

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
  intro y ty fact child
  apply sites
  obtain ⟨cost,room,proper⟩ := form.enclose (sp := s) (y := y) child.cost
  refine AssignmentSite.wrap ⟨_,.inl run⟩ body ⟨cost,?_⟩ proper
  intro n k h active whole
  exact child.protect h active (room n whole)

section
open BodyLayout BodyLayout.Operand BodyHistory.Slots
local notation "walk" => BodyLimits.Occurrence.visit

/-- Keep each actual operand interval, with the preceding and following
checker states from this run. The parent's own write is outside both. -/
theorem DefinitionSites.pair {z mid raw v w l r a i hint arg}
    (sites : DefinitionSites c b z e)
    (run : (Check.exprAt (d+2) e w).run b = .ok (v,z))
    (body : (Check.exprBodyAt d e w).run b = .ok (raw,mid))
    (shape : Pair l r e) (first : Interval b a l)
    (last : (Check.exprAt i r hint).run a = .ok (arg,mid)) :
    DefinitionSites c b a l ∧ a.record = b.record ∧ DefinitionSites c a mid r := by
  have checked : ValueRun d b e w z := ⟨_,.inl run⟩
  refine ⟨?_,first.progress.record,?_⟩
  · intro x ty fact sub
    have cost : ∀ n, Cost x.sp (walk n (.expr l) >>= fun _ => walk n (.expr r)) 1 :=
      fun n => Cost.seq (sub.cost n) growsVisit
    obtain ⟨whole,proper⟩ := shape.enclose (x := x) cost
    refine sites (AssignmentSite.wrap checked body ⟨whole,?_⟩ proper)
    intro n k h active room
    cases n with
    | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
    | succ n =>
      rw [shape.walks] at room
      obtain ⟨focus,away⟩ := (room.split growsAdd (cost n)).2.split (sub.cost n) growsVisit
      obtain ⟨held,snap⟩ := sub.protect h active focus
      exact ⟨BodyExpr.FoldStep.full last (child.expr (d := n) fun _ => away.none growsVisit) held,snap⟩
  · intro x ty fact sub
    have cost : ∀ n, Cost x.sp (walk n (.expr l) >>= fun _ => walk n (.expr r)) 1 :=
      fun n => Cost.seq growsVisit (sub.cost n)
    obtain ⟨whole,proper⟩ := shape.enclose (x := x) cost
    refine sites (AssignmentSite.wrap checked body ⟨whole,?_⟩ proper)
    intro n k h active room
    cases n with
    | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
    | succ n =>
      rw [shape.walks] at room
      obtain ⟨away,focus⟩ := (room.split growsAdd (cost n)).2.split growsVisit (sub.cost n)
      have pre := first.safe (child.expr (k := k) (d := n) fun _ => away.none growsVisit) h
      exact sub.protect pre (first.progress.record.trans active) focus

/-- A contextual left operand can be checked last. Split the source
occurrence count in syntax order, but carry saved writes in run order. -/
theorem DefinitionSites.reversed {z mid raw v w l r a i left right hint}
    (sites : DefinitionSites c b z e)
    (run : (Check.exprAt (d+2) e w).run b = .ok (v,z))
    (body : (Check.exprBodyAt d e w).run b = .ok (raw,mid))
    (shape : Pair l r e)
    (rhs : (Check.exprAt i r none).run b = .ok (right,a))
    (lhs : (Check.exprAt i l hint).run a = .ok (left,mid)) :
    DefinitionSites c a mid l ∧ a.record = b.record ∧ DefinitionSites c b a r := by
  have first := Operand.interval rhs Index.Good.none
  have checked : ValueRun d b e w z := ⟨_,.inl run⟩
  refine ⟨?_,first.progress.record,?_⟩
  · intro x ty fact sub
    have cost : ∀ n, Cost x.sp (walk n (.expr l) >>= fun _ => walk n (.expr r)) 1 :=
      fun n => Cost.seq (sub.cost n) growsVisit
    obtain ⟨whole,proper⟩ := shape.enclose (x := x) cost
    refine sites (AssignmentSite.wrap checked body ⟨whole,?_⟩ proper)
    intro n k h active room
    cases n with
    | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
    | succ n =>
      rw [shape.walks] at room
      obtain ⟨focus,away⟩ := (room.split growsAdd (cost n)).2.split (sub.cost n) growsVisit
      have pre := first.safe (child.expr (k := k) (d := n) fun _ => away.none growsVisit) h
      exact sub.protect pre (first.progress.record.trans active) focus
  · intro x ty fact sub
    have cost : ∀ n, Cost x.sp (walk n (.expr l) >>= fun _ => walk n (.expr r)) 1 :=
      fun n => Cost.seq growsVisit (sub.cost n)
    obtain ⟨whole,proper⟩ := shape.enclose (x := x) cost
    refine sites (AssignmentSite.wrap checked body ⟨whole,?_⟩ proper)
    intro n k h active room
    cases n with
    | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
    | succ n =>
      rw [shape.walks] at room
      obtain ⟨away,focus⟩ := (room.split growsAdd (cost n)).2.split growsVisit (sub.cost n)
      obtain ⟨held,snap⟩ := sub.protect h active focus
      exact ⟨BodyExpr.FoldStep.full lhs (child.expr (d := n) fun _ => away.none growsVisit) held,snap⟩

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
    obtain ⟨ls,flag,rs⟩ := sites.reversed run body .binary rhs lhs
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
  intro y ty fact child
  obtain ⟨cost,proper,cut⟩ := form.isolate (s := s) (y := y) perm child.cost
  apply sites
  refine AssignmentSite.wrap parent body ⟨cost,?_⟩ proper
  intro j k h active room
  obtain ⟨⟨_,here⟩,away⟩ := cut j room
  have start := itemsSafe pre (away (k := k) rfl).1 h
  obtain ⟨held,snapshot⟩ := child.protect start (flag.trans active) here
  exact ⟨itemsSafe post (away rfl).2 held,snapshot⟩

/-- Pass the constant's recording to a checked tuple component.
The element may itself contain arbitrarily deep operands. -/
theorem DefinitionSites.tuple {xs w z v a t i arg u}
    (sites : DefinitionSites c b z (.mk (.tuple xs) s))
    (run : (Check.exprAt (d+3) (.mk (.tuple xs) s) w).run b = .ok (v,z))
    (pos : Element d b xs (tupleWants xs w) n a e t i)
    (checked : (Check.exprAt d e t).run a = .ok (arg,u)) :
    a.record = b.record ∧ DefinitionSites c a u e := by
  have parent : ValueRun (d+1) b (.mk (.tuple xs) s) w z := ⟨_,.inl run⟩
  obtain ⟨_,_,body,_⟩ := parent.body
  obtain ⟨_,rows,_⟩ := BodyExpr.tupleRun body
  obtain ⟨ls,rs,_,_,_,_,order,pre,post⟩ := splitItems rows pos checked
  exact checkedItem sites parent body .tuple (order ▸ .refl _) pre post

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
