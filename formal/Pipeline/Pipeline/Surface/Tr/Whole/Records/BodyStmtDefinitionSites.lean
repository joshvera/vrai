import Pipeline.Surface.Tr.Whole.Records.BodyStmtPaths
import Pipeline.Surface.Tr.Whole.Records.BodyConstantSlot
import Pipeline.Surface.Tr.Whole.Records.BodyRecordWantRun
import Pipeline.Surface.Tr.Whole.Records.BodyCollectionSlots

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

/-- Every protected child of the assignment retains its type slot.
The scanner checks for conflicting conversions separately at each site. -/
def DefinitionSites (c : Cx) (b z : St) (e : SExpr) : Prop :=
  ∀ {x u}, BodyLayout.InsideValue b z e x u →
    TypeWrite.Survives c u x.sp ∧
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
  intro x u child
  refine ⟨(assignment.survives selected assigned child caller state owner unit).2,?_⟩
  intro σ site numeric dst want
  obtain ⟨src,slot,layout⟩ := Option.bind_eq_some_iff.mp numeric
  have read : c.checkTy x.sp = .ok src := by rw [Cx.checkTy,slot]; rfl
  have sources : BodyRecords.ConversionSources c.st := by
    rw [state]; exact BodyRecords.checkedSources h
  have pair : BodyRecords.ConversionPair src dst := by
    apply (sources.pairOrCrossed site read want).resolve_right
    rintro ⟨specific,_⟩
    obtain ⟨job,pos,hit⟩ := Option.bind_eq_some_iff.mp caller.position
    rw [state,owner,unit] at specific
    exact specific (assignment.valueLookup selected assigned
      child.cost (List.mem_of_getElem? pos) hit)
  rw [← BodyExpr.compatibleLayout pair.compatible]
  exact layout

/-- Read the protected root of any assignment subtree. The slot
can contain a more precise type than the checker result. -/
theorem DefinitionSites.root {z v w outer} (sites : DefinitionSites q b z e)
    (run : (Check.exprAt d e w).run b = .ok (v,z)) (active : b.record = true)
    (same : q.toCx = scanCx { c with met := outer }) (site : BodyLimits.site q e.sp = .ok ())
    (layout : lay c.st layDepth v.ty = some σ) :
    ∃ src, c.tyAtRec c.unit e.sp = some src ∧ Check.compatible src v.ty = true ∧
      BodyExpr.NumericRead c e.sp σ ∧
      ∀ dst, c.wantAtRec c.unit e.sp = some dst → lay c.st layDepth dst = some σ := by
  obtain ⟨keep,target⟩ := sites (.here run)
  rw [same] at keep site target
  obtain ⟨src,read,ok,_⟩ := TypeWrite.agreement (c := c) run active keep
  have numeric : BodyExpr.NumericRead c e.sp σ :=
    Option.bind_eq_some_iff.mpr ⟨src,read,(BodyExpr.compatibleLayout ok).trans layout⟩
  exact ⟨src,read,ok,numeric,target site numeric⟩

/-- Unary checks do not record another child after the operand.
Keep the whole descendant interval, including conversions below it. -/
theorem DefinitionSites.unary {z mid raw v w op x}
    (sites : DefinitionSites c b z (.mk (.unary op x) s))
    (run : (Check.exprAt (d+2) (.mk (.unary op x) s) w).run b = .ok (v,z))
    (body : (Check.exprBodyAt d (.mk (.unary op x) s) w).run b = .ok (raw,mid)) :
    DefinitionSites c b mid x := by
  intro y u child
  apply sites
  exact RhsSlots.insideFirst (rest := fun _ => pure ()) run body
    (fun _ => by rw [bind_pure,BodyLimits.Occurrence.visit.eq_def]; rfl)
    (fun _ => BodyHistory.Slots.growsPure) (.refl _) (fun _ => id) child

open BodyLayout Operand in
/-- Keep each actual operand interval, with the preceding and following
checker states from this run. The parent's own write is outside both. -/
theorem DefinitionSites.pair {z mid raw v w l r a}
    (sites : DefinitionSites c b z e)
    (run : (Check.exprAt (d+2) e w).run b = .ok (v,z))
    (body : (Check.exprBodyAt d e w).run b = .ok (raw,mid))
    (shape : Pair l r e) (first : Interval b a l) (last : Interval a mid r) :
    DefinitionSites c b a l ∧ DefinitionSites c a mid r := by
  have checked : ValueRun d b e w z := ⟨_,.inl run⟩
  constructor
  · intro x u child
    obtain ⟨whole,proper⟩ := shape.left child last
    exact sites (wrap checked body whole proper)
  · intro x u child
    obtain ⟨whole,proper⟩ := shape.right first child
    exact sites (wrap checked body whole proper)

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
  have flag := (itemsProgress pre).record
  refine ⟨flag,?_⟩
  intro y m child
  have perm : xs.Perm (ls ++ e :: rs) := order ▸ .refl _
  have form : Operand.Elements (.tuple xs) xs := .tuple
  obtain ⟨cost,proper,cut⟩ := form.isolate (s := s) (y := y) perm child.cost
  apply sites
  refine Operand.wrap parent body ⟨child.later.trans (itemsProgress post).during,cost,?_⟩ proper
  intro mode j k h active room
  obtain ⟨⟨_,here⟩,away⟩ := cut j room
  have start := itemsSafe pre (away (k := k) rfl).1 h
  obtain ⟨held,snapshot⟩ := child.protect start (flag.trans active) here
  exact ⟨itemsSafe post (away rfl).2 held,snapshot⟩

end

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Paths
