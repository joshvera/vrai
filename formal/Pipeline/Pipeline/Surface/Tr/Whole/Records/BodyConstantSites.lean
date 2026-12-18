import Pipeline.Surface.Tr.Whole.Records.BodyConstantOrigin
import Pipeline.Surface.Tr.Whole.Records.BodyResolutionOrigin
import Pipeline.Surface.Tr.Whole.Records.BodyTailSlot

/-! F0019, #440. The checker assigns a constant outside the caller's
specialization. Recover that mode and its resolution interval directly
from the declaration prefix, assignment and suffix. This snapshot precedes
callable checking and the final model pass. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
open _root_.Surface

variable {g : Graph} {m : String} {st : Check.St} {w : History g m st}

/-- Before the first body visit, even a lazily instantiated header
checks its types in declaration scope. Reserve any future owner. -/
theorem declarationSlots (p : Phases w) (key : String) (u : Nat) (sp : Span) :
    Rest {reserve key with unit := u, span := sp} p.declared := by
  let r : Address := {reserve key with unit := u, span := sp}
  refine BodyLayout.ConstantRows.setupAway (a := quiet r) p ?_ ?_
  · rw [recordingStartOfStable (w := w) (resolvedInputStability w)]
    refine ⟨Tables.inactive _ (fun _ h => nomatch h.2),rfl,?_,.plain rfl,?_⟩
    · exact ⟨by simp [BodyEntry.recordingStart]; rfl,by simp [BodyEntry.recordingStart]⟩
    · intro name h watch _
      cases watch <;> simp [Watch.empty,BodyEntry.recordingStart]
  · intro _ _ _ _ _
    exact Or.inr fun h => nomatch h.2

/-- Either a checked block has this key, or no visit could have
written a specialization under it. The second case includes bounds
checked outside any callable, without assuming their key is empty. -/
theorem ownerCases (p : Phases w) (key : String) (u : Nat) (sp : Span) :
    (∃ j ∈ w.visits, ∃ q, blockAt j = some q ∧ key = q.key) ∨
    (st.monoTy.get? (key,u,sp.lo,sp.hi) = none ∧ Vacant (some (key,none)) st) := by
  by_cases outside : ∃ j ∈ w.visits, ∃ q, blockAt j = some q ∧ key = q.key
  · exact .inl outside
  have post := (sequence p).vacantAt (key := key) (u := u) (pos := sp)
    (fun j mem => ⟨w.completed j mem,fun q hit live =>
      outside ⟨j,mem,q,hit,(forcedKey live).symm⟩⟩) (declarationSlots p key u sp)
  exact .inr ⟨post.stored.1,post.vacant⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.ConstantRows
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory BodyHistory.Slots

variable {g : Graph} {m : String} {st : St} {w : History g m st}
  {p : Phases w} {k : String} {row : Check.ConstDef} {x : Expr}

def reservedSlot (owner : String) (unit : Nat) (sp : Span) : Address :=
  { reserve owner with unit, span := sp }

theorem Visit.prefixMode (v : Visit st p.declared k row x)
    (inj : BodyLimits.SpanInjective st) (owner : String) :
    Rest (reservedSlot owner row.valueUnit x.sp) v.before := by
  let a := quiet (reservedSlot owner row.valueUnit x.sp)
  have initial : State (a.home 0) (BodyEntry.recordingStart st) := by
    rw [← recordingStartOfStable (w := w) (resolvedInputStability w)]
    apply startAt w.input rfl
    · rw [recordingStartOfStable (w := w) (resolvedInputStability w)]
      exact inj
    · intro bad; contradiction
  have safe : Slots.Safe (a.home 0) headers := by
    unfold headers
    checker_slots
  have first := (safe initial v.setup).1
  have second : State (a.home 0) v.middle := by
    refine v.types.keep ?_ first
    intro b key h
    unfold checkType
    checker_slots
  refine v.prefixChecks.keepValues (a := a) ?_ second
  intro _ _ _ _ _ _
  exact .inr fun live => by
    have bad : (none : Option String) = some owner := live.2
    contradiction

theorem Visit.active (v : Visit st p.declared k row x) : v.after.record = true := by
  have flags := (Pass.setupRun p.setup).2.1
  rw [recordingStartOfStable (w := w) (resolvedInputStability w)] at flags
  exact (v.suffixChecks.progress valueSafe).record.symm.trans (congrArg Prod.fst flags)

theorem Visit.ordinary (v : Visit st p.declared k row x)
    (inj : BodyLimits.SpanInjective st) (owner : String) :
    State (quiet (reservedSlot owner row.valueUnit x.sp) row.valueUnit) v.after := by
  let a := quiet (reservedSlot owner row.valueUnit x.sp) row.valueUnit
  have prior := (v.prefixMode inj owner).atUnit row.valueUnit
  have start : State a (entering v.before row) :=
    prior.keep rfl rfl rfl rfl rfl rfl rfl rfl prior.calls rfl prior.stored rfl rfl
  have good : Good a x := .inr fun live => by
    have bad : (none : Option String) = some owner := live.2
    contradiction
  exact (Slots.Safe.expr _ _ good start v.run).1

/-- A committed assignment cannot have a placeholder for its value. -/
theorem Visit.nonhole (v : Visit st p.declared k row x) : x.k ≠ .hole := by
  intro bad
  obtain ⟨i,_,_,_,trace⟩ := BodyExpr.traceExpr v.run
  have run := trace.body
  cases i with
  | zero => rw [Check.exprBodyAt] at run; contradiction
  | succ i => rw [Check.exprBodyAt.eq_def] at run; dsimp only at run; rw [bad] at run; contradiction

/-- The assignment's source item spends the occurrence budget before
any ordinary callable can charge this span. -/
theorem Visit.noDirectBody (v : Visit st p.declared k row x)
    (inj : BodyLimits.SpanInjective st) (assigned : row.value = some x)
    {sp : Span} (cost : ∀ n, Cost sp (BodyLimits.Occurrence.visit n (.expr x)) 1) :
    weight sp (sourceFns st row.valueUnit) = 0 := by
  apply List.sum_eq_zero_iff_forall_eq_nat.mpr
  intro n member
  obtain ⟨f,hit,rfl⟩ := List.mem_map.mp member
  have away := (v.sourceRoom inj assigned sp).2 (cost checkDepth) f hit
  rw [point,ite_eq_right (fun h => h.2 away)]

/-- No later direct check or queue drain spends an ordinary slot at
this span. A generated body records under its own instance key. -/
theorem Visit.noOrdinaryCharge (v : Visit st p.declared k row x)
    (inj : BodyLimits.SpanInjective st) (assigned : row.value = some x)
    {sp : Span} (cost : ∀ n, Cost sp (BodyLimits.Occurrence.visit n (.expr x)) 1)
    (key : String) :
    Target.total ⟨row.valueUnit,key,sp,false⟩ w.visits = 0 := by
  have bound := lighter (sp := sp) (fromFile st row.valueUnit)
  rw [v.noDirectBody inj assigned cost] at bound
  rw [p.visits,List.append_assoc,Target.add,directTotal p,queueTotal p]
  simp [Nat.eq_zero_of_le_zero bound]

/-- For a caller outside the instance queue, including a synthetic
law copy, looking up a constant expression in the final state can only
select the ordinary type table. The span can be below the value root. -/
theorem Visit.directLookup {rs : BodyLimits.RequestRoots st} (v : Visit st p.declared k row x)
    (selected : BodyLimits.roots st = .ok rs) (assigned : row.value = some x)
    {sp : Span} (cost : ∀ n, Cost sp (BodyLimits.Occurrence.visit n (.expr x)) 1)
    (key : String) (direct : key ∉ st.callableOrder) :
    st.monoTy.get? (key,row.valueUnit,sp.lo,sp.hi) = none := by
  have inj := BodyLimits.roots_spanInjective selected
  have uniq := Pass.unique (BodyLimits.roots_distinctDeclarations selected)
  let a : Address := ⟨row.valueUnit,some key,sp,none,none⟩
  have start : Rest a w.source := by
    apply startAt (k := quiet a) w.input rfl
    · rw [recordingStartOfStable (w := w) (resolvedInputStability w)]
      exact inj
    · intro bad; contradiction
  have ready := setupSlots (a := quiet a) p inj (by simp [a,quiet]) start
  have tracks : Tracks ⟨row.valueUnit,key,sp,false⟩ st a :=
    ⟨rfl,rfl,.inr rfl,fun _ => rfl,rfl,by simp [direct]⟩
  have kept := (sequence p).run tracks (fun j h => ⟨lines p uniq h,w.completed j h⟩)
    (v.noOrdinaryCharge inj assigned cost key) ready
  exact kept.stored.1

/-- A queue entry can only shadow the constant at the same unit and
span. The charge for this owner selects its unique committed visit. -/
theorem instanceLookup {rs : BodyLimits.RequestRoots st} {j q} (p : Phases w)
    (selected : BodyLimits.roots st = .ok rs) (mem : j ∈ w.visits)
    (hit : blockAt j = some q) (gen : Slots.generated j.job = true)
    {unit : Nat} {sp : Span} (away : home j.job = unit → Apart sp (bodySites q.item)) :
    st.monoTy.get? (q.key,unit,sp.lo,sp.hi) = none := by
  have inj := BodyLimits.roots_spanInjective selected
  have uniq := Pass.unique (BodyLimits.roots_distinctDeclarations selected)
  have line := lines p uniq mem
  have eq := (line.block _ hit).1
  let a : Address := ⟨unit,some q.key,sp,none,none⟩
  let target : Target := ⟨unit,q.key,sp,true⟩
  have tracks : Tracks target st a := by
    refine ⟨rfl,rfl,.inr rfl,fun _ => rfl,rfl,?_⟩
    change true = true ↔ q.key ∈ st.callableOrder
    rw [eq,← line.category,gen]
  have one : target.charge j.job = 1 := by
    unfold target
    rw [eq]
    unfold keyOf
    cases e : j.job <;> rw [e] at gen <;> first | contradiction | simp [Target.charge,label]
  suffices a.stored st ∧ True from this.1.1
  apply through p inj uniq mem one tracks tracks rfl (fun bad => by contradiction)
  intro input
  refine ⟨preserveWhen (w.completed _ mem) input (fun _ _ => .free) ?_,trivial⟩
  intro other body
  cases Option.some.inj (hit.symm.trans body)
  left
  intro live
  refine ⟨checkDepth - 1,away ?_⟩
  rw [← modeUnit j.job q.key]
  exact live.1

/-- In the assignment unit, a committed body cannot use a resolution
key already spent in the constant. This covers both queue drains,
including specializations with a formula-shaped return type. -/
theorem Visit.resolutionApart {rs : BodyLimits.RequestRoots st} {j q}
    (v : Visit st p.declared k row x)
    (selected : BodyLimits.roots st = .ok rs) (assigned : row.value = some x)
    {sp : Span} (cost : ByRole.Cost sp (BodyLimits.Occurrence.exprSites x) 1 .resolution)
    (mem : j ∈ w.visits) (hit : blockAt j = some q) (same : home j.job = row.valueUnit) :
    ByRole.Apart sp (bodySites q.item) .resolution := by
  have line := lines p (Pass.unique (BodyLimits.roots_distinctDeclarations selected)) mem
  have src := line.source
  rw [same,← (line.block _ hit).2.1] at src
  exact (v.sourceRoomAt (BodyLimits.roots_spanInjective selected) assigned sp .resolution).2
    cost q.item src

/-- Any shadow of an assignment name would have to be introduced by
the selected block itself. At the assignment unit the source walk of
that exact block has no resolution occurrence left at this span. -/
theorem Visit.shadowOrigin {rs : BodyLimits.RequestRoots st} {j q}
    (v : Visit st p.declared k row x)
    (selected : BodyLimits.roots st = .ok rs) (assigned : row.value = some x)
    {sp : Span} (cost : ByRole.Cost sp (BodyLimits.Occurrence.exprSites x) 1 .resolution)
    (mem : j ∈ w.visits) (hit : blockAt j = some q)
    (shadow : st.monoRes.get? (q.key,row.valueUnit,sp.lo,sp.hi) ≠ none) :
    ResolutionWrite j q (row.valueUnit,sp.lo,sp.hi) ∧
      (q.start.cur = row.valueUnit → ByRole.Apart sp (bodySites q.item) .resolution) := by
  have write := resolutionAt p (BodyLimits.roots_spanInjective selected)
    (Pass.unique (BodyLimits.roots_distinctDeclarations selected)) mem hit shadow
  refine ⟨write,fun same => v.resolutionApart selected assigned cost mem hit ?_⟩
  exact ((congrArg Mode.cur write.mode).trans (modeUnit _ _)).symm.trans same

/-- A specialized caller cannot shadow a resolution in the constant
assignment. The resolution role is independent of expression spans. -/
theorem Visit.resolutionAbsent {rs : BodyLimits.RequestRoots st} {j q}
    (v : Visit st p.declared k row x)
    (selected : BodyLimits.roots st = .ok rs) (assigned : row.value = some x)
    {sp : Span} (cost : ByRole.Cost sp (BodyLimits.Occurrence.exprSites x) 1 .resolution)
    (mem : j ∈ w.visits) (hit : blockAt j = some q) :
    st.monoRes.get? (q.key,row.valueUnit,sp.lo,sp.hi) = none := by
  apply Classical.byContradiction
  intro shadow
  obtain ⟨write,apart⟩ := v.shadowOrigin selected assigned cost mem hit shadow
  obtain ⟨unit,used⟩ := write.occurrence (sp := sp)
  exact used (apart unit)

/-- The assignment is checked without a callable owner, but translation
retains the caller key. Even a generated caller cannot supply a competing
pattern at a span paid for by the assignment. -/
theorem Visit.patternAbsent {rs : BodyLimits.RequestRoots st} {j q}
    (v : Visit st p.declared k row x)
    (selected : BodyLimits.roots st = .ok rs) (assigned : row.value = some x)
    {sp : Span} (cost : ByRole.Cost sp (BodyLimits.Occurrence.exprSites x) 1 .pattern)
    (mem : j ∈ w.visits) (hit : blockAt j = some q) :
    st.monoPat.get? (q.key,row.valueUnit,sp.lo,sp.hi) = none := by
  apply Classical.byContradiction
  intro shadow
  have inj := BodyLimits.roots_spanInjective selected
  have uniq := Pass.unique (BodyLimits.roots_distinctDeclarations selected)
  have write := observationAt (point := .pattern (row.valueUnit,sp.lo,sp.hi))
    p inj uniq mem hit shadow
  obtain ⟨unit,used⟩ := write.pattern (sp := sp)
  have line := lines p uniq mem
  have same := ((congrArg Mode.cur write.mode).trans (modeUnit _ _)).symm.trans unit
  have src := line.source
  rw [same,← (line.block _ hit).2.1] at src
  exact used ((v.sourceRoomAt inj assigned sp .pattern).2 cost q.item src)

/-- A value lookup under any committed caller falls back to the
ordinary type table, including generated methods and law copies. -/
theorem Visit.valueLookup {rs : BodyLimits.RequestRoots st} {j q}
    (v : Visit st p.declared k row x)
    (selected : BodyLimits.roots st = .ok rs) (assigned : row.value = some x)
    {sp : Span} (cost : ∀ n, Cost sp (BodyLimits.Occurrence.visit n (.expr x)) 1)
    (mem : j ∈ w.visits) (hit : blockAt j = some q) :
    st.monoTy.get? (q.key,row.valueUnit,sp.lo,sp.hi) = none := by
  have line := lines p (Pass.unique (BodyLimits.roots_distinctDeclarations selected)) mem
  obtain ⟨name,eq,_⟩ := line.block _ hit
  cases gen : Slots.generated j.job with
  | false =>
    apply v.directLookup selected assigned cost
    rw [name,← line.category,gen]
    decide
  | true =>
    apply instanceLookup p selected mem hit gen
    intro same
    have src := line.source
    rw [same,← eq] at src
    exact (v.sourceRoom (BodyLimits.roots_spanInjective selected) assigned sp).2
      (cost checkDepth) q.item src

/-- The final scanner reads the ordinary slot at the assignment unit
for every nested expression, even inside a specialized caller. -/
theorem Visit.finalLookup {rs : BodyLimits.RequestRoots st}
    (v : Visit st p.declared k row x)
    (selected : BodyLimits.roots st = .ok rs) (assigned : row.value = some x)
    {c : Cx} (state : c.st = st)
    {sp : Span} (cost : ∀ n, Cost sp (BodyLimits.Occurrence.visit n (.expr x)) 1) :
    c.tyAtRec row.valueUnit sp = st.tyAt.get? (row.valueUnit,sp.lo,sp.hi) := by
  have empty : st.monoTy.get? (c.key,row.valueUnit,sp.lo,sp.hi) = none := by
    rcases ownerCases p c.key row.valueUnit sp with ⟨_,mem,_,hit,key⟩ | ⟨empty,_⟩
    · rw [key]; exact v.valueLookup selected assigned cost mem hit
    exact empty
  rw [Cx.tyAtRec,state,empty]
  rfl

open BodyLimits (ScanCx)

/-- The immediate snapshot uses the scanner's owner, even when the
caller is a specialization. No specialized table is populated yet. -/
theorem Visit.saved (v : Visit st p.declared k row x)
    (inj : BodyLimits.SpanInjective st) (c : ScanCx) :
    Saved {c with st := v.after, unit := row.valueUnit} v.after x.sp := by
  have h := v.ordinary inj c.key
  have off : (v.after.inMono || v.after.synthetic) = false := by
    rw [h.instance_,h.synthetic]; rfl
  have miss : v.after.monoTy.get? (c.key,row.valueUnit,x.sp.lo,x.sp.hi) = none := h.stored.1
  have unit : v.after.cur = row.valueUnit := h.cur
  refine ⟨v.active,⟨fun on => by rw [off] at on; contradiction,?_⟩,
    (fun _ site _ => h.vacant.owner site),fun _ => .inl h.within⟩
  simp only [Cx.tyAtRec,BodyStmt.TypeWrite.slot,off,miss,unit,Bool.false_eq_true,↓reduceIte]
  rfl

/-- This is the actual post-expectedV slot. Literal narrowing can
change its type, so use compatibility with the checked result. -/
theorem Visit.typed (v : Visit st p.declared k row x)
    (inj : BodyLimits.SpanInjective st) (c : ScanCx) :
    ∃ t, BodyLimits.typed {c.toCx with st := v.after, unit := row.valueUnit} x.sp = some t ∧
      Check.compatible t v.result.ty = true := by
  have flag := ((Pass.step checkDepth).exprAt _ _).progress (b := true) v.run
  obtain ⟨t,hit,ok,_⟩ := BodyStmt.TypeWrite.agreement v.run (flag.record.symm.trans v.active)
    (v.saved inj c).stable
  exact ⟨t,hit,ok⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.ConstantRows
