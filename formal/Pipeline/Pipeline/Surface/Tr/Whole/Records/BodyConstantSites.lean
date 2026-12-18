import Pipeline.Surface.Tr.Whole.Records.BodyConstantVisits
import Pipeline.Surface.Tr.Whole.Records.BodyTailSlot

/-! F0019, #440. The checker assigns a constant outside the caller's
specialization. Recover that mode and its resolution interval directly
from the declaration prefix, assignment and suffix. This snapshot precedes
callable checking and the final model pass. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.ConstantRows
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory BodyHistory.Slots

variable {g : Graph} {m : String} {st : St} {w : History g m st}
  {p : Phases w} {k : String} {row : Check.ConstDef} {x : Expr}

theorem Visits.keep {s t : St} {ks f} (visits : Visits f s ks t)
    {a : Focus} (safe : ∀ b key, State (a.home 0) b → Slots.Safe (a.home 0) (f b key))
    (start : State (a.home 0) s) : State (a.home 0) t := by
  induction visits with
  | nil => exact start
  | cons one _ ih => exact ih ((safe _ _ start) start one).1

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
  refine v.prefixChecks.keep (a := a) ?_ second
  intro b key h
  unfold checkValue
  checker_slots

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

/-- If an ordinary callable could consume a constant site, the file's
single occurrence budget would leave no room for the assigned value in
the declaration table. The argument works for any nested expression. -/
theorem Visit.noDirectBody (v : Visit st p.declared k row x)
    (inj : BodyLimits.SpanInjective st) (assigned : row.value = some x)
    {sp : Span} (cost : ∀ n, Cost sp (BodyLimits.Occurrence.visit n (.expr x)) 1) :
    weight sp (sourceFns st row.valueUnit) = 0 := by
  apply Classical.byContradiction
  intro spent
  let a : Address := ⟨row.valueUnit,none,sp,none,none⟩
  have start : Rest a w.source := by
    apply startAt (k := quiet a) w.input rfl
    · rw [recordingStartOfStable (w := w) (resolvedInputStability w)]
      exact inj
    · intro _
      rw [recordingStartOfStable (w := w) (resolvedInputStability w)]
      exact Nat.one_le_iff_ne_zero.mpr spent
  have setup := ((Slots.Safe.declarations (quiet a)) start p.setup).1
  have found : p.declared.consts.get? k = some row := by
    rw [(v.suffixChecks.progress valueSafe).constants]
    exact ((congrArg (·.get? k) (((Pass.step checkDepth).exprAt _ _).progress
      (b := true) v.run).constants)).trans v.lookup
  have good : Good (quiet a row.valueUnit) x := (setup.consts k row found).2 x assigned
  obtain ⟨n,l,r,hit,equal⟩ := (good.resolve_left v.nonhole) ⟨rfl,rfl⟩
  have used := cost (n+1) l r hit
  change r.count (pin sp) = l.count (pin sp) at equal
  omega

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
  have ready := ((Slots.Safe.declarations (quiet a)) start p.setup).1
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

/-- For a value method in the same file the assignment has already
spent the occurrence budget. A method in another file cannot write
this unit at all. Only same-unit formula headers need separate care. -/
theorem Visit.valueLookup {rs : BodyLimits.RequestRoots st} {j q}
    (v : Visit st p.declared k row x)
    (selected : BodyLimits.roots st = .ok rs) (assigned : row.value = some x)
    {sp : Span} (cost : ∀ n, Cost sp (BodyLimits.Occurrence.visit n (.expr x)) 1)
    (mem : j ∈ w.visits) (hit : blockAt j = some q)
    (regular : home j.job = row.valueUnit → Slots.generated j.job = true → Pass.formulaClass q.item = none) :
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
    have ordinary := regular same gen
    have src := line.source
    rw [same,← eq] at src
    have bound := point_le (sp := sp) src
    rw [v.noDirectBody (BodyLimits.roots_spanInjective selected) assigned cost] at bound
    apply Classical.byContradiction
    intro bad
    rw [point,ite_eq_left ⟨ordinary,bad⟩] at bound
    contradiction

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
    fun _ site _ => h.vacant c.key rfl site⟩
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
