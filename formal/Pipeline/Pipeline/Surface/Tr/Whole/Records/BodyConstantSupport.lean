import Pipeline.Surface.Tr.Whole.Records.BodyConstantSites
import Pipeline.Surface.Tr.Whole.Records.BodyRecordingFrame

/-! F0019, #440. Spend one occurrence on a constant assignment. Type
declarations, settings and other checked expressions in the same file
must then be disjoint, even for two settings in the same model. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.ConstantRows
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory BodyHistory.Slots BodyLimits.Occurrence

variable {g : Graph} {m : String} {st : St} {w : History g m st}
  {p : Phases w} {k : String} {row : Check.ConstDef} {x y : Expr} {i : Item}
  {sp : Span} {a : Focus}

private theorem entries (e : ModelEntry) : Grows sp (entrySites e) := by
  cases e <;> simp only [entrySites,exprSites,typeSites] <;> site_growth

private def givenSites : Given → Collect
  | .type _ t _ => typeSites t
  | .const _ e _ => exprSites e

private theorem givens (e : Given) : Grows sp (givenSites e) := by
  cases e <;> exact growsVisit

private theorem noRoom {f : Collect} (h : Cost sp f 1) : ¬ Room sp f 0 :=
  fun r => Nat.not_succ_le_zero _ (r.bound h)

theorem Assignment.other (src : Assignment x i) (other : Assignment y i)
    (room : Room sp (itemSites i) 1) (cost : Cost sp (exprSites x) 1) (diff : x ≠ y) :
    Room sp (exprSites y) 0 := by
  cases src <;> cases other
  case inline.inline h h' => exact False.elim (diff (Option.some.inj (h.symm.trans h')))
  case model.model h _ _ h' =>
    exact separate (f := entrySites) entries room h (noRoom cost) h' (by intro eq; cases eq; contradiction)
  case imported.imported h _ _ h' =>
    exact separate (f := givenSites) givens room h (noRoom cost) h' (by intro eq; cases eq; contradiction)

theorem Assignment.support (src : Assignment x i)
    (room : Room a.key.span (itemSites i) 1) (cost : Cost a.key.span (exprSites x) 1) :
    Good a i := by
  cases src with
  | inline hit =>
    rw [itemSites,hit] at room
    exact child.ty (d := checkDepth) (fun _ => (room.split growsVisit cost).1.none growsVisit)
  | model hit =>
    intro e mem
    cases e <;> try trivial
    exact child.expr (d := checkDepth) (fun _ =>
      (separate entries room hit (noRoom cost) mem (by intro eq; contradiction)).none growsVisit)
  | imported hit =>
    intro e mem
    cases e <;> try trivial
    exact child.ty (d := checkDepth) (fun _ =>
      (separate givens room hit (noRoom cost) mem (by intro eq; contradiction)).none growsVisit)

def slot (u : Nat) (sp : Span) (t : Option Check.Ty := none) : Address :=
  ⟨u,none,sp,t,none⟩

theorem Visit.initial (v : Visit st p.declared k row x)
    (inj : BodyLimits.SpanInjective st) (assigned : row.value = some x)
    (cost : Cost sp (exprSites x) 1) :
    Rest (slot row.valueUnit sp) (BodyEntry.recordingStart st) := by
  have source := w.input
  rw [recordingStartOfStable (w := w) (resolvedInputStability w)] at source
  obtain ⟨lt,i,mem,src⟩ := v.location assigned
  let a := quiet (slot row.valueUnit sp)
  refine Slots.start (k := a) source rfl ?_
  intro u _ j other
  by_cases same : u = row.valueUnit
  · subst u
    have room := fileRoom inj lt sp
    by_cases eq : i = j
    · subst j
      exact src.support (room.each (fun _ => growsItem) _ mem) cost
    have free := separate (fun _ => growsItem) room mem (fun h => noRoom cost (src.room h)) other eq
    apply Paid.item
    intro _
    change Room sp _ (weight sp (functions j))
    rwa [Nat.eq_zero_of_le_zero (free.bound (costItem j))]
  apply Paid.item
  exact fun live => False.elim (same live.1)

theorem Visit.apart (v : Visit st p.declared k row x)
    (inj : BodyLimits.SpanInjective st) (assigned : row.value = some x)
    (cost : Cost sp (exprSites x) 1) {name : String} {other : Check.ConstDef}
    (found : st.consts.get? name = some other) (value : other.value = some y)
    (unit : other.valueUnit = row.valueUnit) (diff : x ≠ y) :
    Apart sp (exprSites y) := by
  obtain ⟨lt,i,mem,src⟩ := v.location assigned
  obtain ⟨_,j,hit,other⟩ := assignmentItem p found value
  rw [unit] at hit
  have room := fileRoom inj lt sp
  apply Room.none _ growsVisit
  by_cases same : i = j
  · subst j
    exact src.other other (room.each (fun _ => growsItem) _ mem) cost diff
  exact other.room (separate (fun _ => growsItem) room mem
    (fun z => noRoom cost (src.room z)) hit same)

/-- In the assignment schedule, another unit can reuse every offset.
Inside this unit, only a repeat of the very same RHS needs attention. -/
def OutsideValues (st : St) (unit : Nat) (x : Expr) (ks : List String) : Prop :=
  ∀ name ∈ ks, ∀ other, st.consts.get? name = some other →
    other.valueUnit = unit → other.value ≠ some x

theorem Visit.otherValues (v : Visit st p.declared k row x)
    (inj : BodyLimits.SpanInjective st) (assigned : row.value = some x)
    (cost : Cost sp (exprSites x) 1) {s t : St} {ks : List String} {ty : Option Check.Ty}
    (visits : Visits checkValue s ks t) (same : st.consts = t.consts)
    (others : OutsideValues st row.valueUnit x ks)
    (start : Rest (slot row.valueUnit sp ty) s) :
    Rest (slot row.valueUnit sp ty) t := by
  refine visits.keepValues (a := quiet (slot row.valueUnit sp ty)) ?_ start
  intro name mem other y found value
  rw [← same] at found
  apply child.expr (d := checkDepth)
  intro live
  have unit : other.valueUnit = row.valueUnit := live.1
  exact v.apart inj assigned cost found value unit
    (fun eq => others name mem other found unit (eq.symm ▸ value))

/-- A queued instance may overlap the assignment's source. The shared
ordinary frame discharges that case by mode. The direct case spends
the unique source occurrence on the assignment, not the method. -/
theorem Visit.throughJobs {rs : BodyLimits.RequestRoots st}
    (v : Visit st p.declared k row x) (selected : BodyLimits.roots st = .ok rs)
    (assigned : row.value = some x) (cost : Cost sp (exprSites x) 1)
    {ty : Option Check.Ty} (start : Rest (slot row.valueUnit sp ty) p.declared) :
    RecordingFrame.ordinarySlot row.valueUnit sp st = ty := by
  have uniq := Pass.unique (BodyLimits.roots_distinctDeclarations selected)
  have away := (v.sourceRoom (BodyLimits.roots_spanInjective selected) assigned sp).2 cost
  let r := slot row.valueUnit sp ty
  suffices ∀ {b z vs}, Chain b z vs → (∀ j ∈ vs, j ∈ w.visits) → Rest r b → Rest r z from
    (this (sequence p) (fun _ m => m) start).stored
  intro b z vs chain
  induction chain with
  | stop link => exact fun _ input => link r input
  | @next b z j vs link _ ih =>
    intro sub input
    have mem := sub j (.head _)
    have line := lines p uniq mem
    apply ih (fun a h => sub a (.tail _ h))
    apply preserveWhen (w.completed j mem) (link r input) (fun _ _ => .free)
    intro q hit
    apply RecordingFrame.ordinaryBody rfl
    intro _ unit
    apply away
    rw [(line.block _ hit).2.1,← show home j.job = row.valueUnit from unit]
    exact line.source

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.ConstantRows
