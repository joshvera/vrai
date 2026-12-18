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

section
variable {ρ : Role}
private theorem entries (e : ModelEntry) : ByRole.Grows sp (entrySites e) ρ := by
  cases e <;> simp only [entrySites,exprSites,typeSites] <;> grow_keys

private def givenSites : Given → Collect
  | .type _ t _ => typeSites t
  | .const _ e _ => exprSites e

private theorem givens (e : Given) : ByRole.Grows sp (givenSites e) ρ := by
  cases e <;> exact ByRole.growsVisit

private theorem noRoom {f : Collect} (h : ByRole.Cost sp f 1 ρ) : ¬ ByRole.Room sp f 0 ρ :=
  fun r => Nat.not_succ_le_zero _ (r.bound h)

theorem Assignment.otherAt {pre name : String} (src : Assignment pre x i k)
    (other : Assignment pre y i name)
    (room : ByRole.Room sp (itemSites i) 1 ρ) (cost : ByRole.Cost sp (exprSites x) 1 ρ) (diff : k ≠ name) :
    ByRole.Room sp (exprSites y) 0 ρ := by
  cases src <;> cases other
  case inline.inline => contradiction
  case model.model h _ _ h' =>
    exact separateAt (f := entrySites) entries room h (noRoom cost) h' (by intro eq; cases eq; contradiction)
  case imported.imported h _ _ h' =>
    exact separateAt (f := givenSites) givens room h (noRoom cost) h' (by intro eq; cases eq; contradiction)

theorem Assignment.other {pre name : String} (src : Assignment pre x i k)
    (other : Assignment pre y i name)
    (room : Room sp (itemSites i) 1) (cost : Cost sp (exprSites x) 1) (diff : k ≠ name) :
    Room sp (exprSites y) 0 :=
  src.otherAt (ρ := .expression) other room cost diff

theorem Assignment.supportAt {names : Bool} {a : FocusAt names} {pre : String} (src : Assignment pre x i k)
    (room : ByRole.Room a.key.span (itemSites i) 1 (role names)) (cost : ByRole.Cost a.key.span (exprSites x) 1 (role names)) :
    Good a i := by
  cases src with
  | inline hit =>
    rw [itemSites,hit] at room
    exact child.ty (d := checkDepth) (fun _ => (room.split ByRole.growsVisit cost).1.none ByRole.growsVisit)
  | model hit =>
    intro e mem
    cases e <;> try trivial
    exact child.expr (d := checkDepth) (fun _ =>
      (separateAt entries room hit (noRoom cost) mem (by intro eq; contradiction)).none ByRole.growsVisit)
  | imported hit =>
    intro e mem
    cases e <;> try trivial
    exact child.ty (d := checkDepth) (fun _ =>
      (separateAt givens room hit (noRoom cost) mem (by intro eq; contradiction)).none ByRole.growsVisit)

theorem Assignment.support {pre : String} (src : Assignment pre x i k)
    (room : Room a.key.span (itemSites i) 1) (cost : Cost a.key.span (exprSites x) 1) :
    Good a i :=
  src.supportAt (a := a) room cost

end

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
    have free := separate (fun _ => growsItem) room mem (fun h => noRoom (ρ := .expression) cost (src.room h)) other eq
    apply Paid.item
    intro _
    change Room sp _ (weight sp (functions j))
    rwa [Nat.eq_zero_of_le_zero (free.bound (costItem j))]
  apply Paid.item
  exact fun live => False.elim (same live.1)

theorem Visit.apartAt {ρ : Role} (v : Visit st p.declared k row x)
    (inj : BodyLimits.SpanInjective st) (assigned : row.value = some x)
    (cost : ByRole.Cost sp (exprSites x) 1 ρ) {name : String} {other : Check.ConstDef}
    (found : st.consts.get? name = some other) (value : other.value = some y)
    (unit : other.valueUnit = row.valueUnit) (diff : k ≠ name) :
    ByRole.Apart sp (exprSites y) ρ := by
  obtain ⟨lt,i,mem,src⟩ := v.location assigned
  obtain ⟨_,j,hit,other⟩ := assignmentItem p found value
  rw [unit] at hit other
  have room := ByRole.fileRoom (role := ρ) inj lt sp
  apply ByRole.Room.none _ ByRole.growsVisit
  by_cases same : i = j
  · subst j
    exact src.otherAt other (room.each (fun _ => ByRole.growsItem) _ mem) cost diff
  exact other.roomAt (separateAt (fun _ => ByRole.growsItem) room mem
    (fun z => noRoom cost (src.roomAt z)) hit same)

theorem Visit.apart (v : Visit st p.declared k row x)
    (inj : BodyLimits.SpanInjective st) (assigned : row.value = some x)
    (cost : Cost sp (exprSites x) 1) {name : String} {other : Check.ConstDef}
    (found : st.consts.get? name = some other) (value : other.value = some y)
    (unit : other.valueUnit = row.valueUnit) (diff : k ≠ name) :
    Apart sp (exprSites y) :=
  v.apartAt (ρ := .expression) inj assigned cost found value unit diff

/-- Even an interior expression identifies the key of the assignment
that contains it. Spans are compared in the supplying unit. -/
theorem Visit.sourceKey (v : Visit st p.declared k row x)
    (inj : BodyLimits.SpanInjective st) (assigned : row.value = some x)
    (cost : Cost sp (exprSites x) 1) {name : String} {other : Check.ConstDef}
    (found : st.consts.get? name = some other) (value : other.value = some y)
    (unit : other.valueUnit = row.valueUnit) (also : Cost sp (exprSites y) 1) :
    k = name := by
  by_cases diff : k = name
  · exact diff
  obtain ⟨a,b,run,same⟩ := v.apart inj assigned cost found value unit diff
  have := also a b run
  omega

theorem Visit.otherValues (v : Visit st p.declared k row x)
    (inj : BodyLimits.SpanInjective st) (assigned : row.value = some x)
    (cost : Cost sp (exprSites x) 1) {s t : St} {ks : List String} {ty : Option Check.Ty}
    (visits : Visits checkValue s ks t) (same : st.consts = t.consts)
    (others : k ∉ ks)
    (start : Rest (slot row.valueUnit sp ty) s) :
    Rest (slot row.valueUnit sp ty) t := by
  refine visits.keepValues (a := quiet (slot row.valueUnit sp ty)) ?_ start
  intro name mem other y found value
  rw [← same] at found
  apply child.expr (d := checkDepth)
  intro live
  have unit : other.valueUnit = row.valueUnit := live.1
  exact v.apart inj assigned cost found value unit
    (fun eq => others (eq.symm ▸ mem))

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
