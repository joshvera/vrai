import Pipeline.Surface.Tr.Whole.Records.BodyConstantOrigin
import Pipeline.Surface.Tr.Whole.Records.BodySlotVisit

/-! F0019, #440. A declaration may keep its RHS in the table after
the assignment pass. Only the scheduled checks require disjointness
from those expressions. Each remaining check uses the actual row and
its assignment unit, including model entries and imported givens. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.ConstantRows
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory BodyHistory.Slots BodyLimits.Occurrence

theorem Visits.keep {s t : St} {ks f} (visits : Visits f s ks t)
    {ρ : Bool} {a : FocusAt ρ} (safe : ∀ b key, State (a.home 0) b → Slots.Safe (a.home 0) (f b key))
    (start : State (a.home 0) s) : State (a.home 0) t := by
  induction visits with
  | nil => exact start
  | cons one _ ih => exact ih ((safe _ _ start) start one).1

variable {s t st : St} {ks : List String} {a : Focus}

theorem Visits.keepValues {ρ : Bool} {a : FocusAt ρ} (visits : Visits checkValue s ks t)
    (away : ∀ k ∈ ks, ∀ row x, t.consts.get? k = some row → row.value = some x →
      Good (a.home row.valueUnit) x)
    (start : State (a.home 0) s) : State (a.home 0) t := by
  induction visits with
  | nil => exact start
  | @cons s k u ks t one rest ih =>
    apply ih (fun j mem => away j (.tail _ mem))
    have same := ((valueSafe s k).progress (b := true) one).trans (rest.progress valueSafe)
    have safe : Slots.Safe (a.home 0) (checkValue s k) := by
      unfold checkValue
      rw [Std.HashMap.get!_eq_getElem!,Std.HashMap.getElem!_eq_get!_getElem?,
        ← Std.HashMap.get?_eq_getElem?]
      cases found : s.consts.get? k with
      | none => exact ret trivial
      | some row =>
        dsimp only [Option.get!_some]
        cases eq : row.value with
        | none => exact ret trivial
        | some x =>
          have good := away k (.head _) row x (same.constants.symm ▸ found) eq
          exact Slots.Safe.inUnit (fun _ _ => trivial)
            (seq (Slots.Safe.withBody (Slots.Safe.expr _ _ good)) (fun _ _ => ret trivial))
    exact (safe start one).1

variable {g : Graph} {m : String} {w : History g m st}

/-- Header and assignment checks preserve a type or name site when
each scheduled RHS is disjoint at its own unit. -/
theorem setupAway {ρ : Bool} {a : FocusAt ρ} (p : Phases w)
    (source : State (a.home 0) w.source)
    (away : ∀ name row x, st.consts.get? name = some row → row.value = some x →
      Good (a.home row.valueUnit) x) : State (a.home 0) p.declared := by
  obtain ⟨j,setup,finish,_⟩ := definition p
  obtain ⟨mid,types,values⟩ := passes finish
  rw [recordingStartOfStable (w := w) (resolvedInputStability w)] at source
  have safe : Slots.Safe (a.home 0) headers := by
    unfold headers
    checker_slots
  have typed : State (a.home 0) mid := by
    refine types.keep ?_ (safe source setup).1
    intro b key h
    unfold checkType
    checker_slots
  refine values.keepValues ?_ typed
  intro k _ row x found value
  rw [← (Pass.intervals p).total.constants] at found
  exact away k row x found value

/-- A slot charged to a method is outside every assignment in its
file. For a specialized owner all assignment checks are ordinary. -/
theorem setupSlots (p : Phases w) (inj : BodyLimits.SpanInjective st)
    (spent : a.key.owner = none → 1 ≤ weight a.key.span (sourceFns st a.key.unit))
    (source : State (a.home 0) w.source) : State (a.home 0) p.declared := by
  refine setupAway p source ?_
  intro k row x found value
  obtain ⟨lt,i,mem,src⟩ := assignmentItem p found value
  apply child.expr (d := checkDepth)
  intro live
  have lo := spent live.2.symm
  have unit : row.valueUnit = a.key.unit := live.1
  rw [← unit] at lo
  have full := Nat.le_antisymm (sourceWeight (sp := a.key.span) inj lt) lo
  have paid : Paid (a.home row.valueUnit) (itemSites i) (weight a.key.span (functions i)) := by
    refine Paid.each costItem ?_ _ mem
    intro _
    change Room a.key.span _ (weight a.key.span (sourceFns st row.valueUnit))
    rw [full]
    exact fileRoom inj lt _
  have zero := paid live
  have empty : functions i = [] := by cases src <;> rfl
  rw [empty,weight_nil] at zero
  exact (src.room zero).none growsVisit

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.ConstantRows
