import Pipeline.Surface.Tr.Whole.Records.BodyBoundSettingSource

/-! F0019, #440. Keep the declaring file of every imported spec through model
checks. Direct references can name formulas, so only ordinary checker
visits use the full signature frame. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
open _root_.Surface BodyHistory BodyHistory.Slots
open _root_.Surface.Check (St M)

open BodyExpr.Lexical (Keeps)
open BodyExpr.Registry (Indexed Listed)

namespace Lower

variable {st s t : St} {k : FocusAt true} {key : String} {j u n : Nat}
  {e : Expr} {α : Type} {work : M α}
local notation "Tracks" => Keeps (Context st key k j)

open NamedDispatch.HeaderName

def Imports (st s : St) : Prop :=
  Lookup.SignedGetters s ∧ ∀ name item i, s.specs.get? name = some (item,i) →
    Item.spec item ∈ st.units[i]!.file.items

namespace Imports

local notation "Stable" => Keeps (Imports st)

theorem ordinary (h : ∀ r, Keeps (Lookup.Frame r) work) : Stable work := by
  intro s pre _ t run
  have step := h s (.start pre.1) run
  exact ⟨step.1.2,by rw [step.specs]; exact pre.2⟩

open Lean Elab Tactic in
elab "import_effect" : tactic => do
  BodyExpr.Lexical.preserveProof ((``ordinary).getPrefix)
    (fun g => g.assumption) (← getMainGoal)
  replaceMainGoal []

theorem instGeneric a b c : Stable (Check.instGeneric a b c) :=
  ordinary fun _ => (Lookup.step checkDepth).instGenericAt _ _ _

theorem ensureMono a : Stable (Check.ensureMono a) :=
  ordinary fun _ => (Lookup.step checkDepth).ensureMonoAt _

theorem noteRes a b : Stable (Check.noteRes a b) := by unfold Check.noteRes; import_effect
theorem qualify a : Stable (Check.qualify a) := ordinary fun _ => Lookup.Safe.qualify _
theorem defOf a : Stable (Check.defOf a) := ordinary fun _ => Lookup.Safe.defOf _
theorem showQ a : Stable (Check.showQ a) := ordinary fun _ => Lookup.Safe.showQ _
theorem positional a : Stable (Check.positional a) := ordinary fun _ => Lookup.Safe.positional _
theorem names a b : Stable (Check.names a b) := ordinary fun _ => Lookup.Safe.names _ _
theorem stateFormula a b : Stable (Check.stateFormula a b) :=
  ordinary fun _ => Lookup.Safe.stateFormula _ _
theorem historyPredicate a b : Stable (Check.historyPredicate a b) :=
  ordinary fun _ => Lookup.Safe.historyPredicate _ _
theorem branchingOp a b c : Stable (Check.branchingOp a b c) :=
  ordinary fun _ => Lookup.Safe.branchingOp _ _ _
theorem captures a : Stable (Check.captures a) := ordinary fun _ => Lookup.Safe.captures _
theorem liftFn a b c d e : Stable (Check.liftFn a b c d e) :=
  ordinary fun _ => Lookup.Safe.liftFn _ _ _ _ _
theorem liftAction a b c : Stable (Check.liftAction a b c) :=
  ordinary fun _ => Lookup.Safe.liftAction _ _ _
theorem noStates a b : Stable (Check.noStates a b) := ordinary fun _ => Lookup.Safe.noStates _ _
theorem inUnit {i} (h : Stable work) : Stable (Check.inUnit i work) := by
  unfold Check.inUnit; import_effect
theorem withBody {b} (h : Stable work) : Stable (Check.withBody b work) := by
  unfold Check.withBody; import_effect
theorem enter : Stable Check.enter := ordinary fun _ => Lookup.Safe.enter
theorem leave : Stable Check.leave := ordinary fun _ => Lookup.Safe.leave
theorem scope (h : Stable work) : Stable (Check.scope work) := by unfold Check.scope; import_effect

set_option maxHeartbeats 1600000 in
theorem formulas (n : Nat) :
    (∀ a b c, Stable (Check.fairnessInAt n a b c)) ∧
    (∀ a b c d e, Stable (Check.temporalAt n a b c d e)) ∧
    (∀ a b c, Stable (Check.fairAt n a b c)) := by
  induction n with
  | zero =>
    refine ⟨?_,?_,?_⟩ <;> intros <;>
      first | rw [Check.fairnessInAt.eq_def] | rw [Check.temporalAt.eq_def] | rw [Check.fairAt.eq_def]
    all_goals exact BodyExpr.Lexical.failure
  | succ n ih =>
    obtain ⟨fairness,temporal,fair⟩ := ih
    refine ⟨?_,?_,?_⟩ <;> intros <;>
      first | rw [Check.fairnessInAt.eq_def] | rw [Check.temporalAt.eq_def] | rw [Check.fairAt.eq_def]
    all_goals dsimp -zeta only; import_effect

theorem fairnessIn a b c : Stable (Check.fairnessIn a b c) := (formulas checkDepth).1 a b c
theorem temporal a b c d e : Stable (Check.temporal a b c d e) :=
  (formulas checkDepth).2.1 a b c d e
theorem fair a b c : Stable (Check.fair a b c) := (formulas checkDepth).2.2 a b c

theorem callable a b : Stable (Check.callable a b) := by unfold Check.callable; import_effect
theorem behavior a b c : Stable (Check.behavior a b c) := by unfold Check.behavior; import_effect
theorem reached a : Stable (Check.reached a) := by unfold Check.reached; import_effect
theorem actionsOf a b c d e : Stable (Check.actionsOf a b c d e) := by
  unfold Check.actionsOf; import_effect
theorem predicateSettings a b c d : Stable (BodyRecords.predicateSettings a b c d) := by
  unfold BodyRecords.predicateSettings; import_effect
theorem propertyAt a b c : Stable (BodyRecords.propertyAt a b c) := by
  unfold BodyRecords.propertyAt; import_effect
theorem propertyLoop a b c : Stable (BodyRecords.propertyLoop a b c) := by
  unfold BodyRecords.propertyLoop; import_effect

theorem findSpec a : Stable (Check.findSpec a) := by unfold Check.findSpec; import_effect
theorem specSettings a b : Stable (Check.specSettings a b) := by
  unfold Check.specSettings; import_effect
theorem refinement a b : Stable (Check.refinement a b) := by unfold Check.refinement; import_effect
theorem expectSetting a b c : Stable (Check.expectSetting a b c) :=
  ordinary fun _ => Lookup.Safe.expectSetting _ _ _

end Imports

end Lower

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
