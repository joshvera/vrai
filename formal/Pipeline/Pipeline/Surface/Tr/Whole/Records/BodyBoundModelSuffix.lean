import Pipeline.Surface.Tr.Whole.Records.BodyBoundRefinement

/-! F0019, #440. Finish model settings in checker order. Model properties run
before spec fairness, refinements and the final expectation. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
open _root_.Surface BodyHistory BodyHistory.Slots
open _root_.Surface.Check (St M)

open BodyExpr.Lexical (Keeps)
open BodyExpr.Registry (Indexed Listed)

namespace Lower

variable {st s t : St} {w : Watch} {j u n : Nat}
  {e : Expr} {α : Type} {work : M α}
local notation "Tracks" => Keeps (Context st w j)

local notation "Both" => Keeps (fun s => Context st w j s ∧ Imports st s)

variable {settings : Slots.Entries} {choice : BodyRecords.SpecChoice}

theorem Rule.expectSetting a b c : Tracks (Check.expectSetting a b c) := by
  unfold Check.expectSetting
  formula_frame

theorem finish (specs : SpecSources st w) (rs ty info) (settings : Slots.Entries) (noSt) :
    Both (do
      let out ← BodyRecords.refinementLoop rs ty info
      if let some v := settings.lookup "expect" then
        let x ← Check.expectSetting v out noSt
        modify fun s => { s with expect := x }
      pure out) := by
  apply BodyExpr.Lexical.seq (refinements specs rs ty info)
  intro out
  split
  · apply BodyExpr.Lexical.seq (both (Rule.expectSetting _ _ _) (Imports.expectSetting _ _ _))
    intro x
    apply BodyExpr.Lexical.seq
    · intro s h _ t write
      cases write
      refine ⟨⟨?_,h.1.index,h.1.bodies⟩,h.2⟩
      cases w with
      | bound key k => exact Frame.move h.1.frame rfl rfl rfl rfl rfl rfl rfl rfl
      | reference u sp => exact h.1.frame
    exact fun _ => BodyExpr.Lexical.ret
  exact BodyExpr.Lexical.ret

theorem modelFair (src : Settings w j settings) (ty) :
    Both (forIn ((settings.lookup "fairness").map Check.listOf |>.getD [])
      PUnit.unit fun e _ => do
        Check.withBody (Check.freshBody .formula) (Check.fairnessIn e ty 0)
        pure (.yield PUnit.unit)) := by
  apply BodyExpr.Registry.members
  intro a mem _
  apply BodyExpr.Lexical.seq
  · exact both (Rule.withBody (fairness st w _ (src.fairnessItem mem) ty 0))
      (Imports.withBody (Imports.fairnessIn _ _ _))
  exact fun _ => BodyExpr.Lexical.ret

theorem checks (src : Settings w j settings) (specs : SpecSources st w)
    (selected : Selected st choice) (rs ty noSt info) :
    Both (BodyRecords.modelSuffix settings choice rs ty noSt info) := by
  unfold BodyRecords.modelSuffix
  dsimp only
  split
  case' h_1 v found =>
    apply BodyExpr.Lexical.seq (both (properties (src.lookup found) ty info)
      (Imports.propertyLoop _ _ _))
    intro next
  all_goals
    split
    · rename_i ss unit item
      have values := selected.2.interior (specs unit item selected.1)
      apply BodyExpr.Lexical.seq
      · apply both (Rule.inUnit (fairnessList values ty))
        import_effect
      exact fun _ => finish specs rs ty _ settings noSt
    · apply BodyExpr.Lexical.seq (modelFair src ty)
      exact fun _ => finish specs rs ty _ settings noSt

theorem Rule.pushType a : Tracks (Check.pushType a) :=
  Rule.leaf (fun _ _ => by unfold Check.pushType; bound_leaf)
    (BodyExpr.Registry.Safe.pushType _) (Pass.Safe.pushType _)
    (fun _ => NamedDispatch.HeaderName.Lookup.Safe.pushType _)

theorem Rule.noStates a b : Tracks (Check.noStates a b) := by
  unfold Check.noStates
  formula_frame

theorem behavior (src : Settings w j settings) (specs : SpecSources st w)
    (selected : Selected st choice) {rs : List Refinement} {name : Ident} {noSt : Bool}
    {next : String × String × Check.Ty → M α} (after : ∀ x, Both (next x)) :
    Both (match choice with
      | some (ss,unit,item) => Check.inUnit unit (Check.behavior ss "spec" item.name) >>= next
      | none => if noSt then Check.noStates settings rs >>= next
        else Check.behavior settings "model" name >>= next) := by
  rcases choice with _ | ⟨ss,unit,item⟩
  · apply BodyExpr.Lexical.either
    · exact BodyExpr.Lexical.seq (both (Rule.noStates _ _) (Imports.noStates _ _)) after
    exact BodyExpr.Lexical.seq (both (Rule.behavior src _ _) (Imports.behavior _ _ _)) after
  have values := selected.2.interior (specs unit item selected.1)
  exact BodyExpr.Lexical.seq (both (Rule.inUnit (Rule.behavior values _ _))
    (Imports.inUnit (Imports.behavior _ _ _))) after

theorem stateType (ty : Check.Ty) : Both (modify fun s => {s with stateTy := some ty}) := by
  intro s h _ t write
  cases write
  refine ⟨⟨?_,h.1.index,h.1.bodies⟩,h.2⟩
  cases w with
  | bound key k => exact Frame.move h.1.frame rfl rfl rfl rfl rfl rfl rfl rfl
  | reference u sp => exact h.1.frame

end Lower

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
