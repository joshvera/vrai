import Pipeline.Surface.Tr.Whole.Records.BodyBoundJobs

/-! F0019, #440. Restrict the ordinary registration walk to its
first writer. The site may be in an owner alias, a parameter, a
return type, or an expression forced while resolving one of them. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
open _root_.Surface BodyHistory BodyHistory.Slots
open _root_.Surface.Check (St M)

open NamedDispatch.HeaderName

variable {ρ : SlotRole} {n : FocusFor ρ} {s t st : St} {j : Pass.Slot}
  {key : String} {value : Check.BoundPayload} {err : BodyLimits.Problem}

theorem Safe.params {owner init ps} (good : Good n ps) :
    Safe key n (Pass.paramTypes (fun p => Check.withSelfTy owner (Check.ty p)) ps init) := by
  unfold Pass.paramTypes
  bound_flow

theorem Frame.header {row} (entry : Frame key n s) (good : Good n j.2.2.2)
    (run : Pass.HeaderInput j s t row) : Frame key n t := by
  induction run with
  | formula => exact entry
  | typed own _ params result _ =>
    have named : Safe key n (j.2.1.mapM Check.namedType) := by bound_flow
    have start := (named entry own).1
    have after := (Safe.params good.1 start params).1
    exact (Safe.withSelfTy (Safe.ty _ good.2.1) after result).1
  | fields _ query ih =>
    exact Leaf.structFields _ ih query

theorem Frame.registration (entry : Frame key n s) (good : Good n j.2.2.2)
    (reg : Pass.Registration s t j) : Frame key n t := by
  cases reg with
  | install _ _ _ _ types _ _ =>
    have last := Frame.header (by apply entry.move <;> rfl) good types
    apply last.move <;> rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
