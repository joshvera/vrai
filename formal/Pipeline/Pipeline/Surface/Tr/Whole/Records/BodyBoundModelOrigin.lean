import Pipeline.Surface.Tr.Whole.Records.BodyBoundLowering

/-! F0019, #440. A first write during lowering spends a name inside a checker
operand of a setting or a registered formula, in its source unit. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
open _root_.Surface BodyHistory BodyHistory.Slots
open _root_.Surface.Check (St M)

open BodyExpr.Lexical (Keeps)
open BodyExpr.Registry (Indexed Listed)

namespace Lower

variable {st : St} {key : String}

open NamedDispatch.HeaderName

inductive Root (st : St) : Nat → Expr → Prop where
  | model {id x pos} : ModelEntry.set id x pos ∈ st.model.entries → Root st 0 x
  | spec {i id x pos} {item : SpecItem} : Item.spec item ∈ st.units[i]!.file.items →
      ModelEntry.set id x pos ∈ item.entries → Root st i x
  | formula {i f} : Listed st i f → Root st i (Check.blockTail f.body)

variable {g : Graph} {m : String} {hist : History g m st}
  {rs : BodyLimits.RequestRoots st} {err : BodyLimits.Problem}

theorem origin (p : Phases hist) (model : ModelWrite p err)
    (selected : BodyLimits.roots st = .ok rs) (outside : OutsideDispatch hist err)
    {value : Check.BoundPayload} (hit : Inserted key value p.defined p.lowered)
    (used : ¬ OutsideName err value.2.1 value.1) :
    ∃ x, Root st err.unit x ∧ Spent err x := by
  apply Classical.byContradiction
  intro no
  let focus := ordinaryName err.unit err.span
  have free {i x} (src : Root st i x) : Interior (focus.home i) x := by
    apply interiorOf
    rintro rfl paid
    exact no ⟨x,src,paid⟩
  let watch := Watch.bound key focus
  have specs : SpecSources st watch :=
    fun _ _ item _ _ _ entry => (free (.spec item entry)).region
  have env := ((Pass.model p).trail.trans (Pass.logs p).2.1).env
  have same : st.model = p.defined.model := congrArg BodyLimits.Cache.Source.model env.input
  have entry : ∀ id x sp, ModelEntry.set id x sp ∈ p.defined.model.entries →
      Region watch 0 x := by
    rw [← same]
    exact fun _ _ _ mem => (free (.model mem)).region
  have ready := modelStart p
  have frame := (ready.inputs model selected outside).start hit.absent
  have index := (BodyExpr.Registry.firstDrain p (BodyExpr.Registry.registered p)).1
  have context : Context st watch 0 {p.defined with cur := 0} :=
    ⟨frame.switch 0,index,fun _ _ listed => (free (.formula listed)).region⟩
  have imports : Imports st {p.defined with cur := 0} :=
    ⟨((Lookup.beforeModel p selected).sound (Lookup.declared p selected)).2,
      (installed p selected).2⟩
  obtain ⟨z,run,last⟩ := Pass.inUnitEffect p.model
  have out := (lowering (s := {p.defined with cur := 0}) entry specs ready.units ⟨context,imports⟩ run).1
  apply used
  have held : Frame key (focus.home 0) z := out.frame
  apply held.payload
  have found := hit.present
  rw [last] at found
  exact found

end Lower

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface BodyHistory BoundOrigin.Flow.Lower

/-- A remaining missing signature requires two uses of the same source
location. The recorded name was written during lowering, and the stored
endpoint spends that location inside a lowering operand. -/
theorem BoundDispatch.operand {g m st err} {rs : BodyLimits.RequestRoots st}
    (miss : BoundDispatch g m st err) (selected : BodyLimits.roots st = .ok rs) :
    ∃ (w : History g m st) (p : Phases w), ModelWrite p err ∧
      ∃ x, Root st err.unit x ∧ Spent err x := by
  obtain ⟨w,p,key,e,adj,model,outside,hit,paid⟩ := miss.lowering selected
  exact ⟨w,p,model,origin p model selected outside hit
    (BoundOrigin.chargedName (err := err) paid)⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
