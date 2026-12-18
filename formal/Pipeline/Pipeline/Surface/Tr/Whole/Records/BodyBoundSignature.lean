import Pipeline.Surface.Tr.Whole.Records.BodyBoundSite

/-! F0019, #440. Once every direct reference has a separate slot, a model
check can only install an executable name at the endpoint. Carry its
signature through the last queue as well. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
open _root_.Surface BodyHistory BodyHistory.Slots
open _root_.Surface.Check (St)

namespace Lower
open NamedDispatch.HeaderName

variable {st : St} {g : Graph} {m : String} {hist : History g m st}
  {err : BodyLimits.Problem} {u : Nat} {x : Expr}

theorem Exterior.region (outside : Exterior st err) (src : Root st u x) :
    Region (.reference err.unit err.span) u x := by
  intro a part
  cases eq : a.k <;> try trivial
  case path p => exact outside.free src part (.path eq rfl)
  case genericPath p ts m =>
    cases m with
    | none => trivial
    | some m => exact ⟨outside.free src part (.generic eq rfl),trivial⟩

/-- The target slot may be populated by ordinary expression visits.
What matters is the signature of the name, not continued absence. -/
theorem Exterior.signed {rs : BodyLimits.RequestRoots st} {name}
    (p : Phases hist) (selected : BodyLimits.roots st = .ok rs)
    (outside : Exterior st err)
    (hit : st.resAt.get? (err.unit,err.span.lo,err.span.hi) = some (.fn name)) :
    Lookup.Signed st name := by
  have late := Lookup.lateBodies p selected
  rcases late.1.1 _ name hit with valid | inherited
  · exact valid
  apply late.2.1 name
  let watch := Watch.reference err.unit err.span
  have specs : SpecSources st watch :=
    fun _ _ item _ _ _ entry => outside.region (.spec item entry)
  have env := ((Pass.model p).trail.trans (Pass.logs p).2.1).env
  have same : st.model = p.defined.model := congrArg BodyLimits.Cache.Source.model env.input
  have entry : ∀ id x sp, ModelEntry.set id x sp ∈ p.defined.model.entries →
      Region watch 0 x := by
    rw [← same]
    exact fun _ _ _ mem => outside.region (.model mem)
  have valid := (Lookup.beforeModel p selected).sound (Lookup.declared p selected)
  have index := (BodyExpr.Registry.firstDrain p (BodyExpr.Registry.registered p)).1
  have context : Context st watch 0 {p.defined with cur := 0} :=
    ⟨⟨rfl,valid.2,valid.1 _⟩,index,fun _ _ listed => outside.region (.formula listed)⟩
  have imports : Imports st {p.defined with cur := 0} :=
    ⟨valid.2,(installed p selected).2⟩
  obtain ⟨z,run,last⟩ := Pass.inUnitEffect p.model
  have out := lowering (s := {p.defined with cur := 0}) entry specs
    (modelStart p).units ⟨context,imports⟩ run
  have held : SignedAt err.unit err.span 0 z := out.1.frame
  rw [last] at inherited ⊢
  exact held.2.2 name inherited

end Lower

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open BodyHistory BoundOrigin.Flow.Lower

/-- Lowering could install a formula name only by writing directly
at the stored endpoint, which selection excludes. -/
theorem BoundDispatch.impossible {g m st err} {rs : BodyLimits.RequestRoots st}
    (miss : BoundDispatch g m st err) (selected : BodyLimits.roots st = .ok rs) : False := by
  obtain ⟨w,p,write,outside⟩ := miss.exterior selected
  obtain ⟨_,name,_,hit,missing⟩ := write.written
  exact outside.signed p selected hit missing

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
