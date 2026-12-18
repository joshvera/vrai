import Pipeline.Surface.Tr.Whole.Records.BodyEndpointMethod

/-! F0019, #440. Recover value arguments of a call inside a computed
bound. A specialization checks type arguments before its value arguments
and restores the recording owner before visiting them. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.EndpointValue
open _root_.Surface
open BodyHistory
open BodyLimits (ScanCx)
variable {c : ScanCx} {p : _root_.Surface.Path} {s sp : Span} {args : List Arg}
  {name : Option Ident} {e : Expr}

theorem namedArgument (seen : EndpointValue c (.mk (.call (.mk (.path p) sp) args) s))
    (enabled : Check.pathText p ≠ "enabled") (steps : Check.pathText p ≠ "steps_to")
    (hit : Arg.mk name e ∈ args) : EndpointValue c e := by
  obtain ⟨d,_,_,_,_,body,good,reg⟩ := seen.body
  rw [Check.exprBodyAt.eq_def] at body
  dsimp only [Expr.k] at body
  cases d with
  | zero => rw [Check.callExprAt] at body; contradiction
  | succ d =>
    have trace := Arguments.namedAt (d := d) (args := args) (sp := sp) (s := s)
      enabled steps good (Index.Extent.refl _) reg.valid body
    exact reg.argument (.refl _) rfl trace hit

theorem specializedArgument {ts mem}
    (seen : EndpointValue c (.mk (.call (.mk (.genericPath p ts (some mem)) sp) args) s))
    (hit : Arg.mk name e ∈ args) : EndpointValue c e := by
  obtain ⟨d,_,_,_,_,body,_,reg⟩ := seen.body
  rw [Check.exprBodyAt.eq_def] at body
  dsimp only [Expr.k] at body
  cases d with
  | zero => rw [Check.callExprAt] at body; contradiction
  | succ d =>
    obtain ⟨_,pre,keep,trace⟩ := Arguments.genericAt body reg.valid
    apply reg.argument pre _ trace hit
    exact PathVisit.inactiveOwner fun {_} off h =>
      keep (fun _ _ => Slots.AllowedAt.source (fun live => (off live).elim)) h

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.EndpointValue
