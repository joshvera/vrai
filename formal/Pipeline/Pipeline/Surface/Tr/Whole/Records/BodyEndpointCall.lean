import Pipeline.Surface.Tr.Whole.Records.BodyEndpointMethod

/-! F0019, #440. Recover value arguments of a call inside a computed
bound. A specialization checks type arguments before its value arguments
and restores the recording owner before visiting them. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.EndpointValue
open _root_.Surface
open BodyHistory
open BodyLimits (ScanCx)
variable {cut : Check.St} {c : ScanCx} {p : _root_.Surface.Path} {s sp : Span} {args : List Arg}
  {name : Option Ident} {e : Expr}

theorem namedArgument (seen : EndpointValue c cut (.mk (.call (.mk (.path p) sp) args) s))
    (enabled : Check.pathText p ≠ "enabled") (steps : Check.pathText p ≠ "steps_to")
    (hit : Arg.mk name e ∈ args) : EndpointValue c cut e := by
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
    (seen : EndpointValue c cut (.mk (.call (.mk (.genericPath p ts (some mem)) sp) args) s))
    (hit : Arg.mk name e ∈ args) : EndpointValue c cut e := by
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

variable {g : Graph} {m : String}

theorem freeAt {b z} (reg : EndpointRegion c cut b z) (hc : Check.checkModel g m true = .ok c.st)
    (same : PathVisit.owner z = PathVisit.owner b)
    (off : (z.inMono || z.synthetic) = false) : NoOverlap c z := by
  intro pos _
  obtain ⟨history⟩ := checkedHistory hc
  rw [reg.ordinary ((Prod.mk.inj same).2.symm.trans off)]
  exact (Slots.emptyKey history pos.1 ⟨pos.2.1,pos.2.2⟩).2.owner pos

theorem specializedTarget {ts mem}
    (seen : EndpointValue c cut (.mk (.call (.mk (.genericPath p ts (some mem)) sp) args) s))
    (hc : Check.checkModel g m true = .ok c.st)
    (clean : BodyLimits.Failure.resolutionClash c p.span = false) :
    ∃ r, BodyLimits.resolved c p.span = some r ∧ Specialized.Target r := by
  obtain ⟨_,_,_,_,run,_,reg⟩ := seen
  obtain ⟨pre,same⟩ := run.progressOwner
  obtain ⟨owner,mode⟩ := Prod.mk.inj same
  exact Specialized.targetAfter run reg.home reg.later.resolutions (pre.record.trans reg.active)
    (fun on => owner.trans (reg.owner (mode.symm.trans on))) (freeAt reg hc same) clean

/-- A generic type named enabled or steps_to still selects the checked
constructor or function. Only a plain predicate takes an action edge. -/
theorem namedPath {x i n k child j leaf err}
    (seen : EndpointValue c cut (.mk (.call x args) s))
    (hc : Check.checkModel g m true = .ok c.st)
    (plain : ¬ ActionPredicate.Form (.call x args))
    (edge : ChildEdge i (.job c n (.value (.mk (.call x args) s))) k child)
    (path : ChildPath k child j leaf) (gap : Frontier err j leaf) :
    i = k+1 ∧ (StatementSlot.BlockTarget c.st child ∨
      ∃ y fuel, EndpointValue c cut y ∧ ChildPath k (.job c fuel (.value y)) j leaf) := by
  have route : ∃ p, i = k+1 ∧ Requirements.NamedChild c p args child ∧
      ∀ {name y}, Arg.mk name y ∈ args → EndpointValue c cut y := by
    have form : ValueRecording.Named (.call x args) := by
      obtain ⟨_,_,_,_,run,_⟩ := seen
      exact ValueRecording.callForm run plain
    cases form with
    | ordinary enabled steps =>
      obtain ⟨lt,need⟩ := Arguments.edgeOf enabled steps edge
      exact ⟨_,lt,need,fun hit => seen.namedArgument enabled steps hit⟩
    | specialized =>
      obtain ⟨lt,need⟩ := Specialized.targetEdge (seen.specializedTarget hc) edge
      exact ⟨_,lt,need,fun hit => seen.specializedArgument hit⟩
  obtain ⟨_,lt,step,recorded⟩ := route
  refine ⟨lt,?_⟩
  cases step with
  | actual hit =>
    obtain ⟨_,_,_,arg,tail⟩ := hit.value path gap
    exact .inr ⟨_,_,recorded arg,tail⟩
  | value arg => exact .inr ⟨_,_,recorded arg,path⟩
  | body _ target => exact .inl (.body target)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.EndpointValue
