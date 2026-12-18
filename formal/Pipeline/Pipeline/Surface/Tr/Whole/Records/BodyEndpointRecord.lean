import Pipeline.Surface.Tr.Whole.Records.BodyEndpointPath

/-! F0019, #440. Replay literal inputs in a computed bound, including
the final spread. A shorthand uses a path slot, not an expression
visit, and a variant may write a final constructor resolution. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyHistory RecordVisit
open BodyLimits (ScanCx)

variable {cut : Check.St} {c : ScanCx} {p : _root_.Surface.Path} {ts : List TypeExpr} {rows : List Row}
  {base : Option Expr} {s : Span} {name : Ident} {x : Expr} {g : Graph} {m : String}

theorem RecordVisit.Visits.trail {b z} (order : Visits b rows z) : Index.TypeTrail b z := by
  induction order with
  | nil => exact .refl _
  | short step _ ih => exact step.2.trans ih
  | value run valid dest _ ih =>
    have grow := (Index.step _).exprAt _ _ dest (Index.Extent.refl _) valid run
    exact (Index.Extent.trail grow.1).trans ih

theorem EndpointValue.recordInput (seen : EndpointValue c cut (.mk (.struct p ts rows base) s))
    (hit : (name,some x) ∈ inputs rows base) : EndpointValue c cut x := by
  obtain ⟨d,_,_,_,_,body,good,reg⟩ := seen.body
  rw [Check.exprBodyAt.eq_def] at body
  dsimp only [Expr.k] at body
  cases d with
  | zero => rw [Check.structExprAt] at body; contradiction
  | succ =>
    obtain ⟨_,_,start,keep,order,finish⟩ := RecordVisit.traceAt body reg.valid good
    obtain ⟨ls,rs,eq⟩ := List.mem_iff_append.mp hit
    rw [eq] at order
    obtain ⟨_,_,_,_,_,pre,run,valid,dest,post⟩ := order.select
    have owner := PathVisit.inactiveOwner fun {_} off h =>
      keep (fun _ _ => Slots.AllowedAt.source (fun live => (off live).elim)) h
    have region := reg.after (start.trans pre.progress) (pre.ownerEq.trans owner) valid
    exact (region.before (post.trail.trans finish.trail)
      (post.progress.trans finish.progress).toEffect.calls).full run dest

theorem EndpointValue.shorthand (seen : EndpointValue c cut (.mk (.struct p ts rows base) s))
    (hc : Check.checkModel g m true = .ok c.st)
    (hit : (name,none) ∈ rows) (clean : BodyLimits.Failure.resolutionClash c name.span = false) :
    ∃ r, BodyLimits.resolved c name.span = some r ∧ ∀ key, r ≠ Check.Res.fn key := by
  obtain ⟨_,_,_,_,run,good,reg⟩ := seen
  obtain ⟨pre,same⟩ := run.progressOwner
  obtain ⟨owner,mode⟩ := Prod.mk.inj same
  exact shorthandAfter run reg.valid good reg.home reg.later.resolutions
    (pre.record.trans reg.active) (fun on => owner.trans (reg.owner (mode.symm.trans on)))
    (freeAt reg hc same) hit clean

theorem EndpointValue.recordGap {n pos} (seen : EndpointValue c cut (.mk (.struct p ts rows base) s))
    (hc : Check.checkModel g m true = .ok c.st)
    (why : RecordVisit.Issue c n s p rows pos .missingRecord) :
    DeclarationGap c s (.struct p ts rows base) :=
  remainingWith seen.checked (fun hit => seen.shorthand hc hit) why

theorem EndpointValue.recordPath {i n k child j leaf err}
    (seen : EndpointValue c cut (.mk (.struct p ts rows base) s))
    (edge : ChildEdge i (.job c n (.value (.mk (.struct p ts rows base) s))) k child)
    (path : ChildPath k child j leaf) (gap : Frontier err j leaf) :
    i = k+1 ∧ ∃ y fuel, EndpointValue c cut y ∧ ChildPath k (.job c fuel (.value y)) j leaf := by
  obtain ⟨rfl,step⟩ := RecordVisit.edgeOf edge
  obtain ⟨_,_,_,hit,tail⟩ := step.input path gap
  exact ⟨rfl,_,_,seen.recordInput hit,tail⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
