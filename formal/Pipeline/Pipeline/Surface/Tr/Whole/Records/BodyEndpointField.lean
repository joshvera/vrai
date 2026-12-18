import Pipeline.Surface.Tr.Whole.Records.BodyEndpointMatchPath

/-! F0019, #440. A field read in a range endpoint first infers its
receiver. A derived field can then write a resolution and enter a
separate callable body. Preserve the receiver's type observations. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St V M)
open BodyHistory
open BodyLimits (ScanCx)
open StatementSlot (BlockTarget)

variable {cut : Check.St} {c : ScanCx} {b z : St} {v : V} {x : Expr} {s : Span} {f : Ident}
  {i n k j : Nat} {child leaf : Child} {err : BodyLimits.Problem}

/-- The continuation may depend on the inferred value. Its index
bound begins at the receiver's exit, before any lookup or name write. -/
theorem EndpointRegion.receiver {d} {α : Type} [Index.Bound α] {v : α} {next : V → M α}
    (reg : EndpointRegion c cut b z)
    (run : (Check.exprAt d x none >>= next).run b = .ok (v,z))
    (later : ∀ a m, Index.Good m a → Index.Safe m (next a))
    (pass : ∀ a, Pass.Safe (next a)) :
    EndpointValue c cut x := by
  obtain ⟨_,_,first,rest⟩ := bindRun run
  obtain ⟨_,valid,typed⟩ := (Index.step d).exprAt _ _ Index.Good.none
    (Index.Extent.refl _) reg.valid first
  have trail := Index.Extent.trail ((later _ _ typed) (Index.Extent.refl _) valid rest).1
  exact (reg.before trail ((pass _).run (b := true) rest).calls).full first Index.Good.none

theorem EndpointValue.field (seen : EndpointValue c cut (.mk (.field x f) s)) :
    EndpointValue c cut x := by
  obtain ⟨_,_,_,_,_,body,_,reg⟩ := seen.body
  rw [Check.exprBodyAt.eq_def] at body
  dsimp only [Expr.k] at body
  apply reg.receiver body
  intro a m ok
  checker_index
  intro a
  checker_effect

theorem EndpointValue.fieldPath (seen : EndpointValue c cut (.mk (.field x f) s))
    (edge : ChildEdge i (.job c n (.value (.mk (.field x f) s))) k child)
    (path : ChildPath k child j leaf) (gap : Frontier err j leaf) :
    i = k+1 ∧ (BlockTarget c.st child ∨
      (EndpointValue c cut x ∧ ∃ m, ChildPath k (.job c m (.value x)) j leaf)) := by
  obtain ⟨rfl,step⟩ := FieldVisit.edgeOf edge
  refine ⟨rfl,?_⟩
  cases step with
  | direct => exact .inr ⟨seen.field,Operand.expected path gap⟩
  | receiver => exact .inr ⟨seen.field,_,path⟩
  | body _ target => exact .inl (.body target)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
