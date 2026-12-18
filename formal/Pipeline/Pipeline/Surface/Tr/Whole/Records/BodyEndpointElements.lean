import Pipeline.Surface.Tr.Whole.Records.BodyEndpointChildren
import Pipeline.Surface.Tr.Whole.Records.BodyReplaySet

/-! F0019, #440. Retain earlier element recordings through later
siblings in the checker's inference order. The scanner can visit
either column of a map and uses source order for sets and sequences. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory Operand
open BodyHistory.Index (extent TypeTrail)
open BodyLimits (ScanCx)

variable {cut : Check.St} {c : ScanCx} {b a z : St} {xs : List Expr} {x : Expr} {s : Span}

theorem Operand.Order.trail (order : Order b xs z) (valid : Index.State (extent b) b) :
    TypeTrail b z := by
  induction order with
  | nil => exact .refl _
  | cons first good _ ih =>
    obtain ⟨_,run⟩ := ValueRun.full first
    obtain ⟨le,mid⟩ := run.growth valid good
    exact (Index.Extent.trail le).trans (ih mid)

theorem EndpointRegion.element (region : EndpointRegion c cut b z)
    (order : Order b xs z) (hit : x ∈ xs) : EndpointValue c cut x := by
  induction order with
  | nil => contradiction
  | cons first good rest ih =>
    obtain ⟨_,run⟩ := ValueRun.full first
    have mid := (run.growth region.valid good).2
    rcases List.mem_cons.mp hit with rfl | tail
    · exact (region.before (rest.trail mid) rest.progress.toEffect.calls).full first good
    obtain ⟨pre,mode⟩ := run.progressOwner
    exact ih (region.after pre mode mid) tail

/-- A context search precedes the permutation chosen by sameTypeAt.
Only the actual visit of the selected element supplies its recording. -/
theorem EndpointRegion.inferred {d want result} (region : EndpointRegion c cut b z)
    (dest : Index.Good (extent b) want)
    (run : (Check.sameTypeAt d xs want).run b = .ok (result,z)) (hit : x ∈ xs) :
    EndpointValue c cut x := by
  obtain ⟨_,_,pre,perm,order⟩ := Same.ordered region.valid dest run
  have frame := StatementSlot.searchFrame pre
  have owner := PathVisit.inactiveOwner fun {_} _ h => frame.safe h
  exact (region.after frame.progress owner (pre.indices region.valid)).element order
    (perm.mem_iff.mp hit)

namespace EndpointValue

theorem element {kind} (seen : EndpointValue c cut (.mk kind s))
    (form : Elements kind xs) (hit : x ∈ xs) : EndpointValue c cut x := by
  obtain ⟨_,_,_,_,_,body,good,region⟩ := seen.body
  cases form with
  | set =>
    obtain ⟨_,_,dest,run⟩ := Same.setRun hit good body
    exact region.inferred dest run hit
  | seq =>
    obtain ⟨_,_,dest,run⟩ := Same.seqRun hit good body
    exact region.inferred dest run hit
  | tuple => exact region.element (Tuple.order region.valid good body) hit
  | map => exact region.element (Map.order region.valid good body) hit

theorem collection {lit : CollectionLiteral} {i n j leaf err}
    (seen : EndpointValue c cut (.mk lit.kind s))
    (path : ChildPath i (.job c n (.value (.mk lit.kind s))) j leaf)
    (gap : Frontier err j leaf) :
    ∃ k f child, k < i ∧ EndpointValue c cut child ∧ ChildPath k (.job c f (.value child)) j leaf := by
  cases path with
  | here => exact False.elim (seen.checked.noLiteral gap)
  | down edge rest =>
    obtain ⟨rfl,entry⟩ := CollectionLiteral.next edge
    obtain ⟨_,_,_,form,hit,tail⟩ := entry.position rest gap
    exact ⟨_,_,_,Nat.lt_succ_self _,seen.element form hit,tail⟩

end EndpointValue
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
