import Pipeline.Surface.Tr.Whole.Records.BodyEndpointClose

/-! F0019, #440. Follow an endpoint scan through a conditional or a
nested block. Use the actual permutation chosen for inference, then
cover the scanner's source-order path through guards and alternatives. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory
open BodyHistory.Index (extent TypeTrail)
open BodyLimits (ScanCx)
open NamedDispatch (BlockInputs)
open Conditions

variable {cut : Check.St} {b a z : St} {ps : List Part} {p : Part} {c : ScanCx} {x y : Expr}
  {s : Span} {q : _root_.Surface.Block}

theorem Conditions.Part.growth {d w v} (valid : Index.State (extent b) b)
    (dest : Index.Good (extent b) w) (run : (Part.run d w p).run b = .ok (v,z)) :
    extent b ≤ extent z ∧ Index.State (extent z) z := by
  cases p with
  | expr =>
    obtain ⟨le,ok,_⟩ := (Index.step d).exprAt _ _ dest (Index.Extent.refl _) valid run
    exact ⟨le,ok⟩
  | block =>
    obtain ⟨le,ok,_⟩ := (Index.step d).blockAt _ _ dest (Index.Extent.refl _) valid run
    exact ⟨le,ok⟩

theorem Conditions.Visits.trail (visits : Visits b ps z) (valid : Index.State (extent b) b) :
    TypeTrail b z := by
  induction visits with
  | nil => exact .refl _
  | cons run dest _ ih =>
    obtain ⟨le,mid⟩ := Part.growth valid dest run
    exact (Index.Extent.trail le).trans (ih mid)

/-- The prefix supplies the scope. The suffix keeps the selected
part's recordings through all remaining expression and block visits. -/
theorem EndpointRegion.part (reg : EndpointRegion c cut b z)
    (visits : Visits b ps z) (hit : p ∈ ps) :
    match p with
    | .expr e => EndpointValue c cut e
    | .block t => BlockInputs (EndpointValue c cut) t := by
  obtain ⟨ls,rs,rfl⟩ := List.mem_iff_append.mp hit
  obtain ⟨_,_,_,_,_,pre,run,dest,post⟩ := visits.select
  have mid := pre.indices reg.valid
  have before := reg.after pre.progress (PathVisit.inactiveOwner pre.inactive) mid
  have inside := before.before (post.trail (Part.growth mid dest run).2) post.progress.toEffect.calls
  cases p with
  | expr => exact inside.full run dest
  | block => exact inside.block dest run

theorem EndpointValue.conditional (seen : EndpointValue c cut (.mk (.if_ x q (some y)) s)) :
    Covered (EndpointValue c cut) (BlockInputs (EndpointValue c cut)) (.mk (.if_ x q (some y)) s) := by
  obtain ⟨d,_,_,_,_,body,good,reg⟩ := seen.body
  rw [Check.exprBodyAt.eq_def] at body
  simp only [Expr.k] at body
  cases d with
  | zero => rw [Check.ifExprAt] at body; contradiction
  | succ =>
    obtain ⟨_,_,_,chain,run⟩ := Conditions.checked body
    obtain ⟨_,_,_,pre,perm,visits,closing⟩ := arrange (.nil reg.valid) good run
    have frame := pre.frame
    have start := reg.after frame.progress (PathVisit.inactiveOwner fun {_} _ h => frame.safe h) pre.valid
    have trail := closing.trail
    obtain ⟨_,_,_,_,close⟩ := closing
    have calls := (Conditions.closePass.run (b := true) close).calls
    apply chain.coverage
    intro part hit
    cases part <;> exact (start.before trail calls).part visits (perm.mem_iff.mp hit)

theorem EndpointValue.branchPath {kind i n j leaf err}
    (seen : EndpointValue c cut (.mk kind s)) (form : Conditions.Form kind)
    (path : ChildPath i (.job c n (.value (.mk kind s))) j leaf) (gap : Frontier err j leaf) :
    ∃ k f y, k < i ∧ EndpointValue c cut y ∧ ChildPath k (.job c f (.value y)) j leaf := by
  have hit : ∃ k, k < i ∧ Endpoint (EndpointValue c cut) (BlockInputs (EndpointValue c cut)) c j leaf k := by
    apply form.follow _ _ path gap
    · rintro t rfl; exact seen.block
    · rintro a t y rfl; exact seen.conditional
  obtain ⟨_,lt,step⟩ := hit
  cases step with
  | value input rest => exact ⟨_,_,_,lt,input,rest⟩
  | block inputs rest =>
    obtain ⟨_,_,_,less,input,more⟩ := BlockInputs.follow EndpointValue.checked inputs rest gap
    exact ⟨_,_,_,Nat.lt_trans less lt,input,more⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
