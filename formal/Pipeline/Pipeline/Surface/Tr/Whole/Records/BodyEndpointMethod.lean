import Pipeline.Surface.Tr.Whole.Records.BodyEndpointField

/-! F0019, #440. The receiver is inferred before method selection.
For a range length the scan visits the two bounds directly. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyHistory
open BodyLimits (ScanCx)
variable {c : ScanCx} {x : Expr} {s : Span} {f : Ident} {args : List Arg}

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 4096 in
theorem EndpointValue.method (seen : EndpointValue c (.mk (.method x f args) s)) :
    EndpointValue c x := by
  obtain ⟨d,_,_,_,_,body,_,reg⟩ := seen.body
  rw [Check.exprBodyAt.eq_def] at body
  dsimp only [Expr.k] at body
  cases d with
  | zero => rw [Check.methodExprAt] at body; contradiction
  | succ d =>
    rw [Check.methodExprAt.eq_def] at body
    dsimp -zeta only at body
    apply reg.receiver body
    intro a m ok
    have _ih := Index.step d
    checker_index

theorem EndpointValue.lengthPath {lo hi closed sp i n j leaf err}
    (seen : EndpointValue c (.mk (.method (.mk (.range lo hi closed) sp) f args) s))
    (len : f.text = "len")
    (path : ChildPath i (.job c n (.value (.mk
      (.method (.mk (.range lo hi closed) sp) f args) s))) j leaf)
    (gap : Frontier err j leaf) :
    ∃ k fuel y, k < i ∧ EndpointValue c y ∧ ChildPath k (.job c fuel (.value y)) j leaf := by
  obtain ⟨lower,upper⟩ := seen.method.rangePair
  obtain ⟨_,_,lt,rest | rest⟩ := MethodVisit.lengthPath len path gap
  · exact ⟨_,_,_,lt,lower,rest⟩
  · exact ⟨_,_,_,lt,upper,rest⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
