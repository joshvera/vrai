import Pipeline.Surface.Tr.Whole.Records.BodyEndpointField

/-! F0019, #440. The receiver is inferred before method selection.
For a range length the scan visits the two bounds directly. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyHistory
open BodyLimits (ScanCx)
variable {cut : Check.St} {c : ScanCx} {x : Expr} {s : Span} {f : Ident} {args : List Arg}

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 4096 in
theorem EndpointValue.method (seen : EndpointValue c cut (.mk (.method x f args) s)) :
    EndpointValue c cut x := by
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
    intro a
    have _ih := Pass.step d
    checker_effect

/-- Follow an arbitrary argument through its later siblings and any
resolution written after the argument list. -/
theorem EndpointRegion.argument {b a z loc name e} (reg : EndpointRegion c cut b z)
    (pre : Pass.Progress true b a) (same : PathVisit.owner a = PathVisit.owner b)
    (trace : Arguments.TraceAt loc args a z) (hit : Arg.mk name e ∈ args) :
    EndpointValue c cut e := by
  obtain ⟨_,_,first,valid,order,last⟩ := trace
  have owner := PathVisit.inactiveOwner fun {_} _ h => first.types.safe h
  have inside := (reg.after (pre.trans first.progress) (owner.trans same) valid).before last.trail last.progress.toEffect.calls
  exact inside.element order (List.mem_map.mpr ⟨_,hit,rfl⟩)

theorem EndpointValue.methodArgument {name e}
    (seen : EndpointValue c cut (.mk (.method x f args) s)) (hit : Arg.mk name e ∈ args) :
    EndpointValue c cut e := by
  obtain ⟨d,_,_,_,_,body,_,reg⟩ := seen.body
  rw [Check.exprBodyAt.eq_def] at body
  dsimp only [Expr.k] at body
  cases d with
  | zero => rw [Check.methodExprAt] at body; contradiction
  | succ d =>
    obtain ⟨_,_,recv,trace⟩ := Arguments.methodAt body reg.valid
    obtain ⟨_,run⟩ := ValueRun.full recv
    obtain ⟨pre,owner⟩ := run.progressOwner
    exact reg.argument pre owner trace hit

theorem EndpointValue.methodPath {i n k child j leaf err}
    (seen : EndpointValue c cut (.mk (.method x f args) s))
    (edge : ChildEdge i (.job c n (.value (.mk (.method x f args) s))) k child)
    (path : ChildPath k child j leaf) (gap : Frontier err j leaf) :
    i = k+1 ∧ (StatementSlot.BlockTarget c.st child ∨
      ∃ y fuel, EndpointValue c cut y ∧ ChildPath k (.job c fuel (.value y)) j leaf) := by
  obtain ⟨rfl,need⟩ := MethodVisit.edgeOf edge
  refine ⟨rfl,?_⟩
  cases Requirements.methodChildren need with
  | receiver => exact .inr ⟨_,_,seen.method,path⟩
  | lower range _ =>
    cases x
    cases range
    obtain ⟨_,tail⟩ := Operand.expected path gap
    exact .inr ⟨_,_,seen.method.rangePair.1,tail⟩
  | upper range _ =>
    cases x
    cases range
    obtain ⟨_,tail⟩ := Operand.expected path gap
    exact .inr ⟨_,_,seen.method.rangePair.2,tail⟩
  | actual hit =>
    obtain ⟨_,_,_,arg,tail⟩ := hit.value path gap
    exact .inr ⟨_,_,seen.methodArgument arg,tail⟩
  | body _ target => exact .inl (.body target)

theorem EndpointValue.lengthPath {lo hi closed sp i n j leaf err}
    (seen : EndpointValue c cut (.mk (.method (.mk (.range lo hi closed) sp) f args) s))
    (len : f.text = "len")
    (path : ChildPath i (.job c n (.value (.mk
      (.method (.mk (.range lo hi closed) sp) f args) s))) j leaf)
    (gap : Frontier err j leaf) :
    ∃ k fuel y, k < i ∧ EndpointValue c cut y ∧ ChildPath k (.job c fuel (.value y)) j leaf := by
  obtain ⟨lower,upper⟩ := seen.method.rangePair
  obtain ⟨_,_,lt,rest | rest⟩ := MethodVisit.lengthPath len path gap
  · exact ⟨_,_,_,lt,lower,rest⟩
  · exact ⟨_,_,_,lt,upper,rest⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
