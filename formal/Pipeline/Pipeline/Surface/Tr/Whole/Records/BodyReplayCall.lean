import Pipeline.Surface.Tr.Whole.Records.BodyReplayRecord

/-! F0019, #440. Methods check the receiver before dispatch. The
actuals can be visited at different depths on the two passes. Keep
the call target separate from children checked in the caller. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.StatementSlot
open _root_.Surface
open BodyHistory
open BodyLimits (ScanCx Problem)
variable {c : ScanCx} {x e : Expr} {f : Ident} {args : List Arg} {s sp : Span}
  {name : Option Ident} {i k j n : Nat} {child leaf : Child} {err : Problem}

theorem Replayed.method (twice : Replayed c (.mk (.method x f args) s)) :
    TwiceAt c x none none := by
  obtain ⟨_,_,_,_,_,_,_,_,one,two,_,_,reg⟩ := twice
  obtain ⟨_,_,_,first,body,_⟩ := checkedBody one
  obtain ⟨_,_,_,second,body',_⟩ := checkedBody two
  obtain ⟨_,_,_,recv,after,safe⟩ := MethodVisit.check body
  obtain ⟨_,_,_,recv',after',safe'⟩ := MethodVisit.check body'
  have left := MethodVisit.receiverWindow (args := args) (x := x) (f := f) (s := s)
    reg.priorValid after (fun good => safe good)
  have right := MethodVisit.receiverWindow (args := args) (x := x) (f := f) (s := s)
    reg.valid after' (fun good => safe' good)
  exact ⟨_,_,_,_,_,_,_,_,recv,recv',Index.Good.none,Index.Good.none,
    reg.slice (left.slice.finish first body) (right.slice.finish second body')⟩

theorem CheckedPiece.methodArgument (hit : Arg.mk name e ∈ args) :
    CheckedPiece (.mk (.method x f args) s) e := by
  intro d b v w z valid _ body
  obtain ⟨_,_,_,_,_,part,run,good⟩ := Arguments.methodEntered body valid hit
  exact Piece.full part.slice run good

theorem Replayed.methodPath (twice : Replayed c (.mk (.method x f args) s))
    (edge : ChildEdge i (.job c n (.value (.mk (.method x f args) s))) k child)
    (path : ChildPath k child j leaf) (gap : Frontier err j leaf) :
    i = k+1 ∧ (Requirements.CallTarget c.st child ∨
      ∃ y fuel, Replayed c y ∧ ChildPath k (.job c fuel (.value y)) j leaf) := by
  obtain ⟨rfl,need⟩ := MethodVisit.edgeOf edge
  refine ⟨rfl,?_⟩
  cases Requirements.methodChildren need with
  | receiver => exact .inr ⟨_,_,twice.method.replayed,path⟩
  | lower range _ =>
    cases x
    cases range
    obtain ⟨_,tail⟩ := Operand.expected path gap
    exact .inr ⟨_,_,twice.method.replayed.range.1,tail⟩
  | upper range _ =>
    cases x
    cases range
    obtain ⟨_,tail⟩ := Operand.expected path gap
    exact .inr ⟨_,_,twice.method.replayed.range.2,tail⟩
  | actual hit =>
    obtain ⟨_,_,_,arg,tail⟩ := hit.value path gap
    exact .inr ⟨_,_,twice.child (CheckedPiece.methodArgument arg),tail⟩
  | body _ target => exact .inl target

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.StatementSlot
