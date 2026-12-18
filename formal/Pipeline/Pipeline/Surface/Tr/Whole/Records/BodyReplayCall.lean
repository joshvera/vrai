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

variable {p : _root_.Surface.Path}

theorem CheckedPiece.namedArgument (enabled : Check.pathText p ≠ "enabled")
    (steps : Check.pathText p ≠ "steps_to") (hit : Arg.mk name e ∈ args) :
    CheckedPiece (.mk (.call (.mk (.path p) sp) args) s) e := by
  intro d b v w z valid dest body
  obtain ⟨_,_,_,_,_,part,run,good⟩ := Arguments.namedEntered body valid dest enabled steps hit
  exact Piece.full part.slice run good

theorem CheckedPiece.specializedArgument {ts mem} (hit : Arg.mk name e ∈ args) :
    CheckedPiece (.mk (.call (.mk (.genericPath p ts (some mem)) sp) args) s) e := by
  intro d b v w z valid _ body
  obtain ⟨_,_,_,_,_,part,run,good⟩ := Specialized.entered body valid hit
  exact Piece.full part.slice run good

/-- Generic heads named enabled or steps_to still dispatch as
functions or constructors. Recover the actual
target from the second visit, or report the conflicting call slot. -/
theorem Replayed.namedPath (twice : Replayed c (.mk (.call x args) s))
    (plain : ¬ ActionPredicate.Form (.call x args))
    (edge : ChildEdge i (.job c n (.value (.mk (.call x args) s))) k child)
    (path : ChildPath k child j leaf) (gap : Frontier err j leaf) :
    SiteLimit c s 64 .siteConflict ∨
      (i = k+1 ∧ (Requirements.CallTarget c.st child ∨
        ∃ y fuel, Replayed c y ∧ ChildPath k (.job c fuel (.value y)) j leaf)) := by
  rcases twice.rootOrConflict with clash | root
  · exact .inl clash
  have route : ∃ p, i = k+1 ∧ Requirements.NamedChild c p args child ∧
      ∀ {name y}, Arg.mk name y ∈ args → Replayed c y := by
    cases ValueRecording.namedOrPredicate root plain with
    | ordinary enabled steps =>
      obtain ⟨lt,need⟩ := Arguments.edgeOf enabled steps edge
      exact ⟨_,lt,need,fun hit => twice.child (CheckedPiece.namedArgument enabled steps hit)⟩
    | specialized =>
      obtain ⟨lt,need⟩ := Specialized.edgeOf root edge
      exact ⟨_,lt,need,fun hit => twice.child (CheckedPiece.specializedArgument hit)⟩
  obtain ⟨_,lt,step,recorded⟩ := route
  refine .inr ⟨lt,?_⟩
  cases step with
  | actual hit =>
    obtain ⟨_,_,_,arg,tail⟩ := hit.value path gap
    exact .inr ⟨_,_,recorded arg,tail⟩
  | value arg => exact .inr ⟨_,_,recorded arg,path⟩
  | body _ target => exact .inl target

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.StatementSlot
