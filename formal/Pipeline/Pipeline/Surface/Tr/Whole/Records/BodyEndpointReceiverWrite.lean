import Pipeline.Surface.Tr.Whole.Records.BodyEndpointRecordWrite

/-! F0019, #440. A stored field and a derived getter have the same
type writer. A method can check an implementation and its arguments
after the receiver, so preserve the state between these checks. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Early
open _root_.Surface BodyHistory
open _root_.Surface.Check (St V M)
open BodyHistory.Index (extent)
open BodyExpr.Lexical (Keeps)

variable {b a z : St} {u d : Nat} {s t : Span} {x : Expr} {f : Ident}
  {w : Option Check.Ty} {v : V} {args : List Arg}

section
variable {r : St}
local notation "Tracks" => Keeps (fun s => entries s = entries r)

theorem Safe.derivedField owner name : Tracks (Check.derivedField owner name) := by
  unfold Check.derivedField; early_type_effect

theorem Safe.noteRes sp res : Tracks (Check.noteRes sp res) := by
  unfold Check.noteRes; early_type_effect

end

private theorem afterReceiver {next : V → M V} {r}
    (run : (Check.exprAt d x none >>= next).run b = .ok (v,z))
    (recv : (Check.exprAt d x none).run b = .ok (r,a))
    (keep : Keeps (fun st => entries st = entries a) (next r)) : z.tyAt = a.tyAt := by
  rw [StateT.run_bind,recv,okBind] at run
  exact keep rfl run

/-- A derived-field resolution at the identifier cannot be the
first type stamp, even if the two spans agree. -/
theorem Written.fieldInput (hit : Written u t b z) (valid : Valid b)
    (body : (Check.exprBodyAt (d+1) (.mk (.field x f) s) w).run b = .ok (v,z)) :
    ChildWrite u t b z (.mk (.field x f) s) x := by
  obtain ⟨r,a,recv,later,safe⟩ := FieldVisit.checkAt body
  have part := NamedDispatch.NameSlice.field (s := s) (x := x) (f := f) valid later safe
  rw [Check.exprBodyAt.eq_def] at body
  dsimp only [Expr.k] at body
  have same : z.tyAt = a.tyAt := by
    refine afterReceiver body recv ?_
    early_type_effect
  obtain ⟨_,visit⟩ := ValueRun.full recv
  exact ⟨_,_,_,_,part.types,Index.Good.none,visit,hit.1,fun empty => hit.2 (by rwa [same])⟩

/-- If the receiver left the watched slot empty, retain its exact value, index
bound and argument trace. Dispatch can force implementation headers
even when the method has no arguments. -/
def AfterReceiver (u : Nat) (t : Span) (d : Nat) (b z : St)
    (x : Expr) (f : Ident) (args : List Arg) : Prop :=
  ∃ a r, (Check.exprAt d x none).run b = .ok (r,a) ∧
    Valid a ∧ Index.Good (extent a) r ∧ Pass.Progress true b a ∧
    Written u t a z ∧ Arguments.TraceAt f.span args a z

private theorem splitReceiver (hit : Written u t b z) (valid : Valid b)
    (trace : ∃ a r, (Check.exprAt d x none).run b = .ok (r,a) ∧
      Arguments.TraceAt f.span args a z) :
    ChildWrite u t b z (.mk (.method x f args) s) x ∨ AfterReceiver u t d b z x f args := by
  obtain ⟨a,r,recv,tail⟩ := trace
  rcases hit.cut a with early | later
  · have part := NamedDispatch.NameSlice.receiver (s := s) (x := x) (f := f) valid tail
    obtain ⟨_,visit⟩ := ValueRun.full recv
    exact .inl ⟨_,_,_,_,part.types,Index.Good.none,visit,early⟩
  obtain ⟨_,ready,good⟩ := (Index.step d).exprAt _ _ Index.Good.none
    (Index.Extent.refl _) valid recv
  exact .inr ⟨a,r,recv,ready,good,((Pass.step d).exprAt _ _).progress recv,later,tail⟩

theorem Written.methodReceiver (hit : Written u t b z) (valid : Valid b)
    (body : (Check.exprBodyAt (d+2) (.mk (.method x f args) s) w).run b = .ok (v,z)) :
    ChildWrite u t b z (.mk (.method x f args) s) x ∨ AfterReceiver u t d b z x f args := by
  rw [Check.exprBodyAt.eq_def] at body
  dsimp only [Expr.k] at body
  exact splitReceiver hit valid (Arguments.methodAt body valid)

theorem Written.actionReceiver {call} (hit : Written u t b z) (valid : Valid b)
    (run : (Check.actionCallAt (d+1) (.mk (.method x f args) s)).run b = .ok (some call,z)) :
    ChildWrite u t b z (.mk (.method x f args) s) x ∨ AfterReceiver u t d b z x f args :=
  splitReceiver hit valid (ActionPredicate.methodTrace run valid)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Early
