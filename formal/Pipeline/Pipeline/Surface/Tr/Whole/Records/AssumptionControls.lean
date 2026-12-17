import Pipeline.Surface.Tr.Whole.Records.AssumptionBlocks

/-! This adversarial grammar has a preservation proof, even for a block
that reads N. Test the actual coverage premise of both model theorems. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.Assumptions
open _root_.Surface

def Discard : ClosedGrammar := fun ds cs st r xs =>
  xs = [] ∧ ∃ ys, Scalar.Blocks ds cs st r ys

theorem discardPreserves : ClosedPreserves Discard Scalar.observe := by
  constructor
  intro ds cs st r xs h plain tables slots
  obtain ⟨rfl,ys,proof⟩ := h
  exact ⟨by simp [ConstantReads], (Scalar.preserves.block proof plain tables slots).2⟩

theorem rejectsDiscard {ds cs a p r uses} (mem : r ∈ a.roots)
    (required : sourceSites cs p.st r ≠ some []) :
    ¬ ValueCoverageA Discard p ds cs a uses := by
  intro v
  obtain ⟨xs,src,⟨rfl,_⟩,_⟩ := v.segment mem
  exact required src

/-- The shape of one() in whole_assumptions.spock. Any literal binding,
including a sibling for which the comparison is false, contributes a read. -/
theorem oneSites {cs : List Constants.Binding} {st : Check.St} {r : Occurrence}
    {x : Ident} {sp rhs eq outer value : Span} {b : Constants.Binding} {n : Int}
    (body : r.decl.body = .mk [] (.mk (.binary .eq (Constants.pathAt x sp)
      (.mk (.int 1) rhs)) eq) outer)
    (hit : BodyLimits.resolution (r.cx st) sp = .ok (some (.const x.text)))
    (slot : cs.find? (fun b => b.key == x.text) = some b)
    (lit : b.value = .mk (.int n) value) :
    sourceSites cs st r = some [⟨r.cx st,sp,b,994,.number n⟩] := by
  rw [sourceSites,body]
  simp only [Constants.pathAt,expressionSites,bindingSites,resolve,hit,Except.toOption,
    Option.join,id,Bind.bind,Option.bind,beq_self_eq_true,slot,lit]
  rfl

theorem rejectsOneOmission {ds uses} {cs : List Constants.Binding} {a : Request}
    {p : Input} {r : Occurrence} (mem : r ∈ a.roots)
    {x : Ident} {sp rhs eq outer value : Span} {b : Constants.Binding} {n : Int}
    (body : r.decl.body = .mk [] (.mk (.binary .eq (Constants.pathAt x sp)
      (.mk (.int 1) rhs)) eq) outer)
    (hit : BodyLimits.resolution (r.cx p.st) sp = .ok (some (.const x.text)))
    (slot : cs.find? (fun b => b.key == x.text) = some b)
    (lit : b.value = .mk (.int n) value) :
    ¬ ValueCoverageA Discard p ds cs a uses := by
  apply rejectsDiscard mem
  rw [oneSites body hit slot lit]
  simp

end Pipeline.Surface.Tr.Fragment.Whole.Records.Assumptions
