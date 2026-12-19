import Pipeline.Surface.Tr.Whole.Records.BodyEndpointCallWrite

/-! F0019, #440. Action predicates visit a probe without stamping the
action expression. Only steps_to checks a target after that probe. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Early
open _root_.Surface BodyHistory
open _root_.Surface.Check (St V)
open BodyStmt.Calls (CallSite probeWrite)

variable {b a z : St} {u d : Nat} {s sp t : Span} {p : _root_.Surface.Path}
  {w : Option Check.Ty} {v : V} {args : List Arg} {x root : Expr}

/-- A direct probe can only write a type when the lookup succeeds
and the checker enters an actual argument. -/
theorem Written.directProbe {call} (hit : Written u t b z) (valid : Valid b)
    (run : (Check.actionCallAt (d+1) (.mk (.call (.mk (.path p) sp) args) s)).run b =
      .ok (call,z)) :
    call.isSome = true ∧ ∃ y ∈ Arguments.values args,
      ChildWrite u t b z (.mk (.call (.mk (.path p) sp) args) s) y := by
  rcases ActionPredicate.directSchedule run valid with ⟨_,same⟩ | ⟨selected,schedule⟩
  · exact (hit.changed same).elim
  rcases hit.arguments valid (.refl _) schedule with bad | ⟨_,_,before,ok,ord,write,after⟩
  · exact False.elim bad
  exact ⟨selected,write.callArgument before.progress (fun _ h => before.safe h) ok ord after⟩

/-- Retain the edge to the receiver or argument of the probed action.
Its interval is relative to the enclosing predicate, including any
subsequent target visit. -/
def ProbeWrite (u : Nat) (t : Span) (d : Nat) (b z : St) (root x : Expr) : Prop :=
  Source u t b d ∨ RegistrationWrite u t d b ∨
    ∃ loc recv args y, CallSite x loc recv args ∧
      (recv = some y ∨ y ∈ Arguments.values args) ∧ ChildWrite u t b z root y

theorem Written.probeUnder {call} (hit : Written u t b a)
    (run : (Check.actionCallAt (d+1) x).run b = .ok (some call,a))
    (part : StatementSlot.Slice b z root b a x) : ProbeWrite u t d b z root x := by
  obtain ⟨_,_,_,_,_,site,_⟩ := probeWrite run
  cases site with
  | direct =>
    obtain ⟨_,y,mem,write⟩ := hit.directProbe part.valid run
    exact .inr (.inr ⟨_,_,_,y,.direct,.inr mem,write.under part⟩)
  | generic =>
    rcases hit.genericProbe part.valid run with origin | reg | ⟨_,y,mem,write⟩
    · exact .inl origin
    · exact .inr (.inl reg)
    exact .inr (.inr ⟨_,_,_,y,.generic,.inr mem,write.under part⟩)
  | method =>
    rcases hit.actionMethod part.valid run with recv | reg | ⟨_,y,mem,write⟩
    · exact .inr (.inr ⟨_,_,_,_,.method,.inl rfl,recv.under part⟩)
    · exact .inr (.inl reg)
    exact .inr (.inr ⟨_,_,_,y,.method,.inr mem,write.under part⟩)

private theorem beforeRef {key} (hit : Written u t b z)
    (last : (Check.addRef key).run a = .ok ((),z)) : Written u t b a := by
  have same : z.tyAt = a.tyAt := Safe.addRef (r := a) _ rfl last
  exact ⟨hit.1,fun empty => hit.2 (by rwa [same])⟩

theorem Written.enabledInputs (hit : Written u t b z) (valid : Valid b)
    (name : Check.pathText p = "enabled")
    (body : (Check.exprBodyAt (d+3) (.mk (.call (.mk (.path p) sp) args) s) w).run b = .ok (v,z)) :
    ∃ id x, args = [.mk id x] ∧
      ProbeWrite u t d b z (.mk (.call (.mk (.path p) sp) args) s) x := by
  rw [Check.exprBodyAt.eq_def] at body
  dsimp only [Expr.k] at body
  obtain ⟨id,x,_,_,rfl,probe,last⟩ := ActionPredicate.enabled name body
  exact ⟨id,x,rfl,(beforeRef hit last).probeUnder probe
    (ActionPredicate.enabledWindow valid last).slice⟩

/-- Cut at the probe exit, before the target is checked. If both
checks visit the same slot, its first write belongs to the probe. -/
theorem Written.stepsInputs (hit : Written u t b z) (valid : Valid b)
    (name : Check.pathText p = "steps_to")
    (body : (Check.exprBodyAt (d+3) (.mk (.call (.mk (.path p) sp) args) s) w).run b = .ok (v,z)) :
    ∃ id x other y, args = [.mk id x,.mk other y] ∧
      (ProbeWrite u t d b z (.mk (.call (.mk (.path p) sp) args) s) x ∨
       ChildWrite u t b z (.mk (.call (.mk (.path p) sp) args) s) y) := by
  rw [Check.exprBodyAt.eq_def] at body
  dsimp only [Expr.k] at body
  obtain ⟨id,x,other,y,_,mid,_,_,rfl,probe,target,last⟩ := ActionPredicate.steps name body
  obtain ⟨left,right,dest⟩ := ActionPredicate.stepsWindows (p := p) (sp := sp) (s := s)
    (id := id) (other := other) valid probe target last
  refine ⟨id,x,other,y,rfl,?_⟩
  rcases (beforeRef hit last).cut mid with early | late
  · exact .inl (early.probeUnder probe left.slice)
  obtain ⟨_,visit⟩ := ValueRun.full target
  exact .inr ⟨_,_,_,_,right.slice,dest,visit,late⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Early
