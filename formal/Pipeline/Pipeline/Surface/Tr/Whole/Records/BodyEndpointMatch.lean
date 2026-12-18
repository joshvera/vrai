import Pipeline.Surface.Tr.Whole.Records.BodyEndpointIf

/-! F0019, #440. A match in a computed range bound can infer its
result from a later arm. Follow the scheduled visits through their
pattern scopes and the final exhaustiveness check. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory
open BodyHistory.Index (extent TypeTrail Good Bound)
open BodyLimits (ScanCx)

variable {cut : Check.St} {c sc : ScanCx} {d : Nat} {b a z : St} {t : Check.Ty}
  {x : Expr} {xs : List Arm} {s : Span}

theorem ValueArms.Steps.calls (steps : ValueArms.Steps sc d t b xs a)
    (finish : ValueArms.Finish a z) : Pass.CallFrame b z := by
  obtain ⟨_,_,_,done⟩ := finish
  exact steps.progress.toEffect.calls.trans
    ((Pass.Safe.exhaustive _ _ _).run (b := true) done).calls

/-- The suffix protects the current body's slots. The next arm starts
after leaving the current pattern scope, with the same recording owner. -/
theorem ValueArms.Steps.endpoints (steps : ValueArms.Steps sc d t b xs a)
    (finish : ValueArms.Finish a z) (valid : Index.State (extent b) b)
    (ty : Good (extent b) t) :
    TypeTrail b z ∧ (EndpointRegion c cut b z →
      ∀ {p e loc}, Arm.mk p e loc ∈ xs → EndpointValue c cut e) := by
  induction steps with
  | nil =>
    obtain ⟨_,_,_,done⟩ := finish
    have le := (Index.Safe.exhaustive _ _ _ (Index.Extent.refl _) valid done).1
    exact ⟨Index.Extent.trail le,by simp⟩
  | cons head rest ih =>
    cases head with
    | arm enter pat body leave mid dest _ =>
      obtain ⟨lo,start,_⟩ := Index.Safe.enter (Index.Extent.refl _) valid enter
      obtain ⟨step,_,_⟩ := (Index.step d).patternAt _ _ none (Bound.more lo ty) Good.none
        (Index.Extent.refl _) start pat
      obtain ⟨checked,after,_⟩ := (Index.step d).exprAt _ _ dest (Index.Extent.refl _) mid body
      obtain ⟨hi,next,_⟩ := Index.Safe.leave (Index.Extent.refl _) after leave
      have grow := Index.Extent.trans (Index.Extent.trans lo step) (Index.Extent.trans checked hi)
      obtain ⟨later,others⟩ := ih finish next (Bound.more grow ty)
      refine ⟨(Index.Extent.trail grow).trans later,?_⟩
      intro reg p e loc hit
      have pre := (Pass.Safe.enter.progress (b := true) enter).trans
        (((Pass.step d).patternAt _ _ _).progress pat)
      have inside := reg.after pre (PathVisit.inactiveOwner fun {_} _ h =>
        ((Slots.step d).patternAt _ _ _ (Slots.Safe.enter h enter).1 pat).1) mid
      rcases List.mem_cons.mp hit with eq | more
      · cases eq
        exact (inside.before ((Index.Extent.trail hi).trans later)
          ((Pass.Safe.leave.run (b := true) leave).calls.trans (rest.calls finish))).full body dest
      have exit := (((Pass.step d).exprAt _ _).progress (b := true) body).trans
        (Pass.Safe.leave.progress leave)
      have owner := PathVisit.exprOwner body
      cases leave
      exact others (inside.after exit owner next) more

/-- At the match exit we need only the local declaration tables.
Carry expression slots from there to the final endpoint recording
using the enclosing region, even during declaration checking. -/
theorem EndpointRegion.matchVisits {w v} (reg : EndpointRegion c cut b z)
    (body : (Check.exprBodyAt (d+1) (.mk (.match_ x xs) s) w).run b = .ok (v,z))
    (dest : Good (extent b) w) :
    ∃ sv u, (Check.exprAt d x none).run b = .ok (sv,u) ∧ EndpointRegion c cut b u ∧
      ∀ {p e loc}, Arm.mk p e loc ∈ xs → EndpointValue c cut e ∧
        ValueArms.Visit {c with st := z} d sv.ty p e := by
  obtain ⟨_,_,_,_,first,_,plan,_,all,⟨_,steps,finish⟩,visits⟩ :=
    ValueArms.ordered (c := {c with st := z}) body reg.valid dest reg.home (.refl _)
  obtain ⟨_,mid,sv⟩ := (Index.step d).exprAt _ none Good.none (Index.Extent.refl _) reg.valid first
  obtain ⟨le,start,_⟩ := plan.valid mid
  obtain ⟨trail,arms⟩ := steps.endpoints (c := c) (cut := cut) finish start (Bound.more le (Good.val sv))
  refine ⟨_,_,first,reg.before ((Index.Extent.trail le).trans trail)
    (plan.interval.1.toEffect.calls.trans (steps.calls finish)),?_⟩
  intro p e loc hit
  have input := reg.after (((Pass.step d).exprAt _ _).progress first) (PathVisit.exprOwner first) mid
  have enter := input.after plan.interval.1
    (PathVisit.inactiveOwner fun {_} _ h => plan.interval.2 h) start
  obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp hit
  have lt := (List.getElem?_eq_some_iff.mp atIndex).choose
  refine ⟨arms (p := p) (loc := loc) enter (List.mem_map.mpr ⟨i,(all i).mpr lt,?_⟩),
    visits i p e loc atIndex⟩
  simp only [List.getElem!_eq_getElem?_getD,atIndex,Option.getD_some]

theorem EndpointValue.matching (seen : EndpointValue c cut (.mk (.match_ x xs) s)) :
    EndpointValue c cut x ∧ ∀ {p e loc}, Arm.mk p e loc ∈ xs → EndpointValue c cut e := by
  obtain ⟨_,_,_,_,_,body,dest,reg⟩ := seen.body
  obtain ⟨_,_,first,child,arms⟩ := reg.matchVisits body dest
  exact ⟨child.full first Good.none,fun hit => (arms hit).1⟩

/-- With no expectation, the scrutinee result is the intrinsic type.
A later visit to its slot can still narrow an integer to Nat. -/
theorem EndpointRegion.inferredType {g m v} (reg : EndpointRegion c cut b z)
    (run : (Check.exprAt d x none).run b = .ok (v,z))
    (hc : Check.checkModel g m true = .ok c.st) (ok : BodyLimits.site c x.sp = .ok ()) :
    Index.Agrees v.ty (BodyLimits.typed c x.sp) := by
  obtain ⟨_,_,_,rfl,trace⟩ := BodyExpr.traceExpr run
  rw [trace.resultEq]
  exact reg.agreement ⟨_,.inl run⟩ hc ok trace.body

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
