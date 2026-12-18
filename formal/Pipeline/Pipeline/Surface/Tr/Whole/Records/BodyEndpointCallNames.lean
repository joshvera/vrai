import Pipeline.Surface.Tr.Whole.Records.BodyEndpointReceiverNames
import Pipeline.Surface.Tr.Whole.Records.BodyNameProbe

/-! F0019, #440. Use the first writer's resolution history to
distinguish a named argument from an action probe. A probe itself
has no value slot. Only its receiver, actuals and target are values. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface NamedDispatch BodyHistory
open BodyLimits (ScanCx RequestRoots roots)
open BodyLimits.Failure (CallForm)
open StatementSlot (BlockTarget)

variable {g : Graph} {m : String} {c : ScanCx} {rs : RequestRoots c.st}
  {e x y : Expr} {s sp : Span} {kind : ExprKind} {args : List Arg} {p : _root_.Surface.Path}
  {n i j k : Nat} {err : BodyLimits.Problem} {child leaf : Child}

/-- A child can finish before its siblings. Keep the enclosing exit
fixed while moving the start of the region up to the child's entry. -/
def NameSource (c : ScanCx) (e : Expr) : Prop :=
  ∃ d b w z t, ValueRun d b e w z ∧ Index.Good (Index.extent b) w ∧
    EndpointRegion c c.st b t ∧ Pass.During z t

theorem NameSource.descend (source : NameSource c e) (visit : ChildVisit e x) : NameSource c x := by
  obtain ⟨_,_,_,_,_,run,good,reg,post⟩ := source
  obtain ⟨_,_,_,_,part,dest,hit⟩ := visit.value run reg.valid good
  exact ⟨_,_,_,_,_,hit,dest,reg.after part.types.pre part.types.owner part.types.valid,
    part.types.post.trans post⟩

theorem NameSource.input (source : NameSource c e) : NameInput e := by
  obtain ⟨_,_,_,_,_,run,good,reg,_⟩ := source
  exact NameInput.ofRun run reg.valid good

theorem NameSource.named (source : NameSource c (.mk (.call x args) s))
    (hc : Check.checkModel g m true = .ok c.st)
    (plain : ¬ ActionPredicate.Form (.call x args))
    (edge : ChildEdge i (.job c n (.value (.mk (.call x args) s))) k child)
    (path : ChildPath k child j leaf) (gap : Frontier err j leaf) :
    CallInput c (.mk (.call x args) s) k child j leaf := by
  obtain ⟨_,_,_,z,_,run,_,reg,post⟩ := source
  have route : ∃ p, Requirements.NamedChild c p args child ∧
      ∀ {name y}, Arg.mk name y ∈ args → ChildVisit (.mk (.call x args) s) y := by
    cases ValueRecording.callForm run plain with
    | ordinary enabled steps =>
      exact ⟨_,(Arguments.edgeOf enabled steps edge).2,fun hit => ChildVisit.namedArgument enabled steps hit⟩
    | specialized =>
      obtain ⟨pre,same⟩ := run.progressOwner
      obtain ⟨owner,mode⟩ := Prod.mk.inj same
      have free : (z.inMono || z.synthetic) = false → NoOverlap c z := by
        intro off pos _
        obtain ⟨history⟩ := checkedHistory hc
        rw [reg.ordinary (mode.symm.trans off)]
        exact (Slots.emptyKey history pos.1 ⟨pos.2.1,pos.2.2⟩).2.owner pos
      have target := Specialized.targetAfter (c := c) run reg.home
        (post.resolutions.trans reg.later.resolutions) (pre.record.trans reg.active)
        (fun on => owner.trans (reg.owner (mode.symm.trans on))) free
      exact ⟨_,(Specialized.targetEdge target edge).2,fun hit => ChildVisit.specializedArgument hit⟩
  obtain ⟨_,step,recorded⟩ := route
  cases step with
  | actual hit =>
    obtain ⟨_,_,_,arg,tail⟩ := hit.value path gap
    exact .inr ⟨_,_,recorded arg,tail⟩
  | value arg => exact .inr ⟨_,_,recorded arg,path⟩
  | body _ target => exact .inl (.body target)

open ActionPredicate

theorem NameSource.noFallback (origin : OriginFrom (NameSource c) x)
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (miss : BodyLimits.Failure.boundKey c x = none ∧ ∀ s, ¬ BodyLimits.Failure.Collision c x s) :
    False := by
  obtain ⟨_,_,_,_,_,pred,_,_,_,_,_,run,_,reg,post⟩ := origin
  obtain ⟨effect,same⟩ := run.progressOwner
  obtain ⟨key,mode⟩ := Prod.mk.inj same
  obtain ⟨history⟩ := checkedHistory hc
  obtain ⟨_,_,_,_,_,_,site,sig,read,_⟩ :=
    predicateSignature (c := c) pred run (post.calls.trans reg.calls) history selected
  exact noFallbackOfAction site sig (read reg.home (post.resolutions.trans reg.later.resolutions)
    (effect.record.trans reg.active) (fun h => key.trans (reg.owner (mode.symm.trans h)))
    (fun h => reg.ordinary (mode.symm.trans h))) miss

def ProbeInput (root x : Expr) : Prop :=
  (∃ d b a call, (Check.actionCallAt d x).run b = .ok (some call,a)) ∧
  ∀ {d b w v z}, Index.State (Index.extent b) b →
    (Check.exprBodyAt (d+1) root w).run b = .ok (v,z) → ProbeSlice b z root x

theorem ProbeInput.inputs {pos recv} (probe : ProbeInput e x) (form : CallForm x pos recv args) :
    (∀ {a}, recv = some a → ChildVisit e a) ∧
    (∀ {id y}, Arg.mk id y ∈ args → ChildVisit e y) := by
  constructor
  · intro a eq _ _ _ _ _ valid _ body
    obtain ⟨_,_,_,run,slice⟩ := probe.2 valid body
    exact ((NamePiece.probeInputs valid run form).1 eq).under slice
  intro id y hit _ _ _ _ _ valid _ body
  obtain ⟨_,_,_,run,slice⟩ := probe.2 valid body
  exact ((NamePiece.probeInputs valid run form).2 hit).under slice

theorem NameInput.enabled (input : NameInput (.mk (.call (.mk (.path p) sp) args) s))
    (en : Check.pathText p = "enabled") :
    ∃ id x, args = [.mk id x] ∧ ProbeInput (.mk (.call (.mk (.path p) sp) args) s) x := by
  obtain ⟨_,_,_,_,_,valid,_,body⟩ := input
  obtain ⟨_,_,rfl,_,_,_,probe,_⟩ := ProbeSlice.enabled valid body en
  refine ⟨_,_,rfl,⟨_,_,_,_,probe⟩,?_⟩
  intro _ _ _ _ _ ok arg
  obtain ⟨_,_,eq,part⟩ := ProbeSlice.enabled ok arg en
  cases eq
  exact part

theorem NameInput.stepsTo (input : NameInput (.mk (.call (.mk (.path p) sp) args) s))
    (st : Check.pathText p = "steps_to") :
    ∃ id x other y, args = [.mk id x,.mk other y] ∧
      ProbeInput (.mk (.call (.mk (.path p) sp) args) s) x ∧
      ChildVisit (.mk (.call (.mk (.path p) sp) args) s) y := by
  obtain ⟨_,_,_,_,_,valid,_,body⟩ := input
  obtain ⟨_,_,_,_,rfl,⟨_,_,_,probe,_⟩,_⟩ := ProbeSlice.stepsTo valid body st
  refine ⟨_,_,_,_,rfl,⟨⟨_,_,_,_,probe⟩,?_⟩,?_⟩
  · intro _ _ _ _ _ ok arg
    obtain ⟨_,_,_,_,eq,part,_⟩ := ProbeSlice.stepsTo ok arg st
    cases eq
    exact part
  intro _ _ _ _ _ ok _ arg
  obtain ⟨_,_,_,_,eq,_,target⟩ := ProbeSlice.stepsTo ok arg st
  cases eq
  exact target

/-- A named call and an action probe both enter the caller's
arguments or a different body. The probe costs an extra edge. -/
def NameCall (c : ScanCx) (e : Expr) (i j : Nat) (leaf : Child) : Prop :=
  (∃ k f y, k < i ∧ ChildVisit e y ∧ ChildPath k (.job c f (.value y)) j leaf) ∨
  ∃ k child, k < i ∧ BlockTarget c.st child ∧ ChildPath k child j leaf

theorem NameSource.call (source : NameSource c (.mk (.call x args) s))
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (edge : ChildEdge (k+1) (.job c n (.value (.mk (.call x args) s))) k child)
    (path : ChildPath k child j leaf) (gap : Frontier err j leaf) :
    NameCall c (.mk (.call x args) s) (k+1) j leaf := by
  by_cases form : ActionPredicate.Form (.call x args)
  case neg =>
    rcases source.named hc form edge path gap with body | ⟨_,_,visit,tail⟩
    · exact .inr ⟨_,_,Nat.lt_succ_self _,body,path⟩
    exact .inl ⟨_,_,_,Nat.lt_succ_self _,visit,tail⟩
  cases form with
  | predicate name =>
    obtain ⟨_,_,_,lt,step⟩ := routeFrom name source source.input.enabled source.input.stepsTo
      (.down edge path) gap
    rcases step with ⟨origin,probe,tail⟩ | ⟨hit,tail⟩
    · obtain ⟨_,_,_,_,run⟩ := probe.1
      obtain ⟨_,_,_,rfl,rfl,dispatch,rest⟩ := dispatchOf run tail gap
      have smaller := Nat.lt_of_succ_lt lt
      rcases followInputs (fun form => probe.inputs form) dispatch rest gap with
        ⟨miss,_⟩ | ⟨_,_,visit,more⟩ | ⟨_,_,_,target,more⟩
      · exact (NameSource.noFallback origin hc selected miss).elim
      · exact .inl ⟨_,_,_,smaller,visit,more⟩
      exact .inr ⟨_,_,smaller,.body target,more⟩
    exact .inl ⟨_,_,_,lt,hit,tail⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
