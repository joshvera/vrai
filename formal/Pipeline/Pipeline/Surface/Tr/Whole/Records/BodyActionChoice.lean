import Pipeline.Surface.Tr.Whole.Records.BodyActionRandom
import Pipeline.Surface.Tr.Whole.Records.BodyBinderLookup

/-! F0019, #440. An any expression checks all domains in a shared
scope before visiting its action block or each of its alternatives.
Recover the checker state at the selected child in that same order. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory BodyHistory.Slots Arguments BinderVisit
open BodyLimits (ScanCx)
open BodyLimits.Occurrence (Node add)
local notation "walk" => BodyLimits.Occurrence.visit

variable {c : ScanCx} {d : Nat} {r : Check.Ty} {b a u z : St} {xs ls rs : List Expr}
  {x : Expr} {s : Span} {bs : List Binder} {body : AnyBody} {block : _root_.Surface.Block}

theorem BinderVisit.Segment.append {ns ms} (left : Segment b ns a) (right : Segment a ms z) :
    Segment b (ns ++ ms) z :=
  ⟨left.progress.trans right.progress,fun off h =>
    right.safe (fun n i => off n (List.mem_append_right _ i))
      (left.safe (fun n i => off n (List.mem_append_left _ i)) h)⟩

namespace Choices

inductive Arms (d : Nat) (r : Check.Ty) : St → List Expr → St → Prop where
  | nil {b : St} : Arms d r b [] b
  | cons {b a z : St} {x : Expr} {xs : List Expr}
      (visit : (Check.stepBranchAt d x r).run b = .ok ((),a))
      (rest : Arms d r a xs z) : Arms d r b (x :: xs) z

inductive Body (d : Nat) (r : Check.Ty) : St → AnyBody → St → Prop where
  | block {b z : St} {t} (run : (Check.stepBlockAt d t r).run b = .ok ((),z)) :
      Body d r b (.block t) z
  | arms {b z : St} {es} (steps : Arms d r b es z) : Body d r b (.arms es) z

def nodes : AnyBody → List Node
  | .block t => [.block t]
  | .arms es => es.map Node.expr

theorem walks (m : Nat) : walk (m+1) (.expr (.mk (.any bs body) s)) =
    (do add .expression s; (inputs bs ++ nodes body).forM (walk m)) := by
  cases body <;> rw [BodyLimits.Occurrence.visit] <;>
    simp [nodes,inputs,List.forM_append,List.forM_map]

theorem Arms.segment (steps : Arms d r b xs z) : Segment b (xs.map Node.expr) z := by
  induction steps with
  | nil => exact ⟨.refl _,fun _ h => h⟩
  | cons visit _ ih =>
    refine ⟨(((Pass.step d).stepBranchAt _ _).progress visit).trans ih.progress,?_⟩
    intro k m off start
    have good := child.expr (d := m) (off _ List.mem_cons_self)
    exact ih.safe (m := m) (fun _ i => off _ (.tail _ i))
      (((Slots.step d).stepBranchAt _ _ good start visit).1)

theorem Body.segment (run : Body d r b body z) : Segment b (nodes body) z := by
  cases run with
  | arms steps => exact steps.segment
  | block visit =>
    refine ⟨((Pass.step d).stepBlockAt _ _).progress visit,?_⟩
    intro k m off start
    exact ((Slots.step d).stepBlockAt _ _ (child.block (d := m) (off _ List.mem_cons_self))
      start visit).1

theorem Arms.select (steps : Arms d r b (ls ++ x :: rs) z)
    (valid : Index.State (Index.extent b) b) (ret : Index.Good (Index.extent b) r) :
    ∃ h t, Arms d r b ls h ∧ (Check.stepBranchAt d x r).run h = .ok ((),t) ∧
      Arms d r t rs z ∧ Index.State (Index.extent h) h ∧ Index.Good (Index.extent h) r := by
  induction ls generalizing b with
  | nil =>
    cases steps with
    | cons hit rest => exact ⟨_,_,.nil,hit,rest,valid,ret⟩
  | cons _ _ ih =>
    cases steps with
    | cons first rest =>
      obtain ⟨le,mid,_⟩ := (Index.step d).stepBranchAt _ _ ret (Index.Extent.refl _) valid first
      obtain ⟨_,_,pre,hit,post,start,dest⟩ := ih rest mid (Index.Bound.more le ret)
      exact ⟨_,_,.cons first pre,hit,post,start,dest⟩

private theorem armsRun (run : (forIn xs PUnit.unit fun e _ => do
    Check.stepBranchAt d e r
    return ForInStep.yield PUnit.unit).run b = .ok (PUnit.unit,z)) : Arms d r b xs z := by
  induction xs generalizing b with
  | nil => cases run; exact .nil
  | cons x xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨_,_,head,tail⟩ := bindRun run
    obtain ⟨_,_,first,last⟩ := bindRun head
    cases last
    exact .cons first (ih tail)

theorem checked (run : (Check.stepAt (d+1) (.mk (.any bs body) s) r).run b = .ok ((),z)) :
    ∃ u a v out, Check.enter.run b = .ok ((),u) ∧
      (Check.bindersAt d bs false).run u = .ok (out,a) ∧ Body d r a body v ∧
      Check.leave.run v = .ok ((),z) := by
  rw [Check.stepAt.eq_def] at run
  dsimp only [Expr.k] at run
  obtain ⟨_,_,enter,inside,leave⟩ := scopeRun run
  obtain ⟨_,_,domains,rest⟩ := bindRun inside
  refine ⟨_,_,_,_,enter,domains,?_,leave⟩
  cases body with
  | block => exact .block rest
  | arms =>
    obtain ⟨⟨⟩,_,loop,last⟩ := bindRun rest
    cases last
    exact .arms (armsRun loop)

def Trace (c : ScanCx) (bs : List Binder) (body : AnyBody) (s : Span) :=
  ∃ d r b a z out, (Check.bindersAt d bs false).run b = .ok (out,a) ∧ Body d r a body z ∧
    ProbeScope c b ∧ Index.Good (Index.extent b) r ∧
    Conditions.Region c b z (.expr (.mk (.any bs body) s))

theorem trace (slot : ActionSlot c (.mk (.any bs body) s)) : Trace c bs body s := by
  obtain ⟨_,_,_,_,run,scope,ret,reg⟩ := slot
  obtain ⟨_,_,_,_,enter,domains,visit,leave⟩ := checked run
  obtain ⟨le,valid,_⟩ := Index.Safe.enter (Index.Extent.refl _) reg.valid enter
  have start := Pass.Safe.enter.progress (b := true) enter
  have finish := Pass.Safe.leave.progress (b := true) leave
  refine ⟨_,_,_,_,_,_,domains,visit,scope.move start.toEffect (by cases enter; rfl),
    Index.Bound.more le ret,reg.registry,reg.ready,valid,start.cur.trans reg.home,
    finish.during.trans reg.tables,?_⟩
  intro y w site
  refine reg.keep (x := y) ⟨site.later.trans finish.during,site.cost,?_⟩ (by simp)
  intro mode n k h active room
  obtain ⟨held,hit⟩ := site.protect (n := n) (Safe.enter h enter).1 (start.record.trans active) room
  exact ⟨(Safe.leave held leave).1,hit⟩

theorem Trace.domain {q pos} (ok : Trace c bs body s)
    (mem : Binder.mk q (.in_ x) pos ∈ bs) : ValueRecording c x := by
  obtain ⟨_,_,_,_,_,_,domains,visit,_,_,reg⟩ := ok
  have order := BinderVisit.binders reg.valid domains
  have hit := List.mem_map_of_mem (f := Node.binder) mem
  obtain ⟨ls,rs,eq⟩ := List.mem_iff_append.mp hit
  change inputs bs = _ at eq
  rw [eq] at order
  obtain ⟨_,_,pre,step,post⟩ := order.select
  obtain ⟨_,_,_,run,valid,want⟩ := step.extract .domain
  have perm : (inputs bs ++ nodes body).Perm
      ((ls ++ Node.binder (.mk q (.in_ x) pos) :: (rs ++ nodes body)) ++ []) := by
    simp [eq]
  have part := pre.segment.window (post.segment.append visit.segment) valid .domain perm
    (walks (s := s))
  exact (part.region reg).value run want

theorem Trace.outcome (ok : Trace c bs (.block block) s) : ActionBlock c block := by
  obtain ⟨d,r,b,a,z,_,domains,body,scope,ret,reg⟩ := ok
  cases body with
  | block run =>
    obtain ⟨le,valid,_⟩ := (Index.step d).bindersAt _ _ (Index.Extent.refl _) reg.valid domains
    have pre := (BinderVisit.binders reg.valid domains).segment
    have post : Segment z [] z := ⟨.refl _,fun _ h => h⟩
    have part := pre.window post valid (.block (t := block)) (extra := []) (by simp [nodes])
      (walks (s := s) (body := .block block) (bs := bs))
    exact ⟨_,_,_,_,run,scope.move part.pre.toEffect (PathVisit.inactiveOwner part.inactive),
      Index.Bound.more le ret,part.region reg⟩

theorem Trace.arm (ok : Trace c bs (.arms xs) s) (mem : x ∈ xs) : ActionSlot c x := by
  obtain ⟨d,r,b,a,z,_,domains,body,scope,ret,reg⟩ := ok
  cases body with
  | arms steps =>
    obtain ⟨le,valid,_⟩ := (Index.step d).bindersAt _ _ (Index.Extent.refl _) reg.valid domains
    obtain ⟨ls,rs,eq⟩ := List.mem_iff_append.mp mem
    rw [eq] at steps
    obtain ⟨_,_,left,run,right,good,dest⟩ := steps.select valid (Index.Bound.more le ret)
    have pre := (BinderVisit.binders reg.valid domains).segment.append left.segment
    have perm : (inputs bs ++ nodes (.arms xs)).Perm
        (((inputs bs ++ ls.map Node.expr) ++ Node.expr x :: rs.map Node.expr) ++ []) := by
      simp [eq,nodes]
    have part := pre.window right.segment good .expr perm (walks (s := s))
    exact ActionSlot.ofBranch run (scope.move part.pre.toEffect (PathVisit.inactiveOwner part.inactive))
      dest (part.region reg)

theorem Trace.pick {i j n k binder keys vals child leaf err}
    (ok : Trace c bs body s) (hit : (binder,k) ∈ bs.zipIdx)
    (shape : BodyLimits.Failure.ChoiceMap binder keys vals) (edge : PickChild c n keys vals child)
    (path : ChildPath i child j leaf) (gap : Frontier err j leaf) :
    ∃ e f, ValueRecording c e ∧ ChildPath i (.job c f (.value e)) j leaf := by
  have mem := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hit)
  cases shape with
  | draw _ maps =>
    exact StatementSlot.picked (StatementSlot.mapInputs (ok.domain mem) maps) edge path gap

/-- A local missing record in an any action belongs to one of the
same four binder lookup classes as a quantifier. -/
theorem missing {p i n} (gap : Frontier p i (.job c n (.action (.mk (.any bs body) s)))) :
    ∃ loc, Located c loc p ∧ Requirements.BinderGap c bs loc := by
  cases gap with
  | action why =>
    cases why with
    | missing hit _ loc _ issue =>
      have mem := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hit)
      refine ⟨_,loc,?_⟩
      cases issue with
      | absent miss => exact .slot mem miss
      | shape read why => exact .layout mem read why
      | pattern read _ why => exact .pattern mem read why
    | missingBound hit read loc _ miss =>
      have mem := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hit)
      obtain ⟨_,_,_,order,absent⟩ := Sizing.missingSource _ _ _ _ miss
      exact ⟨_,loc,.bound mem read order absent⟩

end Choices

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
