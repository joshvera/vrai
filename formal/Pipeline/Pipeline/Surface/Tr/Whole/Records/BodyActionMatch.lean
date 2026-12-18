import Pipeline.Surface.Tr.Whole.Records.BodyActionIf

/-! F0019, #440. A scanner arm selected by a flat probe or by an
ordered retry inherits its own stepBranchAt visit. The source walk
protects all descendants of that visit through the remaining arms. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots
open BodyLimits (ScanCx)

variable {c : ScanCx} {d : Nat} {r t : Check.Ty} {b a z : St} {x e : Expr}
  {s pos : Span} {xs ls rs : List Arm} {q : Pattern} {v : V}

namespace ActionArms

theorem Rows.progress (rows : Rows d t r b xs z) : Pass.Progress true b z := by
  induction rows with
  | nil => exact .refl _
  | cons enter pat body leave _ ih =>
    exact (Pass.Safe.enter.progress enter).trans
      ((((Pass.step d).patternAt _ _ _).progress pat).trans
        ((((Pass.step d).stepBranchAt _ _).progress body).trans
          ((Pass.Safe.leave.progress leave).trans ih)))

theorem Rows.safe {k : Focus} (rows : Rows d t r b xs z)
    (good : Good k xs) (start : State k b) : State k z := by
  induction rows with
  | nil => exact start
  | cons enter pat body leave _ ih =>
    have inner := (Safe.enter start enter).1
    have ready := ((step d).patternAt _ _ _ inner pat).1
    have after := ((step d).stepBranchAt _ _ (good _ List.mem_cons_self) ready body).1
    exact ih (fun _ hit => good _ (List.mem_cons_of_mem _ hit)) (Safe.leave after leave).1

theorem Rows.select (rows : Rows d t r b (ls ++ Arm.mk q e pos :: rs) z)
    (valid : Index.State (Index.extent b) b)
    (input : Index.Good (Index.extent b) t) (dest : Index.Good (Index.extent b) r) :
    ∃ u w, (Check.stepBranchAt d e r).run u = .ok ((),w) ∧
      Index.State (Index.extent u) u ∧ Index.Good (Index.extent u) r ∧
      Pass.Progress true b u ∧ Pass.During w z ∧
      (∀ {k : Focus}, Good k ls → State k b → State k u) ∧
      (∀ {k : Focus}, Good k rs → State k w → State k z) := by
  induction ls generalizing b with
  | nil =>
    cases rows with
    | cons enter pat body leave tail =>
      obtain ⟨i,h,_⟩ := Index.Safe.enter (Index.Extent.refl _) valid enter
      obtain ⟨j,m,_⟩ := (Index.step d).patternAt _ _ _ (Index.Bound.more i input)
        Index.Good.none (Index.Extent.refl _) h pat
      exact ⟨_,_,body,m,Index.Bound.more j (Index.Bound.more i dest),
        (Pass.Safe.enter.progress enter).trans (((Pass.step d).patternAt _ _ _).progress pat),
        ((Pass.Safe.leave.progress leave).trans tail.progress).during,
        fun _ start => ((step d).patternAt _ _ _ (Safe.enter start enter).1 pat).1,
        fun good held => tail.safe good (Safe.leave held leave).1⟩
  | cons row ls ih =>
    cases rows with
    | cons enter pat body leave tail =>
      rename_i sp _
      have head := Rows.cons (sp := sp) enter pat body leave (Rows.nil (d := d))
      obtain ⟨i,h,_⟩ := Index.Safe.enter (Index.Extent.refl _) valid enter
      obtain ⟨j,m,_⟩ := (Index.step d).patternAt _ _ _ (Index.Bound.more i input)
        Index.Good.none (Index.Extent.refl _) h pat
      have ret := Index.Bound.more j (Index.Bound.more i dest)
      obtain ⟨l,n,_⟩ := (Index.step d).stepBranchAt _ _ ret (Index.Extent.refl _) m body
      obtain ⟨p,g,_⟩ := Index.Safe.leave (Index.Extent.refl _) n leave
      have le := Index.Extent.trans (Index.Extent.trans i j) (Index.Extent.trans l p)
      obtain ⟨_,_,visit,safe,target,pre,post,left,right⟩ :=
        ih tail g (Index.Bound.more le input) (Index.Bound.more le dest)
      refine ⟨_,_,visit,safe,target,head.progress.trans pre,post,?_,right⟩
      intro k good start
      exact left (fun _ mem => good _ (List.mem_cons_of_mem _ mem))
        (head.safe (fun _ mem => good _ (by rw [List.mem_singleton.mp mem]; exact List.mem_cons_self)) start)

end ActionArms

theorem ActionSlot.scrutinee (ok : ActionSlot c (.mk (.match_ x xs) s)) :
    ValueRecording c x ∧ ∀ {p i n}, ¬ Frontier p i (.job c n (.action (.mk (.match_ x xs) s))) := by
  obtain ⟨d,b,r,z,run,scope,dest,reg⟩ := ok
  obtain ⟨v,u,_,_,first,_,_⟩ := ActionArms.ordered run
  have input : Operand.Region c b u x true := by
    refine ⟨reg.registry,reg.ready,reg.valid,reg.home,(MatchSlot.actionAfter run first).trans reg.tables,?_⟩
    intro y w site _
    refine reg.keep (x := y) ⟨site.later.trans (MatchSlot.actionAfter run first),
      fun _ => MatchSlot.costOf site.cost,?_⟩ (by simp)
    intro mode n k h active room
    cases n with
    | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
    | succ n =>
      obtain ⟨paid,arms,_⟩ := MatchSlot.separate (k := save k w) rfl site.cost room
      obtain ⟨held,hit⟩ := site.protect h active paid
      exact ⟨MatchSlot.action run first held arms,hit⟩
  refine ⟨input.checked first Index.Good.none,?_⟩
  intro p i n gap
  obtain ⟨_,_,other,_,miss⟩ := ActionArms.scrutineeGap reg.registry reg.ready run
    reg.valid dest reg.home reg.tables.toTables gap
  rw [first] at other
  cases other
  exact miss (MatchSlot.read first (input.keep (InsideValue.here first) (by simp)))

theorem ActionSlot.arm (ok : ActionSlot c (.mk (.match_ x xs) s))
    (mem : Arm.mk q e pos ∈ xs) : ActionSlot c e := by
  obtain ⟨d,b,r,z,run,scope,dest,reg⟩ := ok
  obtain ⟨v,u,w,_,first,rows,finish⟩ := ActionArms.ordered run
  obtain ⟨le,mid,val⟩ := (Index.step d).exprAt _ none Index.Good.none (Index.Extent.refl _) reg.valid first
  obtain ⟨ls,rs,eq⟩ := List.mem_iff_append.mp mem
  rw [eq] at rows
  obtain ⟨a,h,visit,valid,ret,pre,post,left,right⟩ :=
    rows.select mid (Index.Good.val val) (Index.Bound.more le dest)
  have input := Operand.interval first Index.Good.none
  have prior := input.progress.trans pre
  have owner := PathVisit.inactiveOwner (b := b) (z := a) fun {k} off start => by
    have unused : Good k ls := by
      intro arm _; cases arm; exact Or.inr (fun on => (off on).elim)
    exact left unused (input.safe (Or.inr (fun on => (off on).elim)) start)
  have later := post.trans ((Pass.Safe.exhaustive _ _ _).progress (b := true) finish).during
  apply ActionSlot.ofBranch visit (scope.move prior.toEffect owner) ret
  refine ⟨reg.registry,reg.ready,valid,prior.cur.trans reg.home,later.trans reg.tables,?_⟩
  intro y loc site
  have cut := fun n => ValueArms.separate (n := n) (x := x) (s := s) (List.Perm.of_eq eq) site.cost
  refine reg.keep (x := y) ⟨site.later.trans later,fun n => (cut n).1,?_⟩ (by simp)
  intro mode n k start active room
  obtain ⟨_,⟨j,paid⟩,away⟩ := (cut n).2 room
  obtain ⟨good,before,_⟩ := away (k := k) rfl
  obtain ⟨held,hit⟩ := site.protect (n := j) (left before (input.safe good start))
    (prior.record.trans active) paid
  have after := right (away (k := save k loc) rfl).2.2 held
  exact ⟨(Safe.exhaustive _ _ _ after finish).1,hit⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
