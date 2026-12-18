import Pipeline.Surface.Tr.Whole.Records.BodyExprCoverage
import Pipeline.Surface.Tr.Whole.Records.BodyRecordValueSlot

/-! F0019, #440. Preserve an arm body's checked type at its own
recording address, including when a later source arm seeds inference. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory.Slots

variable {b u : St} {d : Nat} {xs : Arms} {e body : SExpr}
  {w : Option Check.Ty} {s : Span}

private theorem aroundArm {pre post i pat pos}
    (order : BodyExpr.armOrder xs b w (pre ++ i :: post))
    (hit : xs[i]! = .mk pat body pos) :
    xs.Perm ((pre.map fun j => xs[j]!) ++ .mk pat body pos :: (post.map fun j => xs[j]!)) := by
  have source : (List.range xs.length).map (fun j => xs[j]!) = xs := by
    apply List.ext_getElem (by simp)
    intro j h lt
    simp [List.getElem?_eq_getElem lt]
  simpa only [source,List.map_append,List.map_cons,hit] using
    order.perm.symm.map (fun j => xs[j]!)

private theorem keepPrefix {k : Focus} {t is hint}
    (pre : BodyExpr.Prefix d xs t b is w u hint)
    (away : Good k (is.map fun i => xs[i]!)) (h : State k b) : State k u := by
  induction pre with
  | nil => exact h
  | @cons _ _ _ _ _ i _ _ _ _ _ _ enter pattern run leave _ ih =>
    have one : Good k (BodyExpr.armBody xs[i]!) := by
      have ok : Good k xs[i]! := away _ List.mem_cons_self
      cases eq : xs[i]! with
      | mk => rw [eq] at ok; exact ok
    have ready := ((step d).patternAt _ _ _ (Safe.enter h enter).1 pattern).1
    have done := ((step d).exprAt _ _ one ready run).1
    exact ih (fun _ hit => away _ (List.mem_cons_of_mem _ hit)) (Safe.leave done leave).1

private theorem keepFollowing {k : Focus} {t target is rows}
    (steps : BodyExpr.ArmSteps d xs t target b is w u rows)
    (away : Good k (is.map fun i => xs[i]!)) (h : State k b) : State k u := by
  suffices ∃ hint, BodyExpr.Prefix d xs t b is w u hint from keepPrefix this.choose_spec away h
  clear away h
  induction steps with
  | nil => exact ⟨_,.nil⟩
  | cons enter pattern run leave _ _ ih =>
    obtain ⟨_,tail⟩ := ih
    exact ⟨_,.cons enter pattern run leave tail⟩

/-- The occurrence walk is in source order. Split it around the
selected checker row before protecting the write through the suffix. -/
theorem ValueSlot.arm {v a target pat m hint y out}
    (first : (Check.exprAt d e none).run b = .ok (v,u))
    (row : BodyExpr.RowAt d xs v.ty target u w pat body a m hint)
    (checked : (Check.exprAt d body hint).run m = .ok (y,out))
    (record : m.record = true) :
    ValueSlot body out (d+3) b (.mk (.match_ e xs) s) w := by
  have child := BodyExpr.Nested.here checked
  suffices nested : BodyExpr.Nested (d+3) b (.mk (.match_ e xs) s) w body out by
    refine ⟨nested.cost,?_⟩
    intro mode n v z k start active room run
    obtain ⟨held,snap⟩ := nested.keep (m := mode) (n := n) start active room run
    exact ⟨held,snap.1,d,hint,m,y,record,.inl checked⟩
  refine BodyExpr.During.viaValueRun (d := d+1) true
    (by rintro (_|i) s a miss <;> cases miss <;> rfl) ?_ ?_
  · intro n
    obtain ⟨_,_,_,_,_,order,_,hit,_⟩ := row.start
    exact (BodyLayout.ValueArms.separate (s := s) (x := e) (aroundArm order hit) child.cost).1
  intro n mode v z h active room run
  obtain ⟨_,_,scrut,plan⟩ := BodyExpr.matchRun run
  rw [first] at scrut
  cases scrut
  obtain ⟨_,_,_,_,_,_,_,_,_,order,pre,hit,enter,leave,after,finish⟩ := row.suffix plan checked
  obtain ⟨_,pattern⟩ := row.pattern
  obtain ⟨clear,⟨_,paid⟩,away⟩ :=
    (BodyLayout.ValueArms.separate (s := s) (x := e) (aroundArm order hit) child.cost).2 room
  obtain ⟨subject,before,_⟩ := away (k := focus mode body.sp) rfl
  obtain ⟨_,_,later⟩ := away (k := save (focus mode body.sp) out) rfl
  have start := keepPrefix pre before ((step d).exprAt _ _ subject h first).1
  have ready := ((step d).patternAt _ _ _ (Safe.enter start enter).1 pattern).1
  obtain ⟨held,snap⟩ := child.keep (m := mode) ready record paid checked
  have closed := keepFollowing after later (Safe.leave held leave).1
  exact ⟨(Safe.exhaustive _ _ _ closed finish).1,snap,fun _ => clear⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
