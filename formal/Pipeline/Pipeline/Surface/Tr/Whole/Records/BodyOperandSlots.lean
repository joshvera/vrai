import Pipeline.Surface.Tr.Whole.Records.BodyPathWrite

/-! F0019, #440. Pass the selected recording to a child of a
two-operand computation. The checker may flatten the left subtree,
so an intermediate computation need not write a type of its own. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots
open BodyLimits (ScanCx)
local notation "walk" => BodyLimits.Occurrence.visit

namespace Operand
variable {b a z u : St} {l r e x : Expr} {d n : Nat}
  {v raw : V} {c : ScanCx} {want : Option Check.Ty}

/-- A proper child uses its own slot. Its enclosing node can still
record or narrow the result on the way out. -/
def Proper (e x : Expr) :=
  ∀ n, Room x.sp (walk n (.expr e)) 1 → e.sp ≠ x.sp

structure Interval (b z : St) (e : Expr) : Prop where
  progress : Pass.Progress true b z
  indices : Index.State (Index.extent b) b → Index.State (Index.extent z) z
  safe : ∀ {k}, Good k e → State k b → State k z

theorem interval (run : (Check.exprAt d e want).run b = .ok (v,z))
    (expect : Index.Good (Index.extent b) want) : Interval b z e := by
  refine ⟨((Pass.step d).exprAt _ _).progress run,fun h => ?_,fun good h => ?_⟩
  · exact ((Index.step d).exprAt _ _ expect (Index.Extent.refl _) h run).2.1
  · exact ((Slots.step d).exprAt _ _ good h run).1

inductive Pair : Expr → Expr → Expr → Prop where
  | binary {l r : Expr} {sp : Span} : Pair l r (.mk (.binary op l r) sp)
  | index {l r : Expr} {sp : Span} : Pair l r (.mk (.index l r) sp)
  | range {l r : Expr} {sp : Span} : Pair l r (.mk (.range l r closed) sp)

theorem Pair.walks (pair : Pair l r e) :
    walk (n+1) (.expr e) =
      (do BodyLimits.Occurrence.add .expression e.sp; walk n (.expr l); walk n (.expr r)) := by
  cases pair <;> rw [BodyLimits.Occurrence.visit] <;> rfl

theorem Pair.chain (pair : Pair l r e) (first : Interval b a l) (last : Interval a z r) :
    Interval b z e := by
  refine ⟨first.progress.trans last.progress,last.indices ∘ first.indices,?_⟩
  intro k h state
  have kids : Good k l ∧ Good k r := by cases pair <;> exact h.decompose.2
  exact last.safe kids.2 (first.safe kids.1 state)

theorem Pair.enclose (pair : Pair l r e)
    (cost : ∀ n, Cost x.sp (walk n (.expr l) >>= fun _ => walk n (.expr r)) 1) :
    (∀ n, Cost x.sp (walk n (.expr e)) 1) ∧ Proper e x := by
  constructor
  · intro m
    cases m with
    | zero => intro _ _ h; contradiction
    | succ m => rw [pair.walks]; exact Cost.seq growsAdd (cost m)
  · intro m room eq
    cases m with
    | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
    | succ m =>
      rw [pair.walks] at room
      obtain ⟨before,_,hit,apart⟩ := (room.split growsAdd (cost m)).1.none growsAdd
      cases hit
      rw [eq] at apart
      change (pin x.sp :: before).count (pin x.sp) = _ at apart
      simp at apart

theorem Pair.left (pair : Pair l r e) (site : InsideValue b a l x u)
    (last : Interval a z r) : InsideValue b z e x u ∧ Proper e x := by
  have cost : ∀ n, Cost x.sp (walk n (.expr l) >>= fun _ => walk n (.expr r)) 1 :=
    fun n => Cost.seq (site.cost n) growsVisit
  obtain ⟨whole,proper⟩ := pair.enclose (x := x) cost
  refine ⟨⟨whole,?_⟩,proper⟩
  intro mode m k h active room
  cases m with
  | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
  | succ m =>
    rw [pair.walks] at room
    obtain ⟨focus,away⟩ := (room.split growsAdd (cost m)).2.split (site.cost m) growsVisit
    obtain ⟨held,snap⟩ := site.protect h active focus
    exact ⟨last.safe (child.expr (d := m) fun _ => away.none growsVisit) held,snap⟩

theorem Pair.right (pair : Pair l r e) (first : Interval b a l)
    (site : InsideValue a z r x u) : InsideValue b z e x u ∧ Proper e x := by
  have cost : ∀ n, Cost x.sp (walk n (.expr l) >>= fun _ => walk n (.expr r)) 1 :=
    fun n => Cost.seq growsVisit (site.cost n)
  obtain ⟨whole,proper⟩ := pair.enclose (x := x) cost
  refine ⟨⟨whole,?_⟩,proper⟩
  intro mode m k h active room
  cases m with
  | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
  | succ m =>
    rw [pair.walks] at room
    obtain ⟨away,focus⟩ := (room.split growsAdd (cost m)).2.split growsVisit (site.cost m)
    have pre := first.safe (child.expr (d := m) fun _ => away.none growsVisit) h
    exact site.protect pre (first.progress.record.trans active) focus

theorem wrap (run : (Check.exprAt (d+2) e want).run b = .ok (v,z))
    (body : (Check.exprBodyAt d e want).run b = .ok (raw,a))
    (site : InsideValue b a e x u) (proper : Proper e x) : InsideValue b z e x u := by
  refine ⟨site.cost,?_⟩
  intro mode n k h active room
  obtain ⟨held,snap⟩ := site.protect h active room
  rw [Check.exprAt] at run
  obtain ⟨_,_,inner,last⟩ := bindRun run
  have checked := inner
  rw [Check.exprInnerAt.eq_def] at checked
  dsimp -zeta only at checked
  obtain ⟨_,_,hit,_⟩ := bindRun checked
  rw [body] at hit
  cases hit
  have clear : (save k u).clear e.sp := fun _ => proper _ room
  have mid := MatchSlot.wrapInner inner body held clear
  exact ⟨(Slots.Safe.expectedV _ _ _ clear mid last).1,snap⟩

/-- A checker interval restricted to a subexpression. At a flattened
branch only the proper descendants have recordings. -/
structure Region (c : ScanCx) (b z : St) (e : Expr) (full : Bool) : Prop where
  registry : BodyStmt.Guard.Registry c.st
  ready : c.unit < c.st.units.size ∧ c.st.opaqueTys = []
  valid : Index.State (Index.extent b) b
  home : b.cur = c.unit
  tables : Pass.During z c.st
  keep : ∀ {x u}, InsideValue b z e x u → (full = false → Proper e x) → Saved c u x.sp

theorem Region.body (ok : ValueRecording c e) :
    ∃ d b w raw a, (Check.exprBodyAt (d+1) e w).run b = .ok (raw,a) ∧
      Index.Good (Index.extent b) w ∧ Region c b a e false := by
  obtain ⟨_,_,_,_,_,run,valid,dest,home,tables,keep⟩ := ok.visit
  obtain ⟨d,_,_,rfl,t⟩ := BodyExpr.traceExpr run
  cases d with
  | zero => have bad := t.body; rw [Check.exprBodyAt] at bad; contradiction
  | succ d =>
    obtain ⟨_,_,expr,post⟩ := expressionInterval run
    exact ⟨_,_,_,_,_,expr,dest,ok.registry,ok.ready,valid,home,post.trans tables,
      fun site proper => keep (wrap run expr site (proper rfl))⟩

theorem Region.split {full} (reg : Region c b z e full) (pair : Pair l r e)
    (first : Interval b a l) (last : Interval a z r) :
    Region c b a l true ∧ Region c a z r true := by
  constructor
  · refine ⟨reg.registry,reg.ready,reg.valid,reg.home,last.progress.during.trans reg.tables,?_⟩
    intro x u site _
    obtain ⟨held,proper⟩ := pair.left site last
    exact reg.keep held (fun _ => proper)
  · refine ⟨reg.registry,reg.ready,first.indices reg.valid,first.progress.cur.trans reg.home,
      reg.tables,?_⟩
    intro x u site _
    obtain ⟨held,proper⟩ := pair.right first site
    exact reg.keep held (fun _ => proper)

theorem Region.checked (reg : Region c b z e true)
    (run : (Check.exprAt d e want).run b = .ok (v,z))
    (expect : Index.Good (Index.extent b) want) : ValueRecording c e :=
  ⟨reg.registry,reg.ready,_,_,_,_,_,run,reg.valid,expect,reg.home,reg.tables,
    fun site => reg.keep site (by simp)⟩

end Operand

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
