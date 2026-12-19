import Pipeline.Surface.Tr.Whole.Records.BodyReplayAccess

/-! F0019, #440. Isolate one operand independently in each pass.
A context-sensitive pair can visit the right operand first. Source
occurrences still count in left-to-right order. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.StatementSlot
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots
open BodyLimits (ScanCx)
open Operand
local notation "walk" => BodyLimits.Occurrence.visit

variable {b u a z m p h q : St} {c : ScanCx} {l r e x y : Expr} {op : BinaryOp}
  {s : Span} {w : Option Check.Ty} {d : Nat} {v : V}

/-- The prefix and suffix outside a child preserve every focused
slot below it. The enclosing expression itself may write at its root. -/
structure Slice (b z : St) (e : Expr) (a u : St) (x : Expr) : Prop where
  pre : Pass.Progress true b a
  post : Pass.During u z
  owner : PathVisit.owner a = PathVisit.owner b
  valid : Index.State (Index.extent a) a
  lift : ∀ {y : Expr}, (∀ n, Cost y.sp (walk n (.expr x)) 1) →
    (∀ n, Cost y.sp (walk n (.expr e)) 1) ∧ Proper e y ∧
    ∀ n, Room y.sp (walk n (.expr e)) 1 →
      (∃ j, Room y.sp (walk j (.expr x)) 1) ∧
      ∀ {k : Focus}, k.key.span = y.sp → (State k b → State k a) ∧ (State k u → State k z)

namespace Slice

theorem single {kind} (form : Single kind x) (valid : Index.State (Index.extent b) b) :
    Slice b z (.mk kind s) b z x := by
  refine ⟨.refl _,.refl _,rfl,valid,?_⟩
  intro y cost
  obtain ⟨whole,child,proper⟩ := form.enclose (sp := s) (y := y) cost
  exact ⟨whole,proper,fun n room => ⟨⟨_,child n room⟩,fun _ => ⟨id,id⟩⟩⟩

theorem trans (outer : Slice b z e a u x) (inner : Slice a u x m p y) : Slice b z e m p y := by
  refine ⟨outer.pre.trans inner.pre,inner.post.trans outer.post,
    inner.owner.trans outer.owner,inner.valid,?_⟩
  intro target cost
  obtain ⟨mid,_,inside⟩ := inner.lift (y := target) cost
  obtain ⟨whole,proper,outside⟩ := outer.lift (y := target) mid
  refine ⟨whole,proper,?_⟩
  intro n room
  obtain ⟨⟨j,paid⟩,first⟩ := outside n room
  obtain ⟨hit,last⟩ := inside j paid
  refine ⟨hit,?_⟩
  intro k same
  exact ⟨(last same).1 ∘ (first same).1,(first same).2 ∘ (last same).2⟩

theorem before (part : Slice b z e a u x) (after : Arguments.Frame z q) :
    Slice b q e a u x := by
  refine ⟨part.pre,part.post.trans after.progress.during,part.owner,part.valid,?_⟩
  intro target cost
  obtain ⟨whole,proper,keep⟩ := part.lift (y := target) cost
  refine ⟨whole,proper,?_⟩
  intro n room
  obtain ⟨hit,frame⟩ := keep n room
  exact ⟨hit,fun same => ⟨(frame same).1,fun h => after.safe ((frame same).2 h)⟩⟩

theorem after (part : Slice b z e a u x) (start : Arguments.Frame h b) :
    Slice h z e a u x := by
  have mode := PathVisit.inactiveOwner (b := h) (z := b) fun {_} _ h => start.safe h
  refine ⟨start.progress.trans part.pre,part.post,part.owner.trans mode,part.valid,?_⟩
  intro target cost
  obtain ⟨whole,proper,keep⟩ := part.lift (y := target) cost
  refine ⟨whole,proper,?_⟩
  intro n room
  obtain ⟨hit,frame⟩ := keep n room
  exact ⟨hit,fun same => ⟨fun h => (frame same).1 (start.safe h),(frame same).2⟩⟩

theorem finish (part : Slice b h e a u x) (visit : ValueRun d b e w z)
    (body : (Check.exprBodyAt d e w).run b = .ok (v,h)) : Slice b z e a u x := by
  obtain ⟨_,_,check,post⟩ := visit.body
  rw [body] at check
  cases check
  refine ⟨part.pre,part.post.trans post,part.owner,part.valid,?_⟩
  intro target cost
  obtain ⟨whole,proper,keep⟩ := part.lift (y := target) cost
  refine ⟨whole,proper,?_⟩
  intro n room
  obtain ⟨hit,frame⟩ := keep n room
  refine ⟨hit,?_⟩
  intro k same
  exact ⟨(frame same).1,fun h => visit.finish body ((frame same).2 h)
    (fun _ eq => proper n room (eq.trans same))⟩

private def Separated (e x r : Expr) : Prop :=
  ∀ {y : Expr}, (∀ n, Cost y.sp (walk n (.expr x)) 1) →
    (∀ n, Cost y.sp (walk n (.expr e)) 1) ∧ Proper e y ∧
    ∀ n, Room y.sp (walk n (.expr e)) 1 →
      (∃ j, Room y.sp (walk j (.expr x)) 1) ∧ ∀ {k : Focus}, k.key.span = y.sp → Good k r

private theorem separate (pair : Pair l r e) : Separated e l r ∧ Separated e r l := by
  constructor
  · intro target cost
    have sum : ∀ n, Cost target.sp (walk n (.expr l) >>= fun _ => walk n (.expr r)) 1 :=
      fun n => Cost.seq (cost n) growsVisit
    obtain ⟨whole,proper⟩ := pair.enclose (x := target) sum
    refine ⟨whole,proper,?_⟩
    intro n room
    cases n with
    | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
    | succ n =>
      rw [pair.walks] at room
      obtain ⟨here,away⟩ := (room.split growsAdd (sum n)).2.split (cost n) growsVisit
      exact ⟨⟨_,here⟩,fun same => child.expr (d := n)
        fun _ => by rw [same]; exact away.none growsVisit⟩
  · intro target cost
    have sum : ∀ n, Cost target.sp (walk n (.expr l) >>= fun _ => walk n (.expr r)) 1 :=
      fun n => Cost.seq growsVisit (cost n)
    obtain ⟨whole,proper⟩ := pair.enclose (x := target) sum
    refine ⟨whole,proper,?_⟩
    intro n room
    cases n with
    | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
    | succ n =>
      rw [pair.walks] at room
      obtain ⟨away,here⟩ := (room.split growsAdd (sum n)).2.split growsVisit (cost n)
      exact ⟨⟨_,here⟩,fun same => child.expr (d := n)
        fun _ => by rw [same]; exact away.none growsVisit⟩

private theorem ordered (parts : Separated e l r ∧ Separated e r l)
    (valid : Index.State (Index.extent b) b) (left : Interval b a l) (right : Interval a z r) :
    Slice b z e b a l ∧ Slice b z e a z r := by
  have mode := PathVisit.inactiveOwner (b := b) (z := a) fun {_} off h =>
    left.safe (Or.inr (fun on => (off on).elim)) h
  constructor
  · refine ⟨.refl _,right.progress.during,rfl,valid,?_⟩
    intro target cost
    obtain ⟨whole,proper,sep⟩ := parts.1 (y := target) cost
    refine ⟨whole,proper,?_⟩
    intro n room
    obtain ⟨hit,away⟩ := sep n room
    exact ⟨hit,fun same => ⟨id,right.safe (away same)⟩⟩
  · refine ⟨left.progress,.refl _,mode,left.indices valid,?_⟩
    intro target cost
    obtain ⟨whole,proper,sep⟩ := parts.2 (y := target) cost
    refine ⟨whole,proper,?_⟩
    intro n room
    obtain ⟨hit,away⟩ := sep n room
    exact ⟨hit,fun same => ⟨left.safe (away same),id⟩⟩

theorem sibling (pair : Pair l r e) (valid : Index.State (Index.extent b) b)
    (left : Interval b a l) (right : Interval a z r) :
    Slice b z e b a l ∧ Slice b z e a z r :=
  ordered (separate pair) valid left right

theorem reverse (pair : Pair l r e) (valid : Index.State (Index.extent b) b)
    (right : Interval b a r) (left : Interval a z l) :
    Slice b z e a z l ∧ Slice b z e b a r :=
  (ordered (separate pair).symm valid right left).symm

end Slice

theorem ReplayRegion.slice (reg : ReplayRegion c b u a z e)
    (one : Slice b u e m h x) (two : Slice a z e p q x) : ReplayRegion c m h p q x := by
  obtain ⟨within,flags⟩ := Prod.mk.inj two.owner
  refine ⟨reg.registry,reg.ready,one.valid,two.valid,two.pre.cur.trans reg.home,
    fun on => within.trans (reg.owner (flags.symm.trans on)),
    one.post.trans (reg.between.trans two.pre.during),
    one.pre.cur.trans (reg.sameUnit.trans two.pre.cur.symm),
    one.pre.record.trans (reg.sameFlag.trans two.pre.record.symm),
    one.owner.trans (reg.sameOwner.trans two.owner.symm),two.post.trans reg.tables,?_⟩
  intro y t slot
  obtain ⟨whole,_,early⟩ := one.lift (y := y) slot.cost
  obtain ⟨_,_,late⟩ := two.lift (y := y) slot.cost
  refine reg.keep ⟨slot.later.trans two.post,whole,?_⟩
  intro mode n k start active room
  obtain ⟨⟨j,paid⟩,first⟩ := early n room
  obtain ⟨_,second⟩ := late n room
  obtain ⟨old,held,finish⟩ := slot.protect ((first (k := k) rfl).1 start)
    (one.pre.record.trans active) paid
  refine ⟨old,(first (k := save k old) rfl).2 held,?_⟩
  intro prior record
  obtain ⟨last,saved⟩ := finish ((second (k := save k old) rfl).1 prior) (two.pre.record.trans record)
  exact ⟨(second (k := save k t) rfl).2 last,saved⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.StatementSlot
