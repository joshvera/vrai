import Pipeline.Surface.Tr.Whole.Records.BodyStatementSlot
import Pipeline.Surface.Tr.Whole.Records.BodyBlockSlots

/-! F0019, #440. In an ordinary let, the input visit starts after the
annotation. Only the later pattern and suffix can shadow its locals. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.StatementSlot
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots
open BodyLimits (ScanCx)

variable {b a z u : St} {d : Nat} {e y : Expr} {p : Pattern} {ann : Option TypeExpr}
  {sp : Span} {c : ScanCx} {w : Option Check.Ty}

local notation "walk" => BodyLimits.Occurrence.visit

theorem inputStart (valid : Index.State (Index.extent b) b)
    (read : (ann.mapM (Check.tyAt d)).run b = .ok (w,a)) :
    Index.State (Index.extent a) a ∧ Index.Good (Index.extent a) w := by
  have _ih := Index.step d
  have safe : Index.Safe (Index.extent b) (ann.mapM (Check.tyAt d)) := by checker_index
  exact (safe (Index.Extent.refl _) valid read).2

theorem inputCost {s : St} (site : InsideValue s z e y u) (n : Nat) :
    Cost y.sp (statements n (.let_ p ann e sp)) 1 := by
  rw [statements]
  exact Cost.seq growsVisit (Cost.seq (growsOpt fun _ => growsVisit) (site.cost n))

theorem beforeInput {s : St} {mode n} (site : InsideValue s z e y u)
    (read : (ann.mapM (Check.tyAt d)).run b = .ok (w,a))
    (h : State (focus mode y.sp) b) (active : b.record = true)
    (room : Room y.sp (statements n (.let_ p ann e sp)) 1) :
    State (focus mode y.sp) a ∧ a.record = true ∧ Room y.sp (walk n (.expr e)) 1 := by
  rw [statements] at room
  have types := growsOpt (sp := y.sp) (o := ann) (f := fun x => walk n (.ty x))
    fun _ => growsVisit
  have pair := Cost.seq types (site.cost n)
  obtain ⟨annotation,rhs⟩ := (room.split growsVisit pair).2.split types (site.cost n)
  have clear : Good (focus mode y.sp) ann :=
    fun _ i => child.ty fun _ => (annotation.none types).opt _ i
  exact ⟨(optMap clear (fun x hx => (step d).tyAt x hx) h read).1,
    (BodyBindings.annotationPass read).record.trans active,rhs⟩

/-- An operand may start after an annotation and finish before several
binding writes. The actual step fixes its post-state even when a probe
and a draw could both be described by the abstract head judgment. -/
theorem Inside.input {depth : Nat} {act : Bool} {t : St} (site : InsideValue a z e y u)
    (actual : (if act then Check.stepStmtAt depth (.let_ p ann e sp)
      else BodyStmt.binding depth (.let_ p ann e sp)).run b = .ok ((),t))
    (read : (ann.mapM (Check.tyAt d)).run b = .ok (w,a))
    (post : ∀ {k : Focus}, State k z → State k t) :
    Inside depth act b (.let_ p ann e sp) y u := by
  refine ⟨inputCost site,?_⟩
  intro mode n last k h active room other
  rw [actual] at other
  cases other
  obtain ⟨prior,flag,rhs⟩ := beforeInput site read h active room
  obtain ⟨held,snap⟩ := site.protect prior flag rhs
  exact ⟨post held,snap⟩

/-- Lift the entire RHS visit, including its nested children, through
a value function's leading statements, pattern and remaining suffix. -/
theorem Checked.valueLet (checked : Checked c false (.let_ p ann e sp)) :
    Conditions.LetRecording c (.let_ p ann e sp) := by
  obtain ⟨_,b,t,head,actual,valid,home,later,_,keep⟩ := checked.head
  cases head with
  | value read expr pat _ _ =>
    obtain ⟨before,dest⟩ := inputStart valid read
    obtain ⟨_,run⟩ := ValueRun.full expr
    have bound := ((Pass.step _).letPatternAt _ _ _).progress (b := true) pat
    refine .let_ (bindingKnown pat) ⟨checked.registry,checked.ready,_,_,_,_,run,before,
      dest,(BodyBindings.annotationPass read).cur.trans home,bound.during.trans later,?_⟩
    intro y u site
    exact keep (Inside.input site actual read fun held => ((step _).letPatternAt _ _ _ held pat).1)
      (site.later.trans bound.during)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.StatementSlot
