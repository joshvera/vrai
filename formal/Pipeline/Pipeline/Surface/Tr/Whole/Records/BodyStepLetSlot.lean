import Pipeline.Surface.Tr.Whole.Records.BodyActionPredicate
import Pipeline.Surface.Tr.Whole.Records.BodyLetSlot
import Pipeline.Surface.Tr.Whole.Records.BodyProbeSurvival

/-! F0019, #440. An ordinary action let checks its value after a
negative action probe. Retain the probe's actual post-state. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.StatementSlot
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory BodyHistory.Slots
open BodyLimits (ScanCx roots)
open BodyLimits.Failure (draw? boundKey Eligible)

variable {b a z : St} {d : Nat} {e : Expr} {p : Pattern} {ann : Option TypeExpr}
  {sp : Span} {c : ScanCx} {rs : BodyLimits.RequestRoots c.st}

/-- Only these two probe branches can check a sub-occurrence before
the value visit. A direct call looks up the key before checking arguments. -/
inductive Revisit : Expr → Prop where
  | receiver : Revisit (.mk (.method recv m args) s)
  | specialized : Revisit (.mk (.call (.mk (.genericPath path ts (some mem)) loc) args) s)

theorem negative {names : Bool} {k : FocusAt names} (once : ¬ Revisit e) (start : State k b)
    (probe : (Check.actionCallAt d e).run b = .ok (none,a)) : State k a := by
  cases d with
  | zero => rw [Check.actionCallAt] at probe; contradiction
  | succ d =>
    rw [Check.actionCallAt.eq_def] at probe
    dsimp only at probe
    split at probe
    · rename_i shape
      obtain ⟨_,_⟩ := e
      cases shape
      exact False.elim (once .receiver)
    · obtain ⟨_,_,lookup,rest⟩ := bindRun probe
      have prior := (Safe.qualify _ start lookup).1
      obtain ⟨_,_,read,rest⟩ := bindRun rest
      cases read
      split at rest
      · obtain ⟨_,_,_,rest⟩ := bindRun rest
        obtain ⟨_,_,_,last⟩ := bindRun rest
        cases last
      cases rest
      exact prior
    · rename_i shape
      obtain ⟨_,_⟩ := e
      cases shape
      exact False.elim (once .specialized)
    · cases probe
      exact start

/-- Start before the negative probe, so a method receiver or type
argument can be checked twice without assuming its slot is empty twice. -/
def ProbedValue (c : ScanCx) (e : Expr) : Prop :=
  ∃ d b a w v z, (Check.actionCallAt d e).run b = .ok (none,a) ∧
    (Check.exprAt d e w).run a = .ok (v,z) ∧ Index.Good (Index.extent b) w ∧
    Operand.Region c b z e true

theorem ProbedValue.single (input : ProbedValue c e) (once : ¬ Revisit e) :
    ValueRecording c e := by
  obtain ⟨d,b,a,w,_,z,probe,expr,dest,reg⟩ := input
  obtain ⟨le,prior,_⟩ := (Index.step d).actionCallAt _ (Index.Extent.refl _) reg.valid probe
  have check := ((Pass.step d).actionCallAt _).progress (b := true) probe
  obtain ⟨_,run⟩ := ValueRun.full expr
  refine ⟨reg.registry,reg.ready,_,_,_,_,run,prior,Index.Bound.more le dest,
    check.cur.trans reg.home,reg.tables,?_⟩
  intro y u site
  refine reg.keep ⟨site.later,site.cost,?_⟩ (by simp)
  intro mode n k h active room
  exact site.protect (negative once h probe) (check.record.trans active) room

theorem Checked.probeInput (checked : Checked c true (.let_ p ann e sp))
    (selected : roots c.st = .ok rs) (plain : draw? e = none) :
    (ActionPredicate.Probe c e ∧ ((∀ s, ¬ BodyLimits.Failure.Collision c e s) → boundKey c e ≠ none)) ∨
      ProbedValue c e := by
  obtain ⟨_,b,t,head,actual,valid,home,later,probed,keep⟩ := checked.head
  cases head with
  | step read intro post =>
    obtain ⟨before,dest⟩ := inputStart valid read
    have unit := (BodyBindings.annotationPass read).cur.trans home
    subst t
    cases intro with
    | choice draw one =>
      obtain ⟨_,shape⟩ := draw
      simp [draw?,shape,one] at plain
    | value probe expr =>
      refine .inr ⟨_,_,_,_,_,_,probe,expr,dest,checked.registry,checked.ready,before,unit,
        (writesDuring _ _).trans later,?_⟩
      intro y u site _
      exact keep (Inside.input site actual read (afterWrites _))
        (site.later.trans (writesDuring _ _))
    | action probe edge _ | destruct probe edge _ _ _ =>
      have more := ((Pass.Safe.addStep _).progress (b := true) edge).during
      have scope := (probed rfl).move (BodyBindings.annotationPass read) (annotationOwner read)
      refine .inl ⟨⟨_,_,_,_,probe,checked.registry,checked.ready,before,unit,
        more.trans ((writesDuring _ _).trans later),?_⟩,
        scope.noFallback selected probe unit (more.trans ((writesDuring _ _).trans later))⟩
      intro y u site _
      exact keep (Inside.input site actual read fun h => afterWrites _ (Safe.addStep _ h edge).1)
        (site.later.trans (more.trans (writesDuring _ _)))

theorem Checked.stepLet (checked : Checked c true (.let_ p ann e sp))
    (selected : roots c.st = .ok rs) (ready : Eligible c true p e)
    (ordinary : draw? e = none ∧ boundKey c e = none) :
    ProbedValue c e := by
  rcases checked.probeInput selected ordinary.1 with ⟨_,found⟩ | input
  · exact False.elim (found (ready.key rfl ordinary.1) ordinary.2)
  exact input

/-- The cases still requiring a separate checker interval. -/
def Remaining (c : ScanCx) (e : Expr) : Prop :=
  (Revisit e ∧ ProbedValue c e) ∨ draw? e ≠ none ∨ boundKey c e ≠ none

theorem Checked.stepPath {n i j req child leaf err}
    (checked : Checked c true (.let_ p ann e sp))
    (selected : roots c.st = .ok rs) (ready : Eligible c true p e)
    (how : Requirements.OperandPlan c n p w e true req) (need : req.needs child)
    (path : ChildPath i child j leaf) (gap : Frontier err j leaf) :
    Remaining c e ∨ ∃ fuel, ValueRecording c e ∧ ChildPath i (.job c fuel (.value e)) j leaf := by
  cases how with
  | plain ordinary =>
    have input := checked.stepLet selected ready (ordinary rfl)
    by_cases twice : Revisit e
    · exact .inl (.inl ⟨twice,input⟩)
    obtain ⟨_,more⟩ := Conditions.assignmentPath need path gap
    exact .inr ⟨_,input.single twice,more⟩
  | action _ hit _ => exact .inl (.inr (.inr (by rw [hit]; simp)))
  | draw hit _ | maps hit _ => exact .inl (.inr (.inl (by rw [hit]; simp)))

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.StatementSlot
