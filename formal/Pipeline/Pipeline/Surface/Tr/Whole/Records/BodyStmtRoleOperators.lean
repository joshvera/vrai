import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleTemporal

/-! F0019, #440. A probability operator selects the predicate inside
eventually. Ordinary operators recurse on their own arguments. Formula
references enter the registered body at its declaring unit. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed.Model
open _root_.Surface
open _root_.Surface.Check (M St)
open BodyHistory BodyHistory.Slots BodyHistory.RecordingFrame

variable {c : Cx} {sp : Span} {j : Nat}

theorem Walk.impossible {α : Type} {work : M α}
    (no : ∀ b x z, work.run b = .ok (x,z) → False) :
    Walk c sp j work :=
  ⟨fun _ _ _ _ _ _ run => (no _ _ _ run).elim,fun _ _ _ run => (no _ _ _ run).elim⟩

private theorem positional (args) : Walk c sp j (Check.positional args) := by
  apply Walk.lift (Pass.Safe.positional _)
  apply atSite
  apply Walks.query
  intro _
  unfold Check.positional
  lexical_effect

private theorem branching (name changes pos) :
    Walk c sp j (Check.branchingOp name changes pos) := by
  apply Walk.lift (Pass.Safe.branchingOp _ _ _)
  apply atSite
  apply Walks.query
  intro _
  unfold Check.branchingOp
  lexical_effect

local macro "reject_call" : tactic =>
  `(tactic| exact Walk.impossible (by intro _ _ _ run; contradiction))

open BodyHistory.Pass in
theorem temporalCall (tables : Tables (site c sp) c.st) : TemporalCall c sp := by
  intro n state ih j callee args pos depth around changes src
  have eff := effects n
  have inputs := src.ofExpr.takeExprKind_call.2
  have argCheck : ∀ i : Nat, Walk c sp j
      (Check.temporalAt n args[i]!.value state depth true changes) :=
    fun _ => ih _ _ _ _ _ (Good.argValue (Good.bang inputs Good.hole))
  rw [Check.temporalAt.eq_def]
  dsimp only
  by_cases deep : depth > 32
  · rw [ite_eq_left deep]; reject_call
  rw [ite_eq_right deep,
    show (_root_.Surface.Expr.mk (.call callee args) pos).k = .call callee args from rfl]
  dsimp only
  split
  case h_2 => exact Walk.fail
  apply Walk.bind (positional _)
  intro _
  apply Walk.read (by checker_effect)
  intro _ _
  apply Walk.bind (Walk.qualify _)
  intro _
  apply Walk.cond
  · intro _
    apply Walk.cond
    · intro _; reject_call
    intro _
    split
    · have outer := (inputs _ (.head _)).takeArg_mk.ofExpr
      split
      · rename_i ep loc eargs eq
        rw [eq] at outer
        have goals := outer.takeExprKind_call.2
        apply Walk.cond
        · intro _
          split
          · have goal := (goals _ (.head _)).takeArg_mk
            rw [pure_bind]
            apply Walk.bind (ih j _ depth true none goal)
            intro _
            split
            · exact Walk.ret _
            · reject_call
          · reject_call
        · intro _; reject_call
      · reject_call
    · reject_call
  · intro _
    split
    · apply Walk.cond
      · intro _; reject_call
      intro _
      split <;> apply Walk.cond
      all_goals try (intro _; reject_call)
      all_goals
        intro _
        apply Walk.bind
        · apply Walk.loop
          intro i _ _
          apply Walk.bind (argCheck i)
          intro p
          apply Walk.bind (Walk.checkHistory p _)
          intro _; exact Walk.ret _
        intro _; exact Walk.ret _
    · apply Walk.bind (branching _ _ _)
      intro branch
      apply Walk.cond
      · intro _
        apply Walk.cond
        · intro _; reject_call
        intro _
        apply Walk.bind (argCheck 0)
        intro _
        apply Walk.bind (Walk.checkState _ _)
        intro _; exact Walk.ret _
      intro _
      split
      · apply Walk.bind (argCheck 0)
        intro _
        split <;> exact Walk.ret _
      · apply Walk.bind (argCheck 0)
        intro _
        split
        · reject_call
        · exact Walk.ret _
      · apply Walk.bind (argCheck 0)
        intro _
        apply Walk.bind (argCheck 1)
        intro _
        split
        · apply Walk.bind (Walk.checkState _ _)
          intro _
          apply Walk.bind (Walk.checkState _ _)
          intro _; exact Walk.ret _
        · split
          · reject_call
          · exact Walk.ret _
      all_goals try first | exact Walk.fail | exact fair tables n state j _ depth src
      apply Walk.read (by checker_effect)
      intro b registry
      apply Walk.bind (Walk.qualify _)
      intro key
      split
      · rename_i item u hit
        split
        · exact Walk.inUnit (ih u _ _ around changes (Good.blockTail (registry.bodies _ _ _ _ hit)))
        · exact Walk.fail
      · rename_i item u hit
        split
        · exact Walk.inUnit (fair tables n state u _ _ (Good.blockTail (registry.bodies _ _ _ _ hit)))
        · exact Walk.fail
      · exact Walk.fail

theorem temporalAt (tables : Tables (site c sp) c.st) (n state) : Temporal c sp n state :=
  temporal tables (temporalCall tables) n state

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed.Model
