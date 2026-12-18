import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleRegistry

/-! F0019, #440. Formula syntax decreases the checker's fuel even on a
reference to another formula. Quantified bodies additionally leave the
scope holding their checked names. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed.Model
open _root_.Surface
open _root_.Surface.Check (M St)
open BodyHistory BodyHistory.Slots BodyHistory.RecordingFrame

variable {c : Cx} {sp : Span} {j : Nat} {α : Type}

theorem Walk.scope {work : M α} (body : Walk c sp j work) :
    Walk c sp j (Check.scope work) := by
  refine ⟨fun bit r => Pass.Safe.scope (body.effect bit r),?_⟩
  intro b x z run nd registry
  obtain ⟨a,m,enter,inside,leave⟩ := scopeRun run
  have mid := (Pass.Safe.leave.run (b := true) leave).order.sublist.nodup nd
  have pre := (body.effect.run (b := true) inside).order.sublist.nodup mid
  have localReg := registry.advance (Pass.Safe.enter.progress enter) pre
  exact (enterScope enter).trans ((body.steps inside mid localReg).trans (leaveScope leave))

theorem Walk.checkState (p pos) : Walk c sp j (Check.stateFormula p pos) := by
  apply Walk.lift (Pass.Safe.stateFormula _ _)
  apply atSite
  apply Walks.query
  intro b
  unfold Check.stateFormula
  generalize checkDepth = d
  induction d generalizing p <;> rw [Check.stateFormulaAt.eq_def] <;>
    dsimp only <;> lexical_effect

theorem Walk.checkHistory (p pos) : Walk c sp j (Check.historyPredicate p pos) := by
  apply Walk.lift (Pass.Safe.historyPredicate _ _)
  apply atSite
  apply Walks.query
  intro b
  unfold Check.historyPredicate
  generalize checkDepth = d
  induction d generalizing p <;> rw [Check.historyPredicateAt.eq_def] <;>
    dsimp only <;> lexical_effect

theorem Walk.cond {p : Prop} [Decidable p] {yes no : M α}
    (on : p → Walk c sp j yes) (off : ¬p → Walk c sp j no) :
    Walk c sp j (if p then yes else no) := by
  split
  · exact on ‹_›
  · exact off ‹_›

def Temporal (c : Cx) (sp : Span) (n : Nat) (state : Check.Ty) : Prop :=
  ∀ j e depth around changes, Good ((site c sp).home j) e →
    Walk c sp j (Check.temporalAt n e state depth around changes)

def TemporalCall (c : Cx) (sp : Span) : Prop :=
  ∀ n state, Temporal c sp n state → ∀ j f args pos depth around changes,
    Good ((site c sp).home j) (_root_.Surface.Expr.mk (.call f args) pos) →
    Walk c sp j (Check.temporalAt (n+1) (.mk (.call f args) pos) state depth around changes)

open BodyHistory.Pass in
theorem temporal (tables : Tables (site c sp) c.st) (calls : TemporalCall c sp)
    (n : Nat) (state : Check.Ty) : Temporal c sp n state := by
  induction n with
  | zero => intros j e d a k _; rw [Check.temporalAt.eq_def]; exact Walk.fail
  | succ n ih =>
    intro j e depth around changes src
    have checks := modelChecks tables j
    have eff := effects n
    obtain ⟨kind,pos⟩ := e
    have good := src.ofExpr
    dsimp only [_root_.Surface.Expr.k] at good
    cases kind
    case call => exact calls n state ih _ _ _ _ _ _ _ src
    all_goals
      rw [Check.temporalAt.eq_def]
      dsimp only [_root_.Surface.Expr.k]
      apply Walk.cond
      · intro _; apply Walk.lift (by checker_effect); intro _ _ _ run; contradiction
      intro _
      try exact Walk.fail
    case within.off k block _ =>
      cases block
      dsimp only
      apply Walk.cond
      case off => intro _; apply Walk.lift (by checker_effect); intro _ _ _ run; contradiction
      intro _
      apply Walk.bind (ih j _ depth around (some k) good.takeExprKind_within.unwrapBlock.2)
      intro p
      apply Walk.bind (Walk.checkState p _)
      intro _; exact Walk.ret _
    case unary.off op x _ =>
      cases op <;> dsimp only <;> try exact Walk.fail
      apply Walk.bind (ih j _ depth around changes good.takeExprKind_unary)
      intro p
      split <;> exact Walk.ret _
    case binary.off op l r _ =>
      split
      · apply Walk.lift (by checker_effect); intro _ _ _ run; contradiction
      apply Walk.bind (ih j l depth around changes good.takeExprKind_binary.1)
      intro _
      apply Walk.bind (ih j r depth around changes good.takeExprKind_binary.2)
      intro _
      split
      · apply Walk.bind (Walk.checkState _ _)
        intro _
        apply Walk.bind (Walk.checkState _ _)
        intro _; exact Walk.ret _
      split
      · apply Walk.bind (Walk.checkHistory _ _)
        intro _
        apply Walk.bind (Walk.checkHistory _ _)
        intro _; exact Walk.ret _
      · exact Walk.ret _
    case quant.off q bs block _ =>
      cases block
      dsimp only
      obtain ⟨binders,body⟩ := good.takeExprKind_quant
      split
      · apply Walk.lift (by checker_effect); intro _ _ _ run; contradiction
      split
      · apply Walk.scope
        apply Walk.bind (Walk.lift (Pass.Safe.names _ _) (checks.names binders _))
        intro _
        apply Walk.bind (ih j _ depth around changes body.unwrapBlock.2)
        intro _
        split
        · apply Walk.lift (by checker_effect); intro _ _ _ run; contradiction
        · exact Walk.ret _
      · apply Walk.lift (by checker_effect); intro _ _ _ run; contradiction
    case any.off bs b _ => cases bs <;> exact Walk.fail
    case block.off b _ =>
      obtain ⟨stmts,tail,sp⟩ := b
      cases stmts
      · exact ih j _ depth around changes good.takeExprKind_block.unwrapBlock.2
      · exact Walk.fail
    case closure.off ps body _ =>
      split
      · apply Walk.lift (by checker_effect); intro _ _ _ run; contradiction
      obtain ⟨params,child⟩ := good.takeExprKind_closure
      apply Walk.lift (by checker_effect)
      apply SiteWalk.bind (captures _)
      intro _
      apply SiteWalk.bind (checks.liftFn params child state (some .bool) _)
      intro _; exact SiteWalk.ret _
    case path.off p _ =>
      apply Walk.read (by checker_effect)
      intro s registry
      apply Walk.bind (Walk.qualify _)
      intro name
      split
      · apply Walk.lift (by checker_effect)
        repeat' first | exact SiteWalk.ret _ | (intro _ _ _ run; contradiction) | split
      · rename_i item u hit
        exact Walk.inUnit (ih u _ (depth+1) around changes
          (Good.blockTail (registry.bodies _ _ _ _ hit)))
      · rename_i item u hit
        exact Walk.inUnit (fair tables n state u _ (depth+1)
          (Good.blockTail (registry.bodies _ _ _ _ hit)))
      · exact Walk.fail

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed.Model
