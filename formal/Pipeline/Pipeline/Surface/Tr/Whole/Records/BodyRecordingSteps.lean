import Pipeline.Surface.Tr.Whole.Records.BodyRecordingChoices
import Pipeline.Surface.Tr.Whole.Records.BodyStmtChain

/-! F0019, #440. Action conditionals and matches check every branch.
No action stamp is written at the enclosing conditional or match. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
open _root_.Surface
open Slots (Focus Good)
variable {policy : Policy} {k : Focus} {d : Nat} {sp : Span} {ret : Check.Ty}

/-- A chain can use the protected span at its root. Each subsequent
condition, block and final branch comes from the preceding else. -/
theorem Walks.ifStepAt {test : SExpr} {yes : _root_.Surface.Block} {other : Option SExpr}
    (src : Good k (ExprKind.if_ test yes other))
    (expr : ∀ e, Good k e → Walks policy k (Check.exprAt d e (some .bool)))
    (block : ∀ b, Good k b → Walks policy k (Check.stepBlockAt d b ret))
    (branch : ∀ e, Good k e → Walks policy k (Check.stepBranchAt d e ret)) :
    Walks policy k (Check.stepAt (d+1) (.mk (.if_ test yes other) sp) ret) := by
  rintro s ⟨⟩ z run
  refine BodyStmt.stepIfInduction
    (P := fun u e => Good k e.k → (BodyStmt.NonIf e → Good k e) →
      Carries policy (Active k) u z) run ?_ ?_ src (fun h => False.elim h)
  · intro u e last check _ good
    exact branch e (good last) check
  · intro u t no b pos v m a check body ih good _
    obtain ⟨test,yes,tail⟩ := good.takeExprKind_if_
    have next := tail no rfl
    exact (expr t test check).trans ((block b yes body).trans (ih next.ofExpr (fun _ => next)))

theorem Walks.exhaustive (t pats pos) : Walks policy k (Check.exhaustive t pats pos) := by
  intro s x z run
  unfold Check.exhaustive at run
  obtain ⟨m,_,miss,last⟩ := bindRun run
  cases BodyStmt.missingState miss
  cases m <;> cases last
  exact .refl _

/-- Each arm's pattern and action run inside the same scope. The
exhaustiveness check sees all the patterns after those scopes exit. -/
theorem Walks.matchStepAt {subject : SExpr} {arms : List Arm}
    (ok : Passive policy) (src : Good k arms)
    (input : Walks policy k (Check.exprAt d subject none))
    (pat : ∀ p t, Walks policy k (Check.patternAt d p t none))
    (branch : ∀ e, Good k e → Walks policy k (Check.stepBranchAt d e ret)) :
    Walks policy k (Check.stepAt (d+1) (.mk (.match_ subject arms) sp) ret) := by
  rw [Check.stepAt.eq_def]
  apply Walks.bind input
  intro sv
  apply Walks.bind
  · apply Walks.loop
    rintro ⟨p,e,pos⟩ mem _
    apply Walks.bind
    · apply Walks.scope ok
      apply Walks.bind (pat p sv.ty)
      intro pv
      exact (branch e (src _ mem).takeArm_mk).bind fun _ => Walks.pure pv
    · intro _; exact Walks.pure _
  · intro pats; exact Walks.exhaustive _ pats _

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
