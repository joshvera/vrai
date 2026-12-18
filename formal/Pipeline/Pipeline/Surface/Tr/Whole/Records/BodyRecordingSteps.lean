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

theorem Walks.expectTy (found want sp) :
    Walks policy k (Check.expectTy found want sp) := by
  unfold Check.expectTy
  split
  · exact Walks.pure _
  · intro _ _ _ run
    obtain ⟨_,_,_,rest⟩ := bindRun run
    obtain ⟨_,_,_,bad⟩ := bindRun rest
    contradiction

/-- A probe can record a receiver even when it returns none. Retain
that prefix on both paths. Only the fallback stamps the return value. -/
theorem Walks.actionReturn {e : SExpr}
    (ok : Passive policy)
    (probe : Walks policy k (Check.actionCallAt d e))
    (fallback : Walks policy k (Check.exprAt d e (some ret))) :
    Walks policy k (do
      if let some call ← Check.actionCallAt d e then
        Check.expectTy call.state ret e.sp
        Check.addStep call.key
        return
      let _ ← Check.exprAt d e (some ret)) := by
  apply Walks.bind probe
  rintro (_|call)
  · exact fallback.bind fun _ => Walks.pure _
  · apply Walks.bind (Walks.expectTy _ _ _)
    intro _
    exact (Walks.addStep ok _).bind fun _ => Walks.pure _

/-- Dispatch a step using just the recursive calls at the preceding
depth. No separate frame premise is needed for an entire action. -/
theorem Walks.stepAt {e : SExpr} (ok : Passive policy) (src : Good k e)
    (expr : ∀ a w, Good k a → Walks policy k (Check.exprAt d a w))
    (domain : ∀ a, Good k a → Walks policy k (Check.valueDomainAt d a none false))
    (binders : ∀ bs, Good k bs → Walks policy k (Check.bindersAt d bs false))
    (value : ∀ b, Good k b → Walks policy k (Check.blockAt d b (some ret)))
    (pat : ∀ p t, Walks policy k (Check.patternAt d p t none))
    (probe : ∀ a, Good k a → Walks policy k (Check.actionCallAt d a))
    (block : ∀ b, Good k b → Walks policy k (Check.stepBlockAt d b ret))
    (branch : ∀ a, Good k a → Walks policy k (Check.stepBranchAt d a ret)) :
    Walks policy k (Check.stepAt (d+1) e ret) := by
  rintro s ⟨⟩ z run
  have full := run
  rw [Check.stepAt.eq_def] at run
  cases e with
  | mk kind sp =>
    have children := src.ofMk
    dsimp only [_root_.Surface.Expr.k] at run
    split at run
    · rename_i x set outcome
      obtain ⟨a,b⟩ := children.takeExprKind_random
      exact Walks.randomStepAt ok (domain set a) (value outcome b) full
    · rename_i bs body
      obtain ⟨a,b⟩ := children.takeExprKind_any
      refine Walks.anyStepAt ok (binders bs a) ?_ full
      cases body with
      | arms xs => exact fun x mem => branch x (b.takeAnyBody_arms _ mem)
      | block t => exact block t b.takeAnyBody_block
    · contradiction
    · contradiction
    · exact Walks.ifStepAt children (fun a => expr a _) block branch full
    · rename_i subject arms
      obtain ⟨a,b⟩ := children.takeExprKind_match_
      exact Walks.matchStepAt ok b (expr subject none a) pat branch full
    · rename_i body
      exact block body children.takeExprKind_block run
    · exact Walks.actionReturn ok (probe _ src) (expr _ (some ret) src) run

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
