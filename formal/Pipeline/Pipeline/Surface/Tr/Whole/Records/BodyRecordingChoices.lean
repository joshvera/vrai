import Pipeline.Surface.Tr.Whole.Records.BodyRecordingStatements

/-! F0019, #440. A random domain runs before scope entry. An any
binder runs inside the scope, and its arms are checked in sequence.
Neither action writes a value at its enclosing expression span. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
open _root_.Surface
open Slots (Focus Good)
variable {policy : Policy} {k : Focus} {d : Nat} {sp : Span} {ret : Check.Ty}

/-- A sequence-enabled domain passes no expectation to the expression.
The shape test after a successful expression performs no further writes. -/
theorem Walks.valueDomainAt {e : SExpr} {want : Option Check.Ty} {seq : Bool}
    (expr : Walks policy k (Check.exprAt d e (if seq then none else want.map .set))) :
    Walks policy k (Check.valueDomainAt (d+1) e want seq) := by
  rw [Check.valueDomainAt.eq_def]
  apply Walks.bind expr
  intro v
  split
  · exact Walks.pure _
  · split
    · exact Walks.pure _
    · intro _ _ _ run
      obtain ⟨_,_,_,bad⟩ := bindRun run
      contradiction
  · intro _ _ _ run
    obtain ⟨_,_,_,bad⟩ := bindRun run
    contradiction

/-- The sampled name is installed only after the domain has completed.
The outcome is a value block checked against the action state type. -/
theorem Walks.randomStepAt {x : Ident} {set : SExpr} {outcome : _root_.Surface.Block}
    (ok : Passive policy) (domain : Walks policy k (Check.valueDomainAt d set none false))
    (value : Walks policy k (Check.blockAt d outcome (some ret))) :
    Walks policy k (Check.stepAt (d+1) (.mk (.random x set outcome) sp) ret) := by
  rw [Check.stepAt.eq_def]
  apply Walks.bind domain
  intro elem
  apply Walks.scope ok
  apply Walks.bind (Walks.bindName ok x.text elem .none)
  intro _
  exact value.bind fun _ => Walks.pure _

/-- An arm written as a block bypasses stepAt. For other arms the
checker consumes a step of depth and dispatches the expression again. -/
theorem Walks.stepBranchAt {e : SExpr} (src : Good k e)
    (step : ∀ a, Good k a → Walks policy k (Check.stepAt d a ret))
    (block : ∀ b, Good k b → Walks policy k (Check.stepBlockAt d b ret)) :
    Walks policy k (Check.stepBranchAt (d+1) e ret) := by
  rw [Check.stepBranchAt.eq_def]
  dsimp only
  split
  · rename_i b shape
    have h := src.ofExpr
    rw [shape] at h
    exact block b h.takeExprKind_block
  · exact step e src

/-- Only arms belonging to this body are needed. A block body enters
the step block directly, with no intervening branch dispatch. -/
theorem Walks.anyStepAt {bs : List SBinder} {body : AnyBody}
    (ok : Passive policy) (binders : Walks policy k (Check.bindersAt d bs false))
    (children : match body with
      | .arms xs => ∀ e ∈ xs, Walks policy k (Check.stepBranchAt d e ret)
      | .block b => Walks policy k (Check.stepBlockAt d b ret)) :
    Walks policy k (Check.stepAt (d+1) (.mk (.any bs body) sp) ret) := by
  rw [Check.stepAt.eq_def]
  apply Walks.scope ok
  apply Walks.bind binders
  intro _
  cases body with
  | block b => exact children
  | arms xs =>
    apply Walks.bind
    · apply Walks.loop
      intro e mem _
      exact (children e mem).bind fun _ => Walks.pure _
    · intro _; exact Walks.pure _

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
