import Pipeline.Surface.Tr.Whole.Records.BodyExprImmediate
import Pipeline.Surface.Tr.Whole.Records.BodyStmtFlatProbe

/-! F0019, #440. Project a successful scanner run to expression visits. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface
open BodyLimits (ScanCx splitRun AtTypeScan)
open BodyLayout.ArmPlan (ordered flat probe)

namespace VisitScan

variable {c : Cx} {q : ScanCx} {d n : Nat} {s : Span} {t : Check.Ty} {arms : List Arm}

private theorem head {p : Pattern} {e : SExpr} {sp}
    (same : q.toCx = c) (single : ∀ ps pos, p ≠ .mk (.or ps) pos)
    (ok : (ordered q s t (n+1) (.mk p e sp :: arms)).run d q false t = .ok ()) :
    BodyLimits.pattern c false n t p = .ok () ∧
    BodyLimits.Failure.expected d q n e = .ok () ∧
    (¬ Stops c t p → (ordered q s t n arms).run d q false t = .ok ()) := by
  obtain ⟨kind,pos⟩ := p
  cases kind <;> simp only [ordered,BodyLayout.ArmPlan.run] at ok
  case or => exact False.elim (single _ _ rfl)
  all_goals
    obtain ⟨_,pat,rest⟩ := splitRun ok
    obtain ⟨_,body,tail⟩ := splitRun rest
    rw [same] at pat
    refine ⟨pat,body,fun more => ?_⟩
    first
    | exact tail
    | exact False.elim (more trivial)
    | split at tail
      · rename_i cover
        simp [same] at cover
        exact False.elim (more cover)
      · exact tail

/-- Ordered retries spend one step per alternative expansion or
tested head. Do not require any suffix after an unconditional arm. -/
theorem queue (same : q.toCx = c)
    (child : ∀ k x, BodyLimits.Failure.expected d q k x = .ok () → AtTypeScan d c k x)
    (ok : (ordered q s t n arms).run d q false t = .ok ()) : QueueScan c t n arms := by
  induction n generalizing arms with
  | zero => rw [ordered,BodyLayout.ArmPlan.run] at ok; contradiction
  | succ n ih =>
    cases arms with
    | nil => exact .empty
    | cons row rest =>
      obtain ⟨p,e,sp⟩ := row
      by_cases alt : ∃ ps pos, p = .mk (.or ps) pos
      · obtain ⟨ps,pos,rfl⟩ := alt
        rw [ordered] at ok
        exact .expand (ih ok)
      have single := fun ps => not_exists.mp (not_exists.mp alt ps)
      obtain ⟨pat,body,tail⟩ := head same single ok
      exact .visit single pat (child _ _ body) fun more => ih (tail more)

end VisitScan
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
