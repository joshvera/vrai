import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleAction

/-! F0019, #440. Follow the statement suffix after a selected match.
Keep the guard scan as well as the expression sites on every line. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory hiding visit
open BodyHistory.Slots BodyHistory.RecordingFrame BodyLimits.Occurrence

variable {c : Cx} {sp : Span} {k : Focus} {n d : Nat} {act : Bool} {b a z : St}
  {xs : List SStmt} {ret : Check.Ty} {out : Option V} {tail : SExpr}

namespace LocalChecks

theorem line {s : SStmt} (checks : LocalChecks c sp k) (limit : d < checkDepth)
    (sep : child (localSite c sp k.mode) (statements n s))
    (run : (if act then Check.stepStmtAt d s else BodyStmt.binding d s).run b = .ok ((),a)) :
    Carries (policy c sp) (Ready c k) b a := by
  cases act with
  | true =>
    cases d with
    | zero => simp only [↓reduceIte,Check.stepStmtAt.eq_def] at run; contradiction
    | succ d => exact checks.actionLine limit sep run
  | false =>
    have src := sep.stmt
    have walk : SiteWalk c sp k (BodyStmt.binding d s) := by
      cases s with
      | let_ p ann e pos =>
        obtain ⟨types,valueSrc⟩ := src.takeStmt_let_
        unfold BodyStmt.binding
        apply SiteWalk.bind
        · cases ann with
          | none => exact SiteWalk.ret _
          | some t => exact (checks.ty (by omega) (types t rfl)).bind fun _ => SiteWalk.ret _
        intro hint
        exact (checks.value (by omega) valueSrc hint).bind fun _ => Alias.letNames _ _ _ _
      | _ => exact atSite (Walks.failure _)
    exact walk run

theorem remaining (checks : LocalChecks c sp k) (limit : d < checkDepth)
    (trace : Suffixes d ret tail z act out b xs)
    (sep : ByRole.Apart sp (suffixSites n xs tail) .pattern) :
    Carries (policy c sp) (Ready c k) b z := by
  induction trace with
  | value run =>
    rw [suffixNil] at sep
    exact checks.value (Nat.le_of_lt limit) (child.expr fun _ => sep) _ run
  | action run =>
    rw [suffixNil] at sep
    exact checks.actionTail limit (child.expr fun _ => sep) _ run
  | cons run _ _ ih =>
    rw [suffixCons] at sep
    obtain ⟨first,rest⟩ := sep.seq ByRole.growsStmt
      (ByRole.Grows.seq (ByRole.growsList fun _ => ByRole.growsStmt) ByRole.growsVisit)
    exact (checks.line limit (fun _ => first) run).trans (ih rest)

theorem installed (b : St) (ws : List BodyBindings.Write) :
    Carries (policy c sp) (Ready c k) b (ws.foldl BodyBindings.push b) := by
  induction ws generalizing b with
  | nil => exact .refl _
  | cons x xs ih =>
    apply Carries.trans _ (ih _)
    intro active
    exact ⟨active.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      unchanged (f := modify (fun s => BodyBindings.push s x)) (y := ()) rfl rfl⟩

theorem beforeMatch {p : _root_.Surface.Pattern} {x arms loc ann w}
    (checks : LocalChecks c sp k) (limit : d ≤ checkDepth)
    (good : Good (localSite c sp k.mode) (ann : Ann))
    (start : BeforeRhs (p := p) act d b ann (.mk (.match_ x arms) loc) w z) :
    Carries (policy c sp) (Ready c k) b z := by
  have annWalk : SiteWalk c sp k (ann.mapM (Check.tyAt d)) := by
    cases ann with
    | none => exact SiteWalk.ret _
    | some t => exact (checks.ty limit (good _ rfl)).bind fun _ => SiteWalk.ret _
  cases act with
  | false => exact annWalk start
  | true =>
    obtain ⟨_,_,read,probe⟩ := start
    cases d with
    | zero => rw [Check.actionCallAt.eq_def] at probe; contradiction
    | succ d =>
      rw [Check.actionCallAt.eq_def] at probe
      cases probe
      exact annWalk read

end LocalChecks

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed

