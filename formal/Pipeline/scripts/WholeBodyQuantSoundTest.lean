import Lean.CoreM
import Lean.Util.CollectAxioms
import Pipeline.Surface.Tr.Whole.Records.BodyQuantSound

/-! F0019, #440. These results depend on the whole-model imports.
Keep them in the same gate as the independent collection cases. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant

open _root_.Surface TypedTLA
open _root_.Surface.Check (St)
open BodyLimits (RequestRoots)

/-- Predicate-depth control. The combined proof must accept the
residual fuel without a preselected guard path or a successor index. -/
private theorem predicateBudget {p : Input} {rs : RequestRoots p.st} {n : Nat} {c : Cx}
    {b mid out : St} {raw v : Check.V} {Φ : FnTyEnv} {Γ : TyEnv} {τ : Ty}
    {l : SExpr} {xs : List SExpr} {sp setPos : Span}
    (selected : BodySound.Selected p rs)
    (here : BodyExpr.ExprReached rs (checkDepth-3) b (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp)
      (some .bool) raw mid v out n Φ Γ c τ)
    (lhs : LiteralTree (fun _ => True) l)
    (rhs : LiteralTree (fun _ => True) (.mk (.set xs) setPos)) :
    BodyExpr.Ready n Φ Γ c (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp) τ := by
  exact selectedMembership selected here (by unfold PendingWrite; decide) lhs rhs

#eval show Lean.CoreM Unit from do
  let names := [``domainInconclusive, ``actionChildren,
    ``selectedMembership, ``selectedGuard, ``predicateBudget,
    ``expressionChildren, ``soundOfChildren]
  for name in names do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
  IO.println s!"Verified {names.length} quantifier integration axiom reports"

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
