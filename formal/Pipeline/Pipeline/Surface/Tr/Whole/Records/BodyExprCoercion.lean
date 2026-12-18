import Pipeline.Surface.Tr.Whole.Records.BodyExprLexical
import Pipeline.Surface.Tr.Whole.Records.BodyExprWrites

/-! F0019, #440. Carry the source of each coercion through checker calls,
including a declaration reached while resolving a constant or an alias. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr.Coercion
open _root_.Surface
open _root_.Surface.Check (St M Diag Ty)
open BodyHistory (bindRun)
open Lexical (Keeps)

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

open Lean Elab Tactic in
elab "coercion_effect" : tactic => do
  let g ← getMainGoal
  Lexical.preserveProof ((``CoercionsTyped).getPrefix ++ `Coercion.Safe) g
  replaceMainGoal []

local notation "Typed" => Keeps CoercionsTyped

theorem Safe.bind {name ty plain} : Typed (Check.bind name ty plain) := by
  unfold Check.bind; coercion_effect

theorem Safe.enter : Typed Check.enter := by
  unfold Check.enter; coercion_effect

theorem Safe.leave : Typed Check.leave := by
  unfold Check.leave; coercion_effect

variable {α : Type} {f : M α}

theorem Safe.scope (h : Typed f) : Typed (Check.scope f) := by
  unfold Check.scope; coercion_effect

theorem Safe.inUnit {u} (h : Typed f) : Typed (Check.inUnit u f) := by
  unfold Check.inUnit; coercion_effect

theorem Safe.withBody {b} (h : Typed f) : Typed (Check.withBody b f) := by
  unfold Check.withBody; coercion_effect

theorem Safe.withSelfTy {t} (h : Typed f) : Typed (Check.withSelfTy t f) := by
  unfold Check.withSelfTy; coercion_effect

theorem Safe.withSubst {sub} (h : Typed f) : Typed (Check.withSubst sub f) := by
  unfold Check.withSubst; coercion_effect

theorem Safe.inDeclaration {u sub} (h : Typed f) : Typed (Check.inDeclaration u sub f) := by
  unfold Check.inDeclaration; coercion_effect

/-- A successful value check obtains its source type from the
body at the smaller checker depth. -/
theorem checkedExpr {d x w} (body : Typed (Check.exprBodyAt d x w)) :
    Typed (Check.exprAt (d+2) x w) := by
  intro s pre v t run
  obtain ⟨i,raw,a,depth,trace⟩ := traceExpr run
  cases Nat.add_right_cancel depth
  exact trace.coercions (body pre trace.body)

theorem checkedInner {d x w} (body : Typed (Check.exprBodyAt d x w)) :
    Typed (Check.exprInnerAt (d+1) x w) := by
  intro s pre v t run
  obtain ⟨_,ok⟩ := innerRun run
  exact ((body pre ok).inner ok run).1

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr.Coercion
