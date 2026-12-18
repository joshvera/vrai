import Pipeline.Surface.Tr.Whole.Records.BodyBoundModelOrigin

/-! F0019, #440. Only a plain reference or the head path of a generic method
can issue a direct resolution write in model lowering. Their subexpressions
and binder domains are checked by ordinary expression and type visits. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
open _root_.Surface BodyHistory BodyHistory.Slots
open _root_.Surface.Check (St M)

open BodyExpr.Lexical (Keeps)
open BodyExpr.Registry (Indexed Listed)

namespace Lower

open BodyLimits.Occurrence

variable {st : St} {k : FocusAt true} {x y e : Expr} {err : BodyLimits.Problem}
  {sp : Span} {d : Nat}

inductive Direct (sp : Span) (e : Expr) : Prop where
  | path {p} : e.k = .path p → p.span = sp → Direct sp e
  | generic {p ts m} : e.k = .genericPath p ts (some m) → p.span = sp → Direct sp e

def Reference (sp : Span) (root : Expr) : Prop :=
  ∃ x, Below root x ∧ Direct sp x

theorem Child.good (step : Child e x) (src : Good k e) : Good k x := by
  have h := src.ofExpr
  cases step with
  | seq eq mem => rw [eq] at h; exact h.takeExprKind_seq _ mem
  | arg eq mem => rw [eq] at h; exact (h.takeExprKind_call.2 _ mem).argValue
  | quant eq => rw [eq] at h; exact h.takeExprKind_quant.2.blockTail
  | within eq => rw [eq] at h; exact h.takeExprKind_within.blockTail
  | block eq => rw [eq] at h; exact h.takeExprKind_block.blockTail
  | unary eq => rw [eq] at h; exact h.takeExprKind_unary
  | left eq => rw [eq] at h; exact h.takeExprKind_binary.1
  | right eq => rw [eq] at h; exact h.takeExprKind_binary.2

theorem Below.good (part : Below e x) (src : Good k e) : Good k x := by
  induction part with
  | here => exact src
  | next step _ ih => exact ih (step.good src)

theorem interior (src : Good k e) : Interior k e := by
  intro a part
  have h := (part.good src).ofExpr
  cases eq : a.k <;> rw [eq] at h <;> try trivial
  case genericPath p ts m =>
    cases m
    · trivial
    exact h.takeExprKind_genericPath.2
  case quant => exact h.takeExprKind_quant.1

theorem Direct.clear (ref : Direct sp e) (src : Good k e) : k.named sp := by
  have h := src.ofExpr
  cases ref with
  | path eq same => rw [eq] at h; exact same ▸ h.takeExprKind_path
  | generic eq same => rw [eq] at h; exact same ▸ h.takeExprKind_genericPath.1

theorem Reference.clear (ref : Reference sp e) (src : Good k e) : k.named sp := by
  obtain ⟨a,part,hit⟩ := ref
  exact hit.clear (part.good src)

theorem Spent.used (paid : Spent err e) :
    ¬ Good ((ordinaryName err.unit err.span).home err.unit) e := by
  obtain ⟨a,part,bad⟩ := paid
  exact fun ok => bad (interior ok a part)

theorem Reference.used (ref : Reference sp e) (u : Nat) :
    ¬ Good ((ordinaryName u sp).home u) e := by
  intro src
  exact ref.clear src ⟨rfl,rfl⟩ rfl

theorem charged {u} (used : ¬ Good ((ordinaryName u sp).home u) e) (d : Nat) :
    ByRole.Cost sp (BodyLimits.Occurrence.visit d (.expr e)) 1 .resolution := by
  intro l r run
  apply Nat.lt_of_not_ge
  intro le
  have zero : ByRole.Room sp (BodyLimits.Occurrence.visit d (.expr e)) 0 .resolution := ⟨l,r,run,le⟩
  exact used (child.expr (d := d) fun _ => zero.none ByRole.growsVisit)

private theorem pathCost : ByRole.Cost sp (add .resolution sp) 1 .resolution := by
  intro a b run
  cases run
  change a.count (ByRole.pin sp .resolution) + 1 ≤
    (ByRole.pin sp .resolution :: a).count (ByRole.pin sp .resolution)
  simp

/-- The head path spends the resolution slot, even if a nested argument
is itself a range type whose bound will be checked during instantiation. -/
theorem Direct.arguments (ref : Direct err.span e)
    (room : ByRole.Room err.span (BodyLimits.Occurrence.visit d (.expr e)) 1 .resolution) :
    Interior ((ordinaryName err.unit err.span).home err.unit) e := by
  intro a part
  cases part with
  | next step _ =>
    cases ref with
    | path eq _ => cases step <;> simp_all
    | generic eq _ => cases step <;> simp_all
  | here =>
    obtain ⟨kind,loc⟩ := e
    cases ref with
    | path eq _ => rw [eq]; trivial
    | generic eq same =>
      cases eq
      cases d with
      | zero => obtain ⟨_,_,run,_⟩ := room; contradiction
      | succ n =>
        rw [BodyLimits.Occurrence.visit, same] at room
        have payload := (room.split ByRole.growsAdd
          (ByRole.Grows.seq ByRole.growsAdd (ByRole.growsList fun _ => ByRole.growsVisit))).2
        have zero := (payload.split pathCost (ByRole.growsList fun _ => ByRole.growsVisit)).2
        intro t mem
        exact child.ty (d := n) fun _ =>
          (zero.each (fun _ => ByRole.growsVisit) t mem).none ByRole.growsVisit

end Lower

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
