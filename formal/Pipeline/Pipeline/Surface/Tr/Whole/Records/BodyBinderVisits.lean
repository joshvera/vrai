import Pipeline.Surface.Tr.Whole.Records.BodyBinderOrder

/-! F0019, #440. Comprehensions check the filter before the result.
A quantifier checks its entire block under the new binders. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St V M)
open BodyHistory BodyHistory.Slots Arguments
open BodyLimits.Occurrence (Node)
open Conditions (Part)

namespace BinderVisit
variable {b a z : St} {bs : List Binder} {s : Span} {e : Expr} {g : Option Expr}
  {w : Option Check.Ty} {d : Nat} {v : V} {seq : Bool} {body : _root_.Surface.Block}

theorem inScope {α : Type} {f : M α} {out} {xs : List Node}
    (valid : Index.State (Index.extent b) b) (run : (Check.scope f).run b = .ok (out,z))
    (inside : ∀ a u, Index.extent b ≤ Index.extent a → Index.State (Index.extent a) a →
      f.run a = .ok (out,u) → Visits a xs u) : Visits b xs z := by
  obtain ⟨a,u,enter,hit,leave⟩ := scopeRun run
  obtain ⟨le,ok,_⟩ := Index.Safe.enter (Index.Extent.refl _) valid enter
  exact .skip (NamedDispatch.quiet Pass.Safe.enter (fun {_ _} => Safe.enter) enter)
    ((inside a u le ok hit).finish (NamedDispatch.quiet Pass.Safe.leave (fun {_ _} => Safe.leave) leave))

theorem withBinders {α : Type} {f : List Check.Ty × List String → M α} {out} {xs : List Node}
    (valid : Index.State (Index.extent b) b)
    (run : (Check.bindersAt d bs seq >>= f).run b = .ok (out,z))
    (inside : ∀ res a, Index.extent b ≤ Index.extent a → Index.State (Index.extent a) a →
      (f res).run a = .ok (out,z) → Visits a xs z) : Visits b (inputs bs ++ xs) z := by
  obtain ⟨res,a,first,rest⟩ := bindRun run
  obtain ⟨le,ok,_⟩ := (Index.step d).bindersAt _ _ (Index.Extent.refl _) valid first
  exact (binders valid first).append (inside res a le ok rest)

def result (g : Option Expr) (e : Expr) : List Node :=
  g.toList.map Node.expr ++ [.expr e]

def collect (seq : Bool) (e : Expr) (bs : List Binder) (g : Option Expr) :=
  if seq then ExprKind.seqOf e bs g else ExprKind.setOf e bs g

theorem comprehension (valid : Index.State (Index.extent b) b)
    (dest : Index.Good (Index.extent b) w)
    (run : (Check.exprBodyAt (d+1) (.mk (collect seq e bs g) s) w).run b = .ok (v,z)) :
    Visits b (inputs bs ++ result g e) z := by
  cases seq <;> rw [Check.exprBodyAt.eq_def] at run <;> dsimp only [collect,Expr.k,Bool.false_eq_true,↓reduceIte] at run
  all_goals
    apply inScope valid run
    intro a u le ok hit
    apply withBinders ok hit
    intro res m later good rest
    clear run hit
    cases g <;> dsimp only at rest
    case some f =>
      obtain ⟨_,_,test,rest⟩ := bindRun rest
      have bool : Index.Good (Index.extent m) (some Check.Ty.bool) := by checker_index
      obtain ⟨more,next,_⟩ := (Index.step d).exprAt _ _ bool (Index.Extent.refl _) good test
      obtain ⟨_,_,item,last⟩ := bindRun rest
      cases last
      refine .cons (.part (x := .expr f) test good bool) (.cons (.part (x := .expr e) item next ?_) .nil)
      split <;> checker_index
    obtain ⟨_,_,item,last⟩ := bindRun rest
    cases last
    refine .cons (.part (x := .expr e) item good ?_) .nil
    split <;> checker_index

theorem quantifier {q : Quant} (valid : Index.State (Index.extent b) b)
    (run : (Check.exprBodyAt (d+1) (.mk (.quant q bs body) s) w).run b = .ok (v,z)) :
    Visits b (inputs bs ++ [.block body]) z := by
  cases q <;> rw [Check.exprBodyAt.eq_def] at run <;> dsimp only [Expr.k] at run
  all_goals
    apply inScope valid run
    intro a u le ok hit
    apply withBinders ok hit
    intro res m later good rest
    clear run hit
    cases res
    try dsimp only at rest
    obtain ⟨_,_,item,last⟩ := bindRun rest
    try split at last
    all_goals first
      | (cases last; exact .cons (.part (x := .block body) item good (by checker_index)) .nil)
      | (obtain ⟨_,_,_,bad⟩ := bindRun last; obtain ⟨_,_,bad,_⟩ := bindRun bad; contradiction)

end BinderVisit
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
