import Pipeline.Surface.Tr.Whole.Records.BodyBoundTemporal

/-! F0019, #440. Localize a charged endpoint from a successful formula
check to a nested operand in its own file. A reference can transfer
control to a registered body in another unit. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
open _root_.Surface BodyHistory BodyHistory.Slots
open _root_.Surface.Check (St M)

open BodyExpr.Lexical (Keeps)
open BodyExpr.Registry (Indexed Listed)

namespace Lower

variable {st s t : St} {k : FocusAt true} {key : String} {j u n : Nat}

variable {err : BodyLimits.Problem} {value : Check.BoundPayload}

/-- The note at the caller and the first insertion in the formula body
are separate effects. Keep the exact state after the note. -/
theorem fairnessWriter {ty d p loc}
    (idx : Indexed st s)
    (run : (Check.fairnessInAt (n+1) (.mk (.path p) loc) ty d).run s = .ok ((),t))
    (hit : Inserted key value s t) :
    ∃ name f u a b,
      (Check.qualify p).run s = .ok (name,s) ∧
      (Check.noteRes p.span (.fn name)).run s = .ok ((),a) ∧
      s.callables.get? name = some (.formula f true u) ∧ Listed st u f ∧
      (Check.fairnessInAt n (Check.blockTail f.body) ty (d+1)).run {a with cur := u} =
        .ok ((),b) ∧ Inserted key value {a with cur := u} b := by
  rw [Check.fairnessInAt.eq_def] at run
  dsimp only at run
  split at run
  · contradiction
  obtain ⟨name,_,read,rest⟩ := bindRun run
  cases BodyRecords.qualifyRead read
  obtain ⟨⟨⟩,a,note,after⟩ := bindRun rest
  have same : a.callables = s.callables ∧ a.boundExprs = s.boundExprs := by
    simp only [Check.noteRes,StateT.run_bind,StateT.run_get,pure_bind] at note
    repeat' first | split at note | (cases note; exact ⟨rfl,rfl⟩)
  rw [StateT.run_bind,StateT.run_get,pure_bind,same.1] at after
  split at after
  · rename_i f u found
    obtain ⟨b,inside,rfl⟩ := Pass.inUnitEffect after
    exact ⟨name,f,u,a,b,read,note,found,idx.2.2.2 _ _ _ _ found,inside,
      by change a.boundExprs.get? key = none; rw [same.2,hit.absent],hit.present⟩
  contradiction

theorem Operand.other {x : ExprKind} (ne : u ≠ err.unit) :
    Operand ((ordinaryName err.unit err.span).home u) x := by
  let focus := (ordinaryName err.unit err.span).home u
  have dead : ¬ focus.live := fun live => ne live.1
  have ty (a : TypeExpr) : Good focus a := .source fun live => (dead live).elim
  have expr (a : Expr) : Good focus a := .inr fun live => (dead live).elim
  cases x <;> try trivial
  case genericPath p ts opt =>
    cases opt
    · trivial
    exact fun a _ => ty a
  case closure ps body =>
    refine ⟨?_,expr body⟩
    rintro ⟨_,t,_⟩ _
    exact ty t
  case quant =>
    rintro ⟨_,dom,_⟩ _
    refine ⟨trivial,?_⟩
    cases dom with
    | type t => exact ty t
    | in_ a => exact expr a

def Spent (err : BodyLimits.Problem) (root : Expr) : Prop :=
  ∃ x, Below root x ∧ ¬ Operand ((ordinaryName err.unit err.span).home err.unit) x.k

theorem interiorOf {root : Expr} (free : u = err.unit → ¬ Spent err root) :
    Interior ((ordinaryName err.unit err.span).home u) root := by
  intro x part
  by_cases unit : u = err.unit
  · subst u
    exact Classical.byContradiction fun no => free rfl ⟨x,part,no⟩
  exact Operand.other unit

inductive FormulaRun (n : Nat) (root : Expr) (s t : St) : Prop where
  | fairness {ty d} : (Check.fairnessInAt n root ty d).run s = .ok ((),t) → FormulaRun n root s t
  | fair {ty d v} : (Check.fairAt n root ty d).run s = .ok (v,t) → FormulaRun n root s t
  | temporal {ty d around changes v} :
      (Check.temporalAt n root ty d around changes).run s = .ok (v,t) → FormulaRun n root s t

theorem FormulaRun.origin {root} (run : FormulaRun n root s t)
    (idx : Indexed st s) (inputs : Inputs (ordinaryName err.unit err.span) s)
    (hit : Inserted key value s t) (used : ¬ OutsideName err value.2.1 value.1) :
    (s.cur = err.unit ∧ Spent err root) ∨
      ∃ f, Listed st err.unit f ∧ Spent err (Check.blockTail f.body) := by
  apply Classical.byContradiction
  intro no
  have ctx : Context st (.bound key (ordinaryName err.unit err.span)) s.cur s := by
    refine ⟨inputs.start hit.absent,idx,?_⟩
    intro u f listed
    apply Interior.region
    apply interiorOf
    rintro rfl spent
    exact no (.inr ⟨f,listed,spent⟩)
  have first : Interior ((ordinaryName err.unit err.span).home s.cur) root :=
    interiorOf fun eq spent => no (.inl ⟨eq,spent⟩)
  apply used
  have last : Context st (.bound key (ordinaryName err.unit err.span)) s.cur t := by
    cases run with
    | fairness ok => exact Lower.fairness _ _ n first.region _ _ ctx ok
    | fair ok => exact Lower.fair n first.region ctx ok
    | temporal ok => exact Lower.temporal _ _ n first.region _ _ _ _ ctx ok
  have frame : Frame key ((ordinaryName err.unit err.span).home s.cur) t := last.frame
  exact frame.payload hit.present

end Lower

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
