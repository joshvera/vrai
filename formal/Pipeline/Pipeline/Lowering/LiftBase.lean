import Pipeline.Lowering.SimSeq
import Pipeline.Lowering.SimBind
import Pipeline.Lowering.SimUnion
import Pipeline.Lowering.SimRec
import Pipeline.Lowering.SimCall
import Pipeline.Lowering.SimUpd
import Pipeline.Lowering.SimMinMax
import Pipeline.Lowering.SimCard
import Pipeline.Lowering.SimRange
import Pipeline.Lowering.Pattern
import Pipeline.Lowering.SimMapLit

/-!
# Shared pieces of the lifts of expressions and steps (F0020, L3)

Names of parameters, lists of operands, and binder domains, used by both `liftP` and `liftSW`.
-/

namespace Pipeline.Lowering

open TypedTLA (Val Var FnEnv ValEnv evalM Cfg)
open SpockIR (Ctx Env LocalId evalF evalsF TyId Program)

/-- The variables of the parameters of a callee inlined at depth `k`. -/
def paramVars (k n : Nat) : List Var := (List.range n).map fun i => nm k s!"p{i}"

/-- The name `elab` binds a recursive function by: its own, without the path before it. -/
def recName (fn : SpockIR.Function) : Var := (fn.name.splitOn "::").getLast?.getD fn.name

/-- Peel the `do` blocks of a lift into hypotheses. -/
macro "peel" h:ident : tactic =>
  `(tactic| simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at $h:ident)

/-- The type of the state: the type expression naming the state's definition. -/
def stateTy (P : SpockIR.Program) : TyId :=
  (P.tys.toList.findIdx? fun t => match t with
    | .defn d => d == P.state
    | _ => false).getD 0

variable {C : Cx} {N : Nat} {sc : Scope}

/-! ### Lists of operands -/

theorem sims_of_mapM {rec : SpockIR.Expr → Option TypedTLA.Expr}
    (hrec : ∀ e t, rec e = some t → Sim C N sc e t) : ∀ {es : List SpockIR.Expr}
    {ts : List TypedTLA.Expr}, es.mapM rec = some ts → Sims C N sc es ts
  | [], ts, h => by simp at h; subst h; trivial
  | e :: es, ts, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨t, ht, ts', hts, rfl⟩ := h
    exact ⟨hrec e t ht, sims_of_mapM hrec hts⟩

theorem simL_of_sims : ∀ {es : List SpockIR.Expr} {ts : List TypedTLA.Expr},
    Sims C N sc es ts → SimL C N sc es ts
  | [], [], _ => simL_nil
  | _ :: _, _ :: _, h => simL_cons h.1 (simL_of_sims h.2)
  | [], _ :: _, h | _ :: _, [], h => h.elim

/-! ### Binder domains -/

/-- The lift of a binder's domain and its element type, `rec` lifting a set expression. -/
def liftDom (C : Cx) (rec : SpockIR.Expr → Option TypedTLA.Expr) :
    SpockIR.Domain → Option (TyId × TypedTLA.Expr)
  | .set e => do
    let te ← rec e
    let el ← setElem C (tyOf e)
    pure (el, te)
  | .type t => match SpockIR.typeVals C.c typeBudget t with
    | .ok vs => if vtBE C.c.prog t vs && chainB vs then
        (qv (.set (bkL C.c.prog vs))).map fun e => (t, e)
      else none
    | .error _ => none
  | .seq _ => none

theorem liftDom_sound {rec : SpockIR.Expr → Option TypedTLA.Expr}
    (hrec : ∀ e t, rec e = some t → Sim C N sc e t) {d : SpockIR.Domain} {el : TyId}
    {td : TypedTLA.Expr} (h : liftDom C rec d = some (el, td)) : SimD C N sc d el td := by
  cases d with
  | set e =>
    simp only [liftDom, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨te, hte, el', he, rfl, rfl⟩ := h
    exact simD_set (hrec e te hte) he
  | type t =>
    simp only [liftDom] at h
    split at h
    · next vs hv =>
      split at h
      · next hb =>
        simp only [Bool.and_eq_true] at hb
        obtain ⟨e, he, hq⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at hq
        obtain ⟨rfl, rfl⟩ := hq
        exact simD_type hv hb.1 hb.2 he
      · cases h
    · cases h
  | seq e => simp [liftDom] at h

end Pipeline.Lowering
