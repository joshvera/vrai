import Pipeline.Lowering.SimBind

/-!
# Comprehensions over two binders (F0020, L3)

`elabModel` writes `{v for x: T, y in d if p}` with the outer binder over a type unrolled: the
union, over the type's values `c` in order, of `let x = c in {v : y ∈ d, p}`. spock flattens
the values over both binders and normalises once. Union is the set of the members of both
sides, so the union of the per-element comprehensions has the members of the flattened list
(`mem_union_parts`), and the canonical lists agree (`canonSet_eq_of`).
-/

namespace Pipeline.Lowering

open TypedTLA (Val Var FnEnv ValEnv EvalRes evalM Cfg canonSet)
open SpockIR (Ctx Env LocalId evalF domainF TyId Program)
open Pipeline.IR (Inc bind_ok pure_ok throw_ok flatM)

/-- The union, over the literals `cs`, of `inner` with `x` bound to each, as `elab` writes an
unrolled outer binder. -/
def unionE (x : Var) (cs : List TypedTLA.Expr) (inner : TypedTLA.Expr) : TypedTLA.Expr :=
  cs.foldr (fun c acc => .setUnion (.letIn x c inner) acc) .setEmpty

variable {C : Cx} {N : Nat} {sc : Scope}

/-- The union over the outer binder's values: a canonical set whose members are the images of
the IR's flattened values. -/
theorem union_parts {l₁ l₂ : LocalId} {t : TyId} {d : SpockIR.Domain}
    {filt : Option SpockIR.Expr} {v : SpockIR.Expr} {td tp tv : TypedTLA.Expr} {x₁ x₂ : Var}
    {el vt : TyId} (hl₁ : l₁ < N) (hf₁ : freshFor sc l₁ x₁ = true)
    (hd : SimD C N ((l₁, x₁, t) :: sc) d el td) (hl : l₂ < N)
    (hf : freshFor ((l₁, x₁, t) :: sc) l₂ x₂ = true)
    (hp : SimFilt C N ((l₂, x₂, el) :: (l₁, x₁, t) :: sc) filt tp)
    (hv : Sim C N ((l₂, x₂, el) :: (l₁, x₁, t) :: sc) v tv)
    (hvt : tyEqv C.c.prog tyFuel (tyOf v) vt = true)
    {m₂ m' fuel : Nat} {δ : GEnv C fuel} {ρ : ValEnv} {env : Env} (hR : Rel C N sc ρ env) :
    ∀ {xs : List IVal} {cs : List TypedTLA.Expr} {vals : List IVal}, VTE C.c.prog t xs →
      qvL (bkL C.c.prog xs) = some cs →
      flatM (fun x => domainF m₂ C.c fuel (env.put l₁ x) d >>= flatM fun y =>
        match (generalizing := false) filt with
        | some p => do
          if ← (← evalF m' C.c fuel ((env.put l₁ x).put l₂ y) p).asBool then
            return [← evalF m' C.c fuel ((env.put l₁ x).put l₂ y) v]
          else return []
        | none => do return [← evalF m' C.c fuel ((env.put l₁ x).put l₂ y) v]) xs = .ok vals →
      ∃ ys, evalM Pipeline.Surface.elabCfg δ ρ (unionE x₁ cs (.comp x₂ td tp tv)) = .ok (.set ys) ∧
        Inc ys ∧ (∀ z, z ∈ ys ↔ z ∈ bkL C.c.prog vals) ∧ VTE C.c.prog vt vals
  | [], cs, vals, _, hq, h => by
    simp only [bkL, qvL, Option.some.injEq] at hq
    subst hq
    cases pure_ok.1 h
    exact ⟨[], rfl, List.Pairwise.nil, fun z => by simp [bkL], trivial⟩
  | x :: xs, cs, vals, hx, hq, h => by
    simp only [bkL, qvL, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hq
    obtain ⟨c, hc, cs', hcs, rfl⟩ := hq
    simp only [flatM] at h
    obtain ⟨r, hr, h⟩ := bind_ok.1 h
    obtain ⟨rest, hrest, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    obtain ⟨ys2, hd2, hr⟩ := bind_ok.1 hr
    obtain ⟨ec, vr⟩ := comp_core (δ := δ) hd hl hf hp hv hvt (hR.put hl₁ hf₁ hx.1) hd2 hr
    obtain ⟨ys, ey, iy, my, vrest⟩ := union_parts hl₁ hf₁ hd hl hf hp hv hvt hR hx.2 hcs hrest
    have hcx : evalM Pipeline.Surface.elabCfg δ ρ c = .ok (bk C.c.prog x) :=
      eval_qv _ (canon_bk x hx.1) hc
    refine ⟨canonSet (canonSet (bkL C.c.prog r) ++ ys), ?_, Pipeline.IR.inc_canonSet _,
      fun z => ?_, vr.append vrest⟩
    · have hl : evalM Pipeline.Surface.elabCfg δ ρ (.letIn x₁ c (.comp x₂ td tp tv)) =
          .ok (.set (canonSet (bkL C.c.prog r))) := by
        show (match evalM Pipeline.Surface.elabCfg δ ρ c with
          | .ok v₁ => evalM Pipeline.Surface.elabCfg δ (ρ.extend x₁ v₁) (.comp x₂ td tp tv)
          | .err => .err) = _
        rw [hcx]; exact ec
      show (match evalM Pipeline.Surface.elabCfg δ ρ (.letIn x₁ c (.comp x₂ td tp tv)),
          evalM Pipeline.Surface.elabCfg δ ρ (unionE x₁ cs' (.comp x₂ td tp tv)) with
        | .ok (.set xs), .ok (.set ys) => EvalRes.ok (.set (canonSet (xs ++ ys)))
        | _, _ => EvalRes.err) = _
      rw [hl, ey]
    · simp only [TypedTLA.mem_canonSet, List.mem_append, my, bkL_eq_map, List.map_append]

/-- `{v for x: T, y in d if p}`, the outer binder over a type, as `elab`'s union over the
type's values. -/
theorem sim_setOf2 {l₁ l₂ : LocalId} {t : TyId} {d : SpockIR.Domain}
    {filt : Option SpockIR.Expr} {v : SpockIR.Expr} {td tp tv : TypedTLA.Expr} {x₁ x₂ : Var}
    {el ty vt : TyId} {vs : List IVal} {cs : List TypedTLA.Expr}
    (htv : SpockIR.typeVals C.c typeBudget t = .ok vs) (hb : vtBE C.c.prog t vs = true)
    (hq : qvL (bkL C.c.prog vs) = some cs)
    (hl₁ : l₁ < N) (hf₁ : freshFor sc l₁ x₁ = true)
    (hd : SimD C N ((l₁, x₁, t) :: sc) d el td) (hl : l₂ < N)
    (hf : freshFor ((l₁, x₁, t) :: sc) l₂ x₂ = true)
    (hp : SimFilt C N ((l₂, x₂, el) :: (l₁, x₁, t) :: sc) filt tp)
    (hv : Sim C N ((l₂, x₂, el) :: (l₁, x₁, t) :: sc) v tv)
    (he : setElem C ty = some vt) (hvt : tyEqv C.c.prog tyFuel (tyOf v) vt = true) :
    Sim C N sc (.mk (.setOf [(l₁, .type t), (l₂, d)] filt v) ty)
      (unionE x₁ cs (.comp x₂ td tp tv)) := by
  intro n fuel δ ρ env w hR h
  untype h
  obtain ⟨m, m₂, m', xs, vals, h1, h2, rfl⟩ := Pipeline.IR.inv_setOf2 h
  have hxs : xs = vs := by
    cases m with
    | zero => rw [domainF] at h1; exact (throw_ok.1 h1).elim
    | succ m => rw [domainF] at h1; exact typeVals_eq htv h1 ▸ rfl
  subst hxs
  obtain ⟨ys, ey, iy, my, vv⟩ := union_parts (δ := δ) hl₁ hf₁ hd hl hf hp hv hvt hR
    (vtE_of xs hb) hq h2
  obtain ⟨hb', hv', hi'⟩ := bk_normSet vv
  refine ⟨?_, setElem_mk he hv' hi'⟩
  rw [ey]
  simp only [bk, hb', Pipeline.IR.canonSet_eq_of iy my]

end Pipeline.Lowering
