import Pipeline.Lowering.SimSets

/-!
# The lift of `len` and `is_empty` on sets and maps (F0020, L3)

`elab` writes `len` of a set as Typed TLA's `setCard`, and of a map as `setCard` of its keys.
Both count a canonical set, which is the IR set's elements: the lift needs no bound on the
element type. `is_empty` is `s == {}` (or `m == [:]`), as spock lowers it to `len(s) == 0`.
-/

namespace Pipeline.Lowering

open TypedTLA (Val Var FnEnv ValEnv evalM Cfg EvalRes)
open SpockIR (Ctx Env LocalId evalF TyId Program)
open Pipeline.IR (Inc bind_ok pure_ok unsup_ok undef_ok)

variable {C : Cx} {N : Nat} {sc : Scope}

theorem nodup_inc {L : List Val} (h : Inc L) : L.Nodup :=
  h.imp fun {a b} hab => by rintro rfl; simp [(TypedTLA.Val.cmp_eq_iff a a).mpr rfl] at hab

/-- **`len` of a set**: Typed TLA's `setCard`, as `elab` writes it. -/
theorem sim_lenCard {a : SpockIR.Expr} {ta : TypedTLA.Expr} {ty el : TyId}
    (ha : Sim C N sc a ta) (he : setElem C (tyOf a) = some el) (ht : IsInt C.c.prog ty) :
    Sim C N sc (.mk (.builtin .len [a]) ty) (.setCard ta) := by
  intro n fuel δ ρ env w hR h
  untype h
  obtain ⟨m, x, hx, h⟩ := Pipeline.IR.inv_builtin1 (b := .len) (fun h => nomatch h)
    (fun _ h => nomatch h) h
  obtain ⟨xs, rfl, ea, va, ia⟩ := ha.set (δ := δ) he hR hx
  simp only [SpockIR.builtinVals, pure_ok] at h
  subst h
  refine ⟨?_, ht⟩
  simp [evalM, ea, Pipeline.IR.canonSet_inc (inc_bkL va ia), length_bkL, bk]

/-- **`len` of a map**: `setCard` of its keys, as `elab` writes it. -/
theorem sim_lenCardMap {a : SpockIR.Expr} {ta : TypedTLA.Expr} {ty kt vt : TyId}
    (ha : Sim C N sc a ta) (he : mapTys C (tyOf a) = some (kt, vt)) (ht : IsInt C.c.prog ty) :
    Sim C N sc (.mk (.builtin .len [a]) ty) (.setCard (.mapDom ta)) := by
  intro n fuel δ ρ env w hR h
  untype h
  obtain ⟨m, x, hx, h⟩ := Pipeline.IR.inv_builtin1 (b := .len) (fun h => nomatch h)
    (fun _ h => nomatch h) h
  obtain ⟨es, rfl, ea, va, ia⟩ := ha.map (δ := δ) he hR hx
  simp only [SpockIR.builtinVals, pure_ok] at h
  subst h
  refine ⟨?_, ht⟩
  obtain ⟨kv, ki⟩ := keys_vt va ia
  have hc := Pipeline.IR.canonSet_inc (inc_bkL kv ki)
  simp [evalM, ea, mapDomain_bkP, hc, length_bkL, bk]

/-! ### `is_empty` -/

/-- `len(s) == 0`, spock's lowering of `s.is_empty()`. -/
def lenZero : SpockIR.BinOp → SpockIR.Expr → SpockIR.Expr → Option SpockIR.Expr
  | .eq, .mk (.builtin .len [s]) _, .mk (.int 0) _ => some s
  | _, _, _ => none

theorem lenZero_eq {op : SpockIR.BinOp} {a b s : SpockIR.Expr} (h : lenZero op a b = some s) :
    ∃ ti tz, op = .eq ∧ a = .mk (.builtin .len [s]) ti ∧ b = .mk (.int 0) tz := by
  unfold lenZero at h
  split at h
  · cases h; exact ⟨_, _, rfl, rfl, rfl⟩
  · cases h

theorem lenZero_ir {s : SpockIR.Expr} {ti tz ty : TyId} {n fuel : Nat} {env : Env} {w : IVal}
    (h : evalF n C.c fuel env (.mk (.binary .eq (.mk (.builtin .len [s]) ti) (.mk (.int 0) tz)) ty) =
      .ok w) :
    ∃ m x, evalF m C.c fuel env s = .ok x ∧ SpockIR.builtinVals .len [x] >>= (fun l =>
      SpockIR.binaryVals .eq l (.int 0)) = .ok w := by
  obtain ⟨m, x, y, hx, hy, h⟩ := Sim.binary (by decide) (by decide) (by decide) h
  rw [evalF_ty] at hx hy
  obtain ⟨m', x', hx', hl⟩ := Pipeline.IR.inv_builtin1 (b := .len) (fun h => nomatch h)
    (fun _ h => nomatch h) hx
  obtain ⟨rfl, -⟩ := Pipeline.IR.inv_int hy
  exact ⟨m', x', hx', by simp [hl, bind, Except.bind, h]⟩

/-- **`is_empty` on a set**: `s == {}`. -/
theorem sim_emptySet {s : SpockIR.Expr} {ts : TypedTLA.Expr} {ti tz ty el : TyId}
    (hs : Sim C N sc s ts) (he : setElem C (tyOf s) = some el) (ht : IsBool C ty) :
    Sim C N sc (.mk (.binary .eq (.mk (.builtin .len [s]) ti) (.mk (.int 0) tz)) ty)
      (.eq ts .setEmpty) := by
  intro n fuel δ ρ env w hR h
  obtain ⟨m, x, hx, h⟩ := lenZero_ir h
  obtain ⟨xs, rfl, ea, -, -⟩ := hs.set (δ := δ) he hR hx
  simp only [SpockIR.builtinVals, SpockIR.binaryVals, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at h
  subst h
  refine ⟨?_, ht⟩
  cases xs <;> simp [SpockIR.Val.cmp, evalM, ea, bk, bkL] <;> omega

/-- **`is_empty` on a map**: `m == [:]`. -/
theorem sim_emptyMap {s : SpockIR.Expr} {ts : TypedTLA.Expr} {ti tz ty kt vt : TyId}
    (hs : Sim C N sc s ts) (he : mapTys C (tyOf s) = some (kt, vt)) (ht : IsBool C ty) :
    Sim C N sc (.mk (.binary .eq (.mk (.builtin .len [s]) ti) (.mk (.int 0) tz)) ty)
      (.eq ts .mapEmpty) := by
  intro n fuel δ ρ env w hR h
  obtain ⟨m, x, hx, h⟩ := lenZero_ir h
  obtain ⟨es, rfl, ea, -, -⟩ := hs.map (δ := δ) he hR hx
  simp only [SpockIR.builtinVals, SpockIR.binaryVals, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at h
  subst h
  refine ⟨?_, ht⟩
  cases es <;> simp [SpockIR.Val.cmp, evalM, ea, bk, bkP] <;> omega

end Pipeline.Lowering
