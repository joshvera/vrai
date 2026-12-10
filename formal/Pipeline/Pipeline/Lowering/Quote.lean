import Pipeline.IR.Ops
import Pipeline.Surface.SeqOps

/-!
# Values as Typed TLA literals (F0020)

`qv v` is a closed Typed TLA expression that evaluates to `v` (`eval_qv`), in every mode and
environment: a set is a chain of `setInsert`s, a sequence of `seqAppend`s of singletons, a map of
`mapUpdate`s. It refuses an integer outside 64 bits (a literal of it errs under `checked64`) and
a bit vector. The lowering check writes constants and type domains with it.
-/

namespace Pipeline.Lowering

open TypedTLA
open Pipeline.IR (Canon CanonL CanonP Inc IncK)

mutual
/-- A canonical value as a literal. -/
def qv : Val → Option Expr
  | .bool b => some (.boolLit b)
  | .int n => if inI64b n then some (.intLit n) else none
  | .atom a => some (.atomLit a)
  | .pair a b => do return .pair (← qv a) (← qv b)
  | .inl a => .inl <$> qv a
  | .inr a => .inr <$> qv a
  | .set xs => Pipeline.setOf <$> qvL xs
  | .seq xs => Pipeline.Surface.Seq.lit <$> qvL xs
  | .map es => qvM es
  | .bv .. => none
def qvL : List Val → Option (List Expr)
  | [] => some []
  | x :: xs => do return (← qv x) :: (← qvL xs)
def qvM : List (Val × Val) → Option Expr
  | [] => some .mapEmpty
  | (k, v) :: es => do return .mapUpdate (← qvM es) (← qv k) (← qv v)
end

/-- Each expression evaluates to its value, in order. -/
def Evals (cfg : Cfg) (δ : FnEnv) (ρ : ValEnv) : List Expr → List Val → Prop
  | [], [] => True
  | e :: es, x :: xs => evalM cfg δ ρ e = .ok x ∧ Evals cfg δ ρ es xs
  | _, _ => False

variable {cfg : Cfg} {δ : FnEnv} {ρ : ValEnv}

theorem eval_setOf : ∀ {xs : List Val} {es : List Expr}, Inc xs →
    Evals cfg δ ρ es xs → evalM cfg δ ρ (Pipeline.setOf es) = .ok (.set xs)
  | [], [], _, _ => rfl
  | [], _ :: _, _, h | _ :: _, [], _, h => h.elim
  | x :: xs, e :: es, hi, ⟨he, hes⟩ => by
    have hi' := List.pairwise_cons.1 hi
    simp only [Pipeline.setOf, evalM, he, eval_setOf hi'.2 hes]
    rw [Pipeline.IR.canonSet_inc hi]

theorem eval_seqLit : ∀ {xs : List Val} {es : List Expr},
    Evals cfg δ ρ es xs → evalM cfg δ ρ (Pipeline.Surface.Seq.lit es) = .ok (.seq xs)
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => h.elim
  | x :: xs, e :: es, ⟨he, hes⟩ => by
    have ih := eval_seqLit hes
    simp only [Pipeline.Surface.Seq.lit, List.foldr] at ih ⊢
    simp [evalM, he, ih]

mutual
/-- **A literal evaluates to its value.** -/
theorem eval_qv : ∀ (v : Val) {e : Expr}, Canon v → qv v = some e → evalM cfg δ ρ e = .ok v
  | .bool b, e, _, h => by simp only [qv, Option.some.injEq] at h; subst h; rfl
  | .int n, e, _, h => by
    simp only [qv] at h
    split at h
    · next hn => cases h; exact cfg.ints.chk_of (inI64b_iff.1 hn)
    · cases h
  | .atom a, e, _, h => by simp only [qv, Option.some.injEq] at h; subst h; rfl
  | .pair a b, e, hc, h => by
    simp only [qv, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    simp [evalM, eval_qv a hc.1 hx, eval_qv b hc.2 hy]
  | .inl a, e, hc, h => by
    simp only [qv, Option.map_eq_map, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    simp [evalM, eval_qv a hc hx]
  | .inr a, e, hc, h => by
    simp only [qv, Option.map_eq_map, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    simp [evalM, eval_qv a hc hx]
  | .set xs, e, hc, h => by
    simp only [qv, Option.map_eq_map, Option.map_eq_some_iff] at h
    obtain ⟨es, hes, rfl⟩ := h
    exact eval_setOf hc.2 (eval_qvL xs hc.1 hes)
  | .seq xs, e, hc, h => by
    simp only [qv, Option.map_eq_map, Option.map_eq_some_iff] at h
    obtain ⟨es, hes, rfl⟩ := h
    exact eval_seqLit (eval_qvL xs hc hes)
  | .map es, e, hc, h => by
    simp only [qv] at h
    exact eval_qvM es hc.1 hc.2 h
  | .bv .., _, hc, _ => hc.elim
theorem eval_qvL : ∀ (xs : List Val) {es : List Expr}, CanonL xs → qvL xs = some es →
    Evals cfg δ ρ es xs
  | [], es, _, h => by simp only [qvL, Option.some.injEq] at h; subst h; trivial
  | x :: xs, es, hc, h => by
    simp only [qvL, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨e, he, es', hes, rfl⟩ := h
    exact ⟨eval_qv x hc.1 he, eval_qvL xs hc.2 hes⟩
theorem eval_qvM : ∀ (es : List (Val × Val)) {e : Expr}, CanonP es → IncK es → qvM es = some e →
    evalM cfg δ ρ e = .ok (.map es)
  | [], e, _, _, h => by simp only [qvM, Option.some.injEq] at h; subst h; rfl
  | (k, v) :: es, e, hc, hi, h => by
    simp only [qvM, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨m, hm, x, hx, y, hy, rfl⟩ := h
    have hi' := List.pairwise_cons.1 hi
    simp only [evalM, eval_qvM es hc.2 hi'.2 hm, eval_qv k hc.1.1 hx, eval_qv v hc.1.2 hy]
    have hf : es.filter (fun p => decide (p.1 ≠ k)) = es := by
      refine List.filter_eq_self.2 fun q hq => ?_
      have := hi'.1 q hq
      simp only [decide_eq_true_eq]
      intro e; rw [e, (Val.cmp_eq_iff k k).2 rfl] at this; cases this
    rw [updateMapEntries, hf, Pipeline.IR.sortEntries_incK hi]
end

end Pipeline.Lowering
