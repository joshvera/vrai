import Pipeline.Lowering.Sim

/-!
# The lift of calls (F0020, L3)

A call is inlined: its arguments are bound to fresh variables, in order, around the lift of the
callee's body. The body is lifted on a frame of its own, whose scope holds only the parameters
(`paramScope`), each at the type of its argument expression. The argument variables must be
distinct and unused by the caller's scope, so each argument's lift still reads the caller's
locals (`Rel.extend`). A recursive callee runs its body with one call fewer; the body's lift
reads the enclosing recursive functions through a good environment, which stays good at less
fuel (`GEnv.anti`). The lift inlines a recursive function once, as `elab` does; its nested calls
are `letRec`s (`SimRec`).
-/

namespace Pipeline.Lowering

open TypedTLA (Val Var FnEnv ValEnv evalM Cfg)
open SpockIR (Ctx Env LocalId evalF evalsF TyId Program)
open Pipeline.IR (evalF_zero bind_ok pure_ok unsup_ok undef_ok)

variable {C : Cx} {N : Nat} {sc : Scope}

/-- `let x₁ = e₁ in … let xₙ = eₙ in b`. -/
def letsE : List (Var × TypedTLA.Expr) → TypedTLA.Expr → TypedTLA.Expr
  | [], b => b
  | (x, e) :: ls, b => .letIn x e (letsE ls b)

/-- `ρ` with each `xᵢ` bound to `vᵢ`, in order. -/
def extendAll (ρ : ValEnv) : List Var → List Val → ValEnv
  | x :: xs, v :: vs => extendAll (ρ.extend x v) xs vs
  | _, _ => ρ

/-- The parameters `k, k+1, …` as variables `xs` of types `ts`. -/
def paramScope : Nat → List Var → List TyId → Scope
  | k, x :: xs, t :: ts => (k, x, t) :: paramScope (k + 1) xs ts
  | _, _, _ => []

/-- One `Sim` per expression, in order. -/
def Sims (C : Cx) (N : Nat) (sc : Scope) : List SpockIR.Expr → List TypedTLA.Expr → Prop
  | [], [] => True
  | e :: es, t :: ts => Sim C N sc e t ∧ Sims C N sc es ts
  | _, _ => False

theorem extendAll_notin {x : Var} : ∀ {ρ : ValEnv} {xs : List Var} {vs : List Val}, x ∉ xs →
    extendAll ρ xs vs x = ρ x
  | _, [], _, _ => by simp [extendAll]
  | _, _ :: _, [], _ => by simp [extendAll]
  | ρ, y :: xs, v :: vs, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [extendAll]
    rw [extendAll_notin h.2]
    simp [ValEnv.extend, h.1]

theorem extendAll_get {ρ : ValEnv} : ∀ {xs : List Var} {vs : List Val} {i : Nat} {x : Var},
    xs.Nodup → xs.length = vs.length → xs[i]? = some x → extendAll ρ xs vs x = vs[i]?
  | [], _, _, _, _, _, h => by simp at h
  | y :: xs, [], _, _, _, hl, _ => by simp at hl
  | y :: xs, v :: vs, 0, x, hn, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [extendAll, List.getElem?_cons_zero]
    rw [extendAll_notin (List.nodup_cons.1 hn).1]
    simp [ValEnv.extend]
  | y :: xs, v :: vs, i + 1, x, hn, hl, h => by
    simp only [List.getElem?_cons_succ] at h ⊢
    exact extendAll_get (List.nodup_cons.1 hn).2 (by simpa using hl) h

theorem paramScope_lookup : ∀ {k : Nat} {xs : List Var} {ts : List TyId} {l : LocalId}
    {x : Var} {t : TyId}, (paramScope k xs ts).lookup l = some (x, t) →
    ∃ i, l = k + i ∧ xs[i]? = some x ∧ ts[i]? = some t
  | _, [], _, _, _, _, h => by simp [paramScope] at h
  | _, _ :: _, [], _, _, _, h => by simp [paramScope] at h
  | k, y :: xs, u :: ts, l, x, t, h => by
    simp only [paramScope, List.lookup] at h
    split at h
    · next he =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨0, by simp at he; omega, rfl, rfl⟩
    · obtain ⟨i, rfl, h1, h2⟩ := paramScope_lookup h
      exact ⟨i + 1, by simp only [Nat.add_assoc, Nat.add_comm 1 i], by simpa using h1, by simpa using h2⟩

/-- The frame of a call's arguments. -/
theorem ofArgs_get {n : Nat} : ∀ {vals : List IVal} {env : Env} {k : Nat}, env.size = n →
    k + vals.length ≤ n →
    ((vals.zipIdx k).foldl (fun en p => en.put p.2 p.1) env).size = n ∧
    (∀ i < vals.length, ((vals.zipIdx k).foldl (fun en p => en.put p.2 p.1) env)[k + i]? =
      vals[i]?) ∧
    ∀ j < k, ((vals.zipIdx k).foldl (fun en p => en.put p.2 p.1) env)[j]? = env[j]?
  | [], env, k, hs, _ => by simp [hs]
  | v :: vals, env, k, hs, hk => by
    rw [List.zipIdx_cons, List.foldl_cons]
    dsimp only
    have hk' : k + 1 + vals.length ≤ n := by simp at hk; omega
    have hs' : (env.put k v).size = n := by simp [SpockIR.Env.put, hs]
    obtain ⟨h1, h2, h3⟩ := ofArgs_get (vals := vals) (k := k + 1) hs' hk'
    refine ⟨h1, fun i hi => ?_, fun j hj => ?_⟩
    · cases i with
      | zero =>
        simp only [Nat.add_zero]
        rw [h3 k (by omega)]
        simp only [SpockIR.Env.put, Array.set!, List.getElem?_cons_zero]
        rw [Array.getElem?_setIfInBounds_self_of_lt (by omega)]
      | succ i =>
        have := h2 i (by simp at hi; omega)
        rw [show k + (i + 1) = k + 1 + i by omega, this]
        simp
    · rw [h3 j (by omega)]
      simp only [SpockIR.Env.put, Array.set!]
      rw [Array.getElem?_setIfInBounds_ne (by omega)]

theorem ofArgs_rel {vals : List IVal} {n : Nat} (hl : vals.length ≤ n) :
    (SpockIR.Env.ofArgs vals n).size = n ∧
      ∀ i < vals.length, (SpockIR.Env.ofArgs vals n)[i]? = vals[i]? := by
  obtain ⟨h1, h2, -⟩ := ofArgs_get (n := n) (vals := vals) (env := SpockIR.Env.new n) (k := 0)
    (by simp [SpockIR.Env.new]) (by omega)
  refine ⟨h1, fun i hi => ?_⟩
  have := h2 i hi
  rw [Nat.zero_add] at this
  exact this

/-- Arguments bound in order: each lift is read with the variables before it bound. -/
theorem eval_lets {cfg : Cfg} (hc : cfg = Pipeline.Surface.elabCfg) : ∀ {es : List SpockIR.Expr}
    {ts : List TypedTLA.Expr} {xs : List Var} {m fuel : Nat} {δ : GEnv C fuel} {ρ : ValEnv} {env : Env}
    {vals : List IVal} (b : TypedTLA.Expr), Sims C N sc es ts → xs.length = es.length →
    (∀ x ∈ xs, unused sc x = true) → Rel C N sc ρ env →
    es.mapM (evalF m C.c fuel env) = .ok vals →
    evalM cfg δ ρ (letsE (xs.zip ts) b) = evalM cfg δ (extendAll ρ xs (bkL C.c.prog vals)) b ∧
      VTL C.c.prog (es.map tyOf) vals
  | [], [], [], m, fuel, δ, ρ, env, vals, b, _, _, _, _, h => by
    simp only [List.mapM_nil, pure_ok] at h; subst h
    exact ⟨rfl, trivial⟩
  | e :: es, t :: ts, x :: xs, m, fuel, δ, ρ, env, vals, b, hs, hl, hu, hR, h => by
    simp only [List.mapM_cons, bind_ok, pure_ok] at h
    obtain ⟨v, hv, vs, hvs, rfl⟩ := h
    obtain ⟨e1, v1⟩ := hs.1 m fuel δ ρ env v hR hv
    have hR' := hR.extend (hu x List.mem_cons_self) (bk C.c.prog v)
    obtain ⟨e2, v2⟩ := eval_lets (xs := xs) hc b hs.2 (by simpa using hl)
      (fun y hy => hu y (List.mem_cons_of_mem _ hy)) hR' hvs
    subst hc
    refine ⟨?_, ⟨v1, v2⟩⟩
    simp only [List.zip_cons_cons, letsE, evalM, e1, bkL, extendAll]
    exact e2
  | [], _ :: _, _, _, _, _, _, _, _, _, hs, _, _, _, _
  | _ :: _, [], _, _, _, _, _, _, _, _, hs, _, _, _, _ => hs.elim
  | [], [], _ :: _, _, _, _, _, _, _, _, _, hl, _, _, _ => by simp at hl
  | _ :: _, _ :: _, [], _, _, _, _, _, _, _, _, hl, _, _, _ => by simp at hl

/-- A callee's frame of arguments `vals` is related to the caller's environment with each
parameter variable bound to its argument's image. -/
theorem rel_params {ρ : ValEnv} {xs : List Var} {tys : List TyId} {vals : List IVal} {n : Nat}
    (hn : xs.Nodup) (hl : xs.length = vals.length) (hle : vals.length ≤ n)
    (hv : VTL C.c.prog tys vals) :
    Rel C n (paramScope 0 xs tys) (extendAll ρ xs (bkL C.c.prog vals))
      (SpockIR.Env.ofArgs vals n) := by
  obtain ⟨hsz, hget⟩ := ofArgs_rel (vals := vals) (n := n) hle
  refine ⟨hsz, fun l x t hlk => ?_⟩
  obtain ⟨i, rfl, hx, ht⟩ := paramScope_lookup hlk
  have hi : i < vals.length := by
    rw [← hl]; exact (List.getElem?_eq_some_iff.1 hx).1
  refine ⟨vals[i], by rw [Nat.zero_add, hget i hi, List.getElem?_eq_getElem hi], ?_, ?_⟩
  · rw [extendAll_get hn (by rw [length_bkL]; omega) hx]
    simp [bkL_eq_map, hi]
  · exact VTL.get hv ht (List.getElem?_eq_getElem hi)

/-- A call, inlined. -/
theorem sim_call {f : SpockIR.FnId} {fn : SpockIR.Function} {args : List SpockIR.Expr}
    {targs : List TypedTLA.Expr} {xs : List Var} {tb : TypedTLA.Expr} {ty : TyId}
    (hf : C.c.prog.fns[f]? = some fn) (hs : Sims C N sc args targs)
    (hl : xs.length = args.length) (hn : xs.Nodup) (hu : ∀ x ∈ xs, unused sc x = true)
    (hb : Sim C fn.locals.length (paramScope 0 xs (args.map tyOf)) fn.body tb)
    (hty : tyOf fn.body = ty) :
    Sim C N sc (.mk (.call f args) ty) (letsE (xs.zip targs) tb) := by
  intro n fuel δ ρ env w hR h
  untype h
  obtain ⟨m, m', vals, hv, hlen, hle, -, hbody⟩ := Pipeline.IR.inv_callF hf h
  obtain ⟨m₀, hv'⟩ := inv_evalsF hv
  obtain ⟨e1, v1⟩ := eval_lets rfl (δ := δ) tb hs hl hu hR hv'
  have hvl : vals.length = args.length := by
    have := v1.length; rw [List.length_map] at this; omega
  have hR' := rel_params (ρ := ρ) hn (by omega) (by omega) v1 (n := fn.locals.length)
  obtain ⟨e2, v2⟩ := hb m' _ (δ.anti (by split <;> omega)) _ _ w hR' hbody
  exact ⟨by rw [e1]; exact e2, hty ▸ v2⟩

end Pipeline.Lowering
