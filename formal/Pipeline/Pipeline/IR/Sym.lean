import Pipeline.IR.Model
import Pipeline.SymModel

/-!
# Models with constants and a symmetry, lowered

`lowerSym` lowers a `SymModel` (`Pipeline.SymModel`): it evaluates each constant once
(`constVal`) into the context's constants, and lowers every part under `let c = const k`.
`lowerSym_lowers : Lowers S.closed c`, from `sim_e` and `sim_a` unchanged: the constants are a
prefix handled by `binds`.

A constant is closed because `lowerE` lowers it in the empty scope, which rejects a free
variable; `sim_e` then gives its value in every environment (`constVal_spec`).
-/

namespace Pipeline.IR

open TypedTLA
open SpockIR (Program Ctx Env Step TypeId evalF stepD semAt collect outs)

/-- `m` lets of the constants `k, k+1, ..` into the locals `d, d+1, ..`, around an expression. -/
def letsE (d k : Nat) : Nat → SpockIR.Expr → SpockIR.Expr
  | 0, b => b
  | m + 1, b => mk (.let_ d (mk (.const k)) (letsE (d + 1) (k + 1) m b))

/-- The same around a step. -/
def letsA (d k : Nat) : Nat → Step → Step
  | 0, st => st
  | m + 1, st => .let_ d (mk (.const k)) (letsA (d + 1) (k + 1) m st)

/-- The scope under the constants. -/
def scopeOf (cs : List (Var × Expr)) (σ : Scope) : Scope := cs.foldl (fun σ c => some c.1 :: σ) σ

theorem length_scopeOf : ∀ (cs : List (Var × Expr)) (σ : Scope),
    (scopeOf cs σ).length = σ.length + cs.length
  | [], _ => rfl
  | _ :: cs, σ => by
    show (scopeOf cs _).length = _
    rw [length_scopeOf cs]; simp; omega

/-- `w` encodes the value of `e`, in every environment. -/
def ConstVal (cfg : Cfg) (e : Expr) (w : SpockIR.Val) : Prop :=
  ∀ ρ : ValEnv, ∃ v, evalM cfg .empty ρ e = .ok v ∧ Canon v ∧ enc v = w

/-- The context in which the constants are evaluated: it has none. -/
def constCtx (N : Nat) : Ctx := ctxOf (program N (mk (.bool true)) .stop .stop (mk (.bool true)) false)

/-- The IR value of a closed expression. -/
def constVal (N : Nat) (e : Expr) : Option SpockIR.Val := do
  let x ← lowerE N [] [] [] e
  (evalF SpockIR.budget (constCtx N) SpockIR.maxDepth (Env.new N) x).toOption

theorem constVal_spec {cfg : Cfg} {N : Nat} {e : Expr} {w : SpockIR.Val}
    (h : constVal N e = some w) : ConstVal cfg e w := by
  simp only [constVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, hw⟩ := h
  intro ρ
  have hR : EnvRel N [] ρ (Env.new N) := ⟨by simp [Env.new], fun _ _ h => by simp [Scope.find] at h⟩
  cases he : evalF SpockIR.budget (constCtx N) SpockIR.maxDepth (Env.new N) x with
  | error e => rw [he] at hw; cases hw
  | ok w' =>
    rw [he] at hw
    cases hw
    exact sim_e e hx _ _ _ _ _ _ _ (Rel.ofEnv hR tableIn_nil (Or.inl rfl)) he

/-- The IR values of the constants. -/
def constVals (N : Nat) : List (Var × Expr) → Option (List SpockIR.Val)
  | [] => some []
  | c :: cs => do pure ((← constVal N c.2) :: (← constVals N cs))

/-- The context's constants from `k` on are the values of `cs`. -/
def ConstsAt (cfg : Cfg) (c : Ctx) : Nat → List (Var × Expr) → Prop
  | _, [] => True
  | k, e :: cs => (∃ w, c.consts[k]? = some w ∧ ConstVal cfg e.2 w) ∧ ConstsAt cfg c (k + 1) cs

theorem constsAt_of {cfg : Cfg} {N : Nat} {P : Program} : ∀ {cs : List (Var × Expr)} {ws pre : List SpockIR.Val},
    constVals N cs = some ws → ConstsAt cfg ⟨P, (pre ++ ws).toArray⟩ pre.length cs
  | [], _, _, _ => trivial
  | e :: cs, ws, pre, h => by
    simp only [constVals, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨w, hw, ws', hws, rfl⟩ := h
    refine ⟨⟨w, by simp, constVal_spec hw⟩, ?_⟩
    have := constsAt_of (cfg := cfg) (P := P) (pre := pre ++ [w]) hws
    simpa using this

/-- **The constants are a prefix.** Under related environments, the lets of the constants lead
to related environments under the constants' scope: the Typed TLA binders reduce to the
extended environment, and so do the IR's lets. -/
theorem binds {cfg : Cfg} {N : Nat} {c : Ctx} {fuel : Nat} : ∀ (cs : List (Var × Expr)) (k : Nat)
    {σ : Scope} {ρ : ValEnv} {env : Env}, EnvRel N σ ρ env → σ.length + cs.length ≤ N →
    ConstsAt cfg c k cs →
    ∃ ρ' env', EnvRel N (scopeOf cs σ) ρ' env' ∧
      (∀ φ, evalM cfg .empty ρ (bindE cs φ) = evalM cfg .empty ρ' φ) ∧
      (∀ a, evalActionM cfg ρ (bindA cs a) = evalActionM cfg ρ' a) ∧
      (∀ n b w, evalF n c fuel env (letsE σ.length k cs.length b) = .ok w →
        ∃ m, evalF m c fuel env' b = .ok w) ∧
      (∀ n st, stepD (semAt (n + 1) c fuel) env (letsA σ.length k cs.length st) =
        stepD (semAt (n + 1) c fuel) env' st)
  | [], _, σ, ρ, env, hR, _, _ =>
    ⟨ρ, env, hR, fun _ => rfl, fun _ => rfl, fun n _ _ h => ⟨n, h⟩, fun _ _ => rfl⟩
  | (x, e) :: cs, k, σ, ρ, env, hR, hN, hC => by
    obtain ⟨⟨w₀, hk, hw⟩, hC⟩ := hC
    obtain ⟨v, hv, hc, rfl⟩ := hw ρ
    simp only at hv
    have hd : σ.length < N := by simp at hN; omega
    obtain ⟨ρ', env', hR', hE, hA, hF, hS⟩ :=
      binds (c := c) (fuel := fuel) cs (k + 1) (hR.put_fresh hd x hc)
        (by simp at hN ⊢; omega) hC
    refine ⟨ρ', env', hR', fun φ => ?_, fun a => ?_, fun n b w h => ?_, fun n st => ?_⟩
    · rw [← hE]; simp [bindE, evalM, hv]
    · rw [← hA]; simp [bindA, evalActionM, hv]
    · obtain ⟨m, v', h1, h2⟩ := inv_let h
      have := inv_const h1
      rw [hk] at this
      cases this
      exact hF m b w h2
    · have he : evalF (n + 1) c fuel env (mk (.const k)) = .ok (enc v) := by
        rw [evalF]; simp only [hk]; rfl
      have := hS n st
      simp only [List.length_cons] at this ⊢
      simp only [letsA, stepD, semAt, he, SpockIR.Prog.lift] at this ⊢
      exact this

/-- **The lowering of a model with constants and a symmetry**, with frames of `N` locals: the
program, and the context holding the constants' values. `none` for a model that is not
`Model.plain`, as `lowerModel`. -/
def lowerSym (S : SymModel) (N : Nat) : Option Ctx := do
  let ws ← constVals N S.consts
  let m := S.consts.length
  let as ← lowerAll N [] (scopeOf S.consts []) S.model.assumes
  let i ← lowerA N [] (scopeOf S.consts []) S.model.init
  let nx ← lowerA N [] (scopeOf S.consts selfScope) S.model.next
  let is ← lowerAll N [] (scopeOf S.consts selfScope) S.model.invs
  if m < N ∧ S.model.plain = true then
    pure ⟨program N (letsE 0 0 m (conj as)) (letsA 0 0 m i) (letsA 1 0 m nx) (letsE 1 0 m (conj is))
      S.model.deadlock (S.sym.map (·.1)), ws.toArray⟩
  else none

theorem sem_succ (c : Ctx) (fuel : Nat) :
    SpockIR.sem c fuel = semAt (SpockIR.budget - 2 + 1) c fuel := rfl

/-- **The lowered program answers as the closed model does.** -/
theorem lowerSym_lowers {S : SymModel} {N : Nat} {c : Ctx} (h : lowerSym S N = some c) :
    Lowers S.closed c := by
  simp only [lowerSym, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨ws, hws, as, has, i, hi, nx, hnx, is, his, h⟩ := h
  split at h
  · next hN =>
    replace hN := hN.1
    cases h
    have hC := fun P => constsAt_of (cfg := S.model.cfg) (P := P) (pre := []) hws
    have rel : ∀ {c : Ctx} {σ : Scope} {ρ : ValEnv} {env : Env}, EnvRel N σ ρ env →
        Rel S.model.cfg [] [] N σ c SpockIR.maxDepth .empty ρ env :=
      fun hR => Rel.ofEnv hR tableIn_nil (Or.inl rfl)
    simp only [List.nil_append, List.length_nil] at hC
    refine ⟨fun h => ?_, fun {l} h => ?_, fun {s l} hs h => ?_, fun {s} hs h => ?_, rfl⟩
    · have h0 := h 0 (by simp [program])
      rw [closedPred_program] at h0
      obtain ⟨w, hw, hb⟩ := bind_ok.1 h0
      cases asBool_ok.1 hb
      obtain ⟨ρ', env', hR', hE, -, hF, -⟩ :=
        binds S.consts 0 (EnvRel.empty N) (show 0 + _ ≤ N by omega) (hC _)
      obtain ⟨m, hm⟩ := hF _ _ _ hw
      intro φ hφ
      obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.1 hφ
      show evalM S.model.cfg .empty _ (bindE S.consts ψ) = _
      rw [hE]
      exact conj_true (rel hR') has hm ψ hψ
    · rw [initStates_program, sem_succ] at h
      obtain ⟨ρ', env', hR', -, hA, -, hS⟩ :=
        binds S.consts 0 (EnvRel.empty N) (show 0 + _ ≤ N by omega) (hC _)
      have hS := hS (SpockIR.budget - 2) i
      rw [show ([] : Scope).length = 0 from rfl] at hS
      rw [hS] at h
      show Listed (evalActionM S.model.cfg _ (bindA _ _)) l
      rw [hA]
      exact sim_a hi (rel hR') h
    · rw [successors_program (by omega), sem_succ] at h
      obtain ⟨ρ', env', hR', -, hA, -, hS⟩ :=
        binds S.consts 0 (envRel_self (by omega) hs) (show 1 + _ ≤ N by omega) (hC _)
      have hS := hS (SpockIR.budget - 2) nx
      rw [show selfScope.length = 1 from rfl] at hS
      rw [hS] at h
      show Listed (evalActionM S.model.cfg _ (bindA _ _)) l
      rw [hA]
      exact sim_a hnx (rel hR') h
    · have h1 := h 1 (by simp [program])
      rw [predicate_program] at h1
      obtain ⟨w, hw, hb⟩ := bind_ok.1 h1
      cases asBool_ok.1 hb
      obtain ⟨ρ', env', hR', hE, -, hF, -⟩ :=
        binds S.consts 0 (envRel_self (by omega) hs) (show 1 + _ ≤ N by omega) (hC _)
      obtain ⟨m, hm⟩ := hF _ _ _ hw
      intro φ hφ
      obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.1 hφ
      show evalM S.model.cfg .empty _ (bindE S.consts ψ) = _
      rw [hE]
      exact conj_true (rel hR') his hm ψ hψ
  · cases h

end Pipeline.IR
