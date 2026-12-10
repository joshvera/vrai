import Pipeline.Lowering.LiftP
import Pipeline.IR.SimA
import SpockIR.Den

/-!
# The lift of IR steps (F0020, L4)

An IR step is a nondeterministic program (`SpockIR.stepD`) whose successors the evaluator reads
off its runs. `liftS` reads it as a Typed TLA action in `elabModel`'s layout: a `let` is a
`letAct`, a `oneOf` over a domain is a `oneOf`, `any` is `any`, an `if` is a `req` (or two `req`
branches), and a call of another action (`bind`) is inlined: its arguments are bound to fresh
variables around the callee's body, whose yields continue with the rest of the caller.

Inlining needs the lift to carry a continuation (`Kont`): what a yield becomes. At the top it is
`ret`; inside a callee it is `letAct y (yielded) rest`, with `rest` the caller's continuation
lifted in the caller's scope.

`SimS` states the soundness of a lifted step against a continuation that is itself sound
(`KSpec`): when no run of the IR step fails, and every value it yields can be continued without
error, the Typed TLA action does not err and its candidates are exactly the images of what the
continued IR runs end in (`AgreeV`). The continuation's soundness may assume a property `Φ` of
the environment; every variable the lift binds below it is checked to be outside `U`, the names
`Φ` reads (`Stable`). For a callee, `Φ` adds that the caller's scope is still related to the
caller's frame, and `U` adds the caller's variables.

Only that direction is proved, as for expressions: an IR error is not a verdict.
-/

namespace Pipeline.Lowering

open TypedTLA (Val Var FnEnv ValEnv evalM evalActionM evalActionsM Action Cfg)
open SpockIR (Ctx Env LocalId evalF evalsF domainF TyId Program M Step stepD anyD semAt Prog
  collect outs outsF actionD)
open Pipeline.IR (NoErr noErr_lift noErr_oneOf noErr_or bind_ok pure_ok sortVals_inc)
open Composed (Act)

/-- The mode the lift's terms are read in. -/
abbrev cfgE : Cfg := Pipeline.Surface.elabCfg

/-- What a yield of the step being lifted becomes. -/
inductive Kont where
  /-- The successor. -/
  | ret
  /-- Bind the yielded value to `x` and go on with `a`. -/
  | bind (x : Var) (a : Action)

def Kont.ap : Kont → TypedTLA.Expr → Action
  | .ret, t => .ret t
  | .bind x a, t => .letAct x t a

/-- `let x₁ = e₁ in … let xₙ = eₙ in a`, as actions. -/
def letsA : List (Var × TypedTLA.Expr) → Action → Action
  | [], a => a
  | (x, e) :: ls, a => .letAct x e (letsA ls a)

/-- `p` has a run that yields `w`. -/
abbrev Yields (p : Prog) (w : IVal) : Prop := p.Run default (.ok () w)

/-- The Typed TLA result `r` lists the images of exactly the IR outcomes `O`, each of type
`ty`, and has no error. -/
def AgreeV (C : Cx) (O : IVal → Prop) (r : List Val × Bool) (ty : TyId) : Prop :=
  r.2 = false ∧ (∀ s ∈ r.1, ∃ u, O u ∧ bk C.c.prog u = s) ∧
    ∀ u, O u → VT C.c.prog ty u ∧ bk C.c.prog u ∈ r.1

/-- The continuation `κ` is sound in every environment with `Φ`: a value `w` of type `ty`,
which the IR continues without error (`KE w`) to the outcomes `K w`, continues in Typed TLA to
their images, of type `fty`. -/
def KSpec (C : Cx) (Φ : ValEnv → Prop) (KE : IVal → Prop) (K : IVal → IVal → Prop) (κ : Kont)
    (ty fty : TyId) : Prop :=
  ∀ ρ t w, Φ ρ → evalM cfgE .empty ρ t = .ok (bk C.c.prog w) → VT C.c.prog ty w → KE w →
    AgreeV C (K w) (evalActionM cfgE ρ (κ.ap t)) fty

/-- Binding a variable outside `U` keeps `Φ`. -/
def Stable (Φ : ValEnv → Prop) (U : List Var) : Prop :=
  ∀ ρ y v, y ∉ U → Φ ρ → Φ (ρ.extend y v)

/-- **The lift `a` of the step `st` is sound**, for the continuation `κ`. -/
def SimS (C : Cx) (N : Nat) (sc : Scope) (U : List Var) (κ : Kont) (ty fty : TyId) (st : Step)
    (a : Action) : Prop :=
  ∀ (Φ : ValEnv → Prop) (KE : IVal → Prop) (K : IVal → IVal → Prop) (n fuel : Nat)
    (ρ : ValEnv) (env : Env),
    Stable Φ U → Rel C N sc ρ env → Φ ρ → KSpec C Φ KE K κ ty fty →
    NoErr (stepD (semAt n C.c fuel) env st) default →
    (∀ w, Yields (stepD (semAt n C.c fuel) env st) w → KE w) →
    AgreeV C (fun u => ∃ w, Yields (stepD (semAt n C.c fuel) env st) w ∧ K w u)
      (evalActionM cfgE ρ a) fty

/-- One `SimS` per branch, in order. -/
def SimSs (C : Cx) (N : Nat) (sc : Scope) (U : List Var) (κ : Kont) (ty fty : TyId) :
    List Step → List Action → Prop
  | [], [] => True
  | b :: bs, a :: as => SimS C N sc U κ ty fty b a ∧ SimSs C N sc U κ ty fty bs as
  | _, _ => False

variable {C : Cx}

theorem lift_ok {α : Type} {a : α} {k : α → Prog} : Prog.lift (.ok a) k = k a := rfl

/-! ### Results and runs -/

theorem AgreeV.congr {O O' : IVal → Prop} {r : List Val × Bool} {ty : TyId}
    (h : AgreeV C O r ty) (he : ∀ u, O u ↔ O' u) : AgreeV C O' r ty :=
  ⟨h.1, fun s hs => by obtain ⟨u, hu, e⟩ := h.2.1 s hs; exact ⟨u, (he u).1 hu, e⟩,
    fun u hu => h.2.2 u ((he u).2 hu)⟩

theorem agreeV_nil {O : IVal → Prop} {ty : TyId} (h : ∀ u, ¬ O u) : AgreeV C O ([], false) ty :=
  ⟨rfl, fun _ hs => absurd hs List.not_mem_nil, fun u hu => absurd hu (h u)⟩

theorem agreeV_app {O₁ O₂ : IVal → Prop} {r₁ r₂ : List Val × Bool} {ty : TyId}
    (h₁ : AgreeV C O₁ r₁ ty) (h₂ : AgreeV C O₂ r₂ ty) :
    AgreeV C (fun u => O₁ u ∨ O₂ u) (r₁.1 ++ r₂.1, r₁.2 || r₂.2) ty := by
  refine ⟨by simp [h₁.1, h₂.1], fun s hs => ?_, fun u hu => ?_⟩
  · rcases List.mem_append.1 hs with hs | hs
    · obtain ⟨u, hu, e⟩ := h₁.2.1 s hs; exact ⟨u, Or.inl hu, e⟩
    · obtain ⟨u, hu, e⟩ := h₂.2.1 s hs; exact ⟨u, Or.inr hu, e⟩
  · rcases hu with hu | hu
    · exact ⟨(h₁.2.2 u hu).1, List.mem_append_left _ (h₁.2.2 u hu).2⟩
    · exact ⟨(h₂.2.2 u hu).1, List.mem_append_right _ (h₂.2.2 u hu).2⟩

theorem agreeV_oneOf {O : IVal → IVal → Prop} {f : Val → List Val × Bool} {ty : TyId} :
    ∀ {xs : List IVal}, (∀ v ∈ xs, AgreeV C (O v) (f (bk C.c.prog v)) ty) →
    AgreeV C (fun u => ∃ v ∈ xs, O v u)
      (TypedTLA.evalAction.evalOneOfList f (bkL C.c.prog xs)) ty
  | xs, h => by
    refine ⟨TypedTLA.evalOneOfList_noErr fun v hv => ?_, fun s hs => ?_, fun u hu => ?_⟩
    · rw [bkL_eq_map] at hv
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
      exact (h x hx).1
    · obtain ⟨v, hv, hs⟩ := TypedTLA.evalOneOfList_mem.1 hs
      rw [bkL_eq_map] at hv
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
      obtain ⟨u, hu, e⟩ := (h x hx).2.1 s hs
      exact ⟨u, ⟨x, hx, hu⟩, e⟩
    · obtain ⟨x, hx, hu⟩ := hu
      refine ⟨((h x hx).2.2 u hu).1, TypedTLA.evalOneOfList_mem.2 ⟨bk C.c.prog x, ?_,
        ((h x hx).2.2 u hu).2⟩⟩
      rw [bkL_eq_map]; exact List.mem_map_of_mem hx

theorem yields_none {w : IVal} : ¬ Yields Prog.none w := by
  simp [Yields, Prog.none, Act.run_pick]

theorem yields_or {p q : Prog} {w : IVal} : Yields (Prog.or p q) w ↔ Yields p w ∨ Yields q w := by
  simp [Yields, Prog.or, SpockIR.run_oneOf, or_comm]

theorem noErr_fail {e : SpockIR.Err} (h : NoErr (Act.fail e : Prog) default) : False :=
  h e default (Act.run_fail.2 rfl)

/-! ### Bound variables -/

theorem Stable.extendAll {Φ : ValEnv → Prop} {U : List Var} (h : Stable Φ U) :
    ∀ {ρ : ValEnv} {xs : List Var} {vs : List Val}, (∀ x ∈ xs, x ∉ U) → Φ ρ →
      Φ (extendAll ρ xs vs)
  | _, [], _, _, hρ => hρ
  | _, _ :: _, [], _, hρ => hρ
  | ρ, x :: xs, v :: vs, hx, hρ => by
    exact Stable.extendAll h (ρ := ρ.extend x v) (xs := xs) (vs := vs)
      (fun y hy => hx y (List.mem_cons_of_mem _ hy))
      (h ρ x v (hx x List.mem_cons_self) hρ)

/-- Arguments bound in order, as actions: each lift is read with the variables before it
bound. -/
theorem evalA_lets {N : Nat} {sc : Scope} : ∀ {es : List SpockIR.Expr} {ts : List TypedTLA.Expr}
    {xs : List Var} {m fuel : Nat} {ρ : ValEnv} {env : Env} {vals : List IVal} (b : Action),
    Sims C N sc es ts → xs.length = es.length → (∀ x ∈ xs, unused sc x = true) →
    Rel C N sc ρ env → es.mapM (evalF m C.c fuel env) = .ok vals →
    evalActionM cfgE ρ (letsA (xs.zip ts) b) =
      evalActionM cfgE (extendAll ρ xs (bkL C.c.prog vals)) b
  | [], [], [], m, fuel, ρ, env, vals, b, _, _, _, _, h => by
    simp only [List.mapM_nil, pure_ok] at h; subst h
    rfl
  | e :: es, t :: ts, x :: xs, m, fuel, ρ, env, vals, b, hs, hl, hu, hR, h => by
    simp only [List.mapM_cons, bind_ok, pure_ok] at h
    obtain ⟨v, hv, vs, hvs, rfl⟩ := h
    obtain ⟨e1, -⟩ := hs.1 m fuel .empty ρ env v hR hv
    have hR' := hR.extend (hu x List.mem_cons_self) (bk C.c.prog v)
    have e2 := evalA_lets (xs := xs) b hs.2 (by simpa using hl)
      (fun y hy => hu y (List.mem_cons_of_mem _ hy)) hR' hvs
    simp only [List.zip_cons_cons, letsA, evalActionM, e1, bkL, extendAll]
    exact e2
  | [], _ :: _, _, _, _, _, _, _, _, hs, _, _, _, _
  | _ :: _, [], _, _, _, _, _, _, _, hs, _, _, _, _ => hs.elim
  | [], [], _ :: _, _, _, _, _, _, _, _, hl, _, _, _ => by simp at hl
  | _ :: _, _ :: _, [], _, _, _, _, _, _, _, hl, _, _, _ => by simp at hl

/-- Each argument has its declared type. -/
theorem sims_vtl {N : Nat} {sc : Scope} {m fuel : Nat} {ρ : ValEnv} {env : Env} :
    ∀ {es : List SpockIR.Expr} {ts : List TypedTLA.Expr} {vals : List IVal},
    Sims C N sc es ts → Rel C N sc ρ env → es.mapM (evalF m C.c fuel env) = .ok vals →
    VTL C.c.prog (es.map tyOf) vals
  | [], [], vals, _, _, h => by
    simp only [List.mapM_nil, pure_ok] at h; subst h; exact trivial
  | e :: es, t :: ts, vals, hs, hR, h => by
    simp only [List.mapM_cons, bind_ok, pure_ok] at h
    obtain ⟨v, hv, vs, hvs, rfl⟩ := h
    exact ⟨(hs.1 m fuel .empty ρ env v hR hv).2, sims_vtl hs.2 hR hvs⟩
  | [], _ :: _, _, hs, _, _ | _ :: _, [], _, hs, _, _ => hs.elim

/-! ### The rules -/

variable {N : Nat} {sc : Scope} {U : List Var} {κ : Kont} {ty fty : TyId}

theorem simS_yield {e : SpockIR.Expr} {t : TypedTLA.Expr} {f : Nat} (he : Sim C N sc e t)
    (hty : tyEqv C.c.prog f (tyOf e) ty = true) : SimS C N sc U κ ty fty (.yield e) (κ.ap t) := by
  intro Φ KE K n fuel ρ env hst hR hΦ hK hne hke
  have hp : stepD (semAt n C.c fuel) env (.yield e) =
      Prog.lift (evalF n C.c fuel env e) Act.set := by simp only [stepD, semAt]
  rw [hp] at hne hke ⊢
  obtain ⟨w, hw, -⟩ := noErr_lift hne
  obtain ⟨e1, v1⟩ := he n fuel .empty ρ env w hR hw
  have hy : ∀ w', Yields (Prog.lift (evalF n C.c fuel env e) Act.set) w' ↔ w' = w := by
    intro w'; rw [hw]; simp [Yields, Prog.lift, Act.run_set]
  refine (hK ρ t w hΦ e1 (VT.eqv f hty v1) (hke w ((hy w).2 rfl))).congr fun u => ?_
  constructor
  · intro h; exact ⟨w, (hy w).2 rfl, h⟩
  · rintro ⟨w', h1, h2⟩; rw [(hy w').1 h1] at h2; exact h2

theorem simS_stop : SimS C N sc U κ ty fty .stop (.any []) := by
  intro Φ KE K n fuel ρ env _ _ _ _ _ _
  rw [Pipeline.evalActionM_any_nil]
  refine agreeV_nil fun u ⟨w, hw, _⟩ => ?_
  simp only [stepD] at hw
  exact yields_none hw

theorem simS_let {l : LocalId} {v : SpockIR.Expr} {s : Step} {x : Var} {tv : TypedTLA.Expr}
    {a : Action} (hl : l < N) (hf : freshFor sc l x = true) (hx : x ∉ U)
    (hv : Sim C N sc v tv) (ha : SimS C N ((l, x, tyOf v) :: sc) U κ ty fty s a) :
    SimS C N sc U κ ty fty (.let_ l v s) (.letAct x tv a) := by
  intro Φ KE K n fuel ρ env hst hR hΦ hK hne hke
  have hp : stepD (semAt n C.c fuel) env (.let_ l v s) =
      Prog.lift (evalF n C.c fuel env v) fun w => stepD (semAt n C.c fuel) (env.put l w) s := by
    simp only [stepD, semAt]
  rw [hp] at hne hke ⊢
  obtain ⟨w, hw, hne⟩ := noErr_lift hne
  obtain ⟨e1, v1⟩ := hv n fuel .empty ρ env w hR hw
  rw [hw] at hke ⊢
  have : evalActionM cfgE ρ (.letAct x tv a) = evalActionM cfgE (ρ.extend x (bk C.c.prog w)) a := by
    simp [evalActionM, e1]
  rw [this]
  exact ha Φ KE K n fuel _ _ hst (hR.put hl hf v1) (hst ρ x _ hx hΦ) hK hne hke

theorem simS_oneOf {l : LocalId} {d : SpockIR.Domain} {s : Step} {x : Var} {el : TyId}
    {td : TypedTLA.Expr} {a : Action} (hl : l < N) (hf : freshFor sc l x = true) (hx : x ∉ U)
    (hd : SimD C N sc d el td) (ha : SimS C N ((l, x, el) :: sc) U κ ty fty s a) :
    SimS C N sc U κ ty fty (.oneOf l d s) (.oneOf x td a) := by
  intro Φ KE K n fuel ρ env hst hR hΦ hK hne hke
  have hp : stepD (semAt n C.c fuel) env (.oneOf l d s) =
      Prog.lift (domainF n C.c fuel env d) fun xs =>
        Prog.oneOf xs fun w => stepD (semAt n C.c fuel) (env.put l w) s := by
    simp only [stepD, semAt]
  rw [hp] at hne hke ⊢
  obtain ⟨xs, hxs, hne⟩ := noErr_lift hne
  obtain ⟨e1, v1, i1⟩ := hd n fuel .empty ρ env xs hR hxs
  rw [hxs] at hke ⊢
  have : evalActionM cfgE ρ (.oneOf x td a) =
      TypedTLA.evalAction.evalOneOfList (fun v => evalActionM cfgE (ρ.extend x v) a)
        (bkL C.c.prog xs) := by
    simp [evalActionM, e1, sortVals_inc (inc_bkL v1 i1)]
  rw [this]
  have hy : ∀ w, Yields (Prog.oneOf xs fun w => stepD (semAt n C.c fuel) (env.put l w) s) w ↔
      ∃ v ∈ xs, Yields (stepD (semAt n C.c fuel) (env.put l v) s) w := fun w =>
    SpockIR.run_oneOf
  refine (agreeV_oneOf (O := fun v u => ∃ w, Yields (stepD (semAt n C.c fuel) (env.put l v) s) w
      ∧ K w u) fun v hv => ?_).congr fun u => ?_
  · have hvt : VT C.c.prog el v := (VTE_iff.1 v1) v hv
    exact ha Φ KE K n fuel _ _ hst (hR.put hl hf hvt) (hst ρ x _ hx hΦ) hK (noErr_oneOf hne hv)
      (fun w hw => hke w ((hy w).2 ⟨v, hv, hw⟩))
  · constructor
    · rintro ⟨v, hv, w, h1, h2⟩; exact ⟨w, (hy w).2 ⟨v, hv, h1⟩, h2⟩
    · rintro ⟨w, h1, h2⟩
      obtain ⟨v, hv, h1⟩ := (hy w).1 h1
      exact ⟨v, hv, w, h1, h2⟩

/-- The branches `as` of an `any` are sound lifts of `bs`, one by one. -/
theorem agree_any {Φ : ValEnv → Prop} {KE : IVal → Prop} {K : IVal → IVal → Prop} {n fuel : Nat}
    {ρ : ValEnv} {env : Env} (hst : Stable Φ U) (hR : Rel C N sc ρ env) (hΦ : Φ ρ)
    (hK : KSpec C Φ KE K κ ty fty) : ∀ {bs : List Step} {as : List Action},
    SimSs C N sc U κ ty fty bs as →
    NoErr (anyD (semAt n C.c fuel) env bs) default →
    (∀ w, Yields (anyD (semAt n C.c fuel) env bs) w → KE w) →
    AgreeV C (fun u => ∃ w, Yields (anyD (semAt n C.c fuel) env bs) w ∧ K w u)
      (evalActionsM cfgE ρ as) fty
  | [], [], _, _, _ => by
    refine agreeV_nil fun u ⟨w, hw, _⟩ => ?_
    simp only [anyD] at hw
    exact yields_none hw
  | b :: bs, a :: as, hs, hne, hke => by
    simp only [anyD, evalActionsM] at hne hke ⊢
    obtain ⟨h1, h2⟩ := noErr_or hne
    refine (agreeV_app (hs.1 Φ KE K n fuel ρ env hst hR hΦ hK h1
      (fun w hw => hke w (yields_or.2 (Or.inl hw))))
      (agree_any hst hR hΦ hK hs.2 h2 fun w hw => hke w (yields_or.2 (Or.inr hw)))).congr
      fun u => ?_
    simp only [yields_or]
    constructor
    · rintro (⟨w, h1, h2⟩ | ⟨w, h1, h2⟩)
      · exact ⟨w, Or.inl h1, h2⟩
      · exact ⟨w, Or.inr h1, h2⟩
    · rintro ⟨w, h1 | h1, h2⟩
      · exact Or.inl ⟨w, h1, h2⟩
      · exact Or.inr ⟨w, h1, h2⟩
  | [], _ :: _, hs, _, _ | _ :: _, [], hs, _, _ => hs.elim

theorem simS_any {bs : List Step} {as : List Action}
    (hs : SimSs C N sc U κ ty fty bs as) :
    SimS C N sc U κ ty fty (.any bs) (.any as) := by
  intro Φ KE K n fuel ρ env hst hR hΦ hK hne hke
  simp only [stepD, evalActionM] at hne hke ⊢
  exact agree_any hst hR hΦ hK hs hne hke

/-- `if c then t else e`, the condition read once. -/
theorem simS_ite_gen {cnd : SpockIR.Expr} {t e : Step} {tc : TypedTLA.Expr} {aT ae : Action}
    {r : Action} (hc : Sim C N sc cnd tc)
    (ht : SimS C N sc U κ ty fty t aT) (he : SimS C N sc U κ ty fty e ae)
    (hr : ∀ ρ b, evalM cfgE .empty ρ tc = .ok (.bool b) →
      evalActionM cfgE ρ r = if b then evalActionM cfgE ρ aT else evalActionM cfgE ρ ae) :
    SimS C N sc U κ ty fty (.ite cnd t e) r := by
  intro Φ KE K n fuel ρ env hst hR hΦ hK hne hke
  have hp : stepD (semAt n C.c fuel) env (.ite cnd t e) =
      Prog.lift (evalF n C.c fuel env cnd >>= SpockIR.Val.asBool) fun b =>
        if b then stepD (semAt n C.c fuel) env t else stepD (semAt n C.c fuel) env e := by
    simp only [stepD, semAt]
  rw [hp] at hne hke ⊢
  obtain ⟨b, hb', hne⟩ := noErr_lift hne
  rw [hb'] at hke ⊢
  obtain ⟨w, hw, hwb⟩ := bind_ok.1 hb'
  have hv := hc.bool (δ := .empty) hR (by rw [hw, Pipeline.IR.asBool_ok.1 hwb])
  rw [hr ρ b hv]
  cases b with
  | true => exact ht Φ KE K n fuel ρ env hst hR hΦ hK hne hke
  | false => exact he Φ KE K n fuel ρ env hst hR hΦ hK hne hke

/-! ### Inlined calls of actions -/

theorem noErr_lift_iff {α : Type} {m : M α} {k : α → Prog} :
    NoErr (Prog.lift m k) default → ∃ a, m = .ok a := fun h =>
  let ⟨a, h1, _⟩ := noErr_lift h; ⟨a, h1⟩

/-- `bind l a args s`: the callee `act`'s body, lifted on a frame of its own with the
parameters `xs` and continued by the caller's rest `ar`, inlined. -/
theorem simS_bind {l : LocalId} {a : SpockIR.ActionId} {act : SpockIR.Action}
    {args : List SpockIR.Expr} {targs : List TypedTLA.Expr} {s : Step} {y : Var} {ly : TyId}
    {xs : List Var} {ar body : Action}
    (hact : C.c.prog.actions[a]? = some act) (hs : Sims C N sc args targs)
    (hl : l < N) (hf : freshFor sc l y = true) (hy : y ∉ U)
    (hxl : xs.length = args.length) (hn : xs.Nodup) (hu : ∀ x ∈ xs, unused sc x = true)
    (hxU : ∀ x ∈ xs, x ∉ U ++ sc.map (·.2.1))
    (har : SimS C N ((l, y, ly) :: sc) U κ ty fty s ar)
    (hbody : SimS C act.locals.length (paramScope 0 xs (args.map tyOf)) (U ++ sc.map (·.2.1))
      (.bind y ar) ly fty act.body body) :
    SimS C N sc U κ ty fty (.bind l a args s) (letsA (xs.zip targs) body) := by
  intro Φ KE K n fuel ρ env hst hR hΦ hK hne hke
  -- The IR side: arguments, then the callee's successors in full, then the rest for each.
  have hp : stepD (semAt n C.c fuel) env (.bind l a args s) =
      Prog.lift (evalsF n C.c fuel env args) fun vals =>
        Prog.lift (collect (outsF n C.c fuel a vals)) fun succs =>
          Prog.oneOf succs fun w => stepD (semAt n C.c fuel) (env.put l w) s := by
    simp only [stepD, semAt]
  rw [hp] at hne hke ⊢
  obtain ⟨vals, hvals, hne⟩ := noErr_lift hne
  rw [hvals, lift_ok] at hke ⊢
  obtain ⟨succs, hsuccs, hne⟩ := noErr_lift hne
  rw [hsuccs, lift_ok] at hke ⊢
  cases n with
  | zero =>
    simp [outsF, collect] at hsuccs
  | succ n =>
  rw [SpockIR.outsF_succ] at hsuccs
  obtain ⟨-, hcne, hmem⟩ := SpockIR.collect_outs_ok (SpockIR.img_actionD _ _ _ _) hsuccs
  -- The callee's program is its body on the frame of the arguments.
  have hcall : actionD (semAt n C.c fuel) C.c a vals =
      stepD (semAt n C.c fuel) (Env.ofArgs vals act.locals.length) act.body ∧
      vals.length = act.params ∧ act.params ≤ act.locals.length := by
    have hc := hcne
    unfold actionD at hc ⊢
    rw [hact] at hc ⊢
    simp only at hc ⊢
    split at hc
    · exact absurd (Act.run_fail.2 rfl) (hc _ default)
    · next hcond =>
      simp only [bne_iff_ne, ne_eq, Bool.or_eq_true, decide_eq_true_eq, not_or,
        Decidable.not_not, Nat.not_lt] at hcond
      rw [if_neg (by simp only [bne_iff_ne, ne_eq, Bool.or_eq_true, decide_eq_true_eq]; omega)]
      exact ⟨rfl, hcond.1, hcond.2⟩
  obtain ⟨hcall, hlen, hle⟩ := hcall
  rw [hcall] at hcne hmem
  -- The TT side: the arguments bound, then the body.
  obtain ⟨m₀, hv'⟩ := inv_evalsF hvals
  have heq := evalA_lets (ρ := ρ) body hs hxl hu hR hv'
  have hvt := sims_vtl hs hR hv'
  have hvl : vals.length = args.length := by
    have := hvt.length; rw [List.length_map] at this; omega
  have hRc := rel_params (C := C) (ρ := ρ) hn (by omega) (by omega) hvt (n := act.locals.length)
  rw [heq]
  -- The callee's continuation: the caller's rest, under the caller's scope.
  let Φ' : ValEnv → Prop := fun ρ' => Φ ρ' ∧ Rel C N sc ρ' env
  let KE' : IVal → Prop := fun w => NoErr (stepD (semAt (n + 1) C.c fuel) (env.put l w) s) default ∧
    ∀ u, Yields (stepD (semAt (n + 1) C.c fuel) (env.put l w) s) u → KE u
  let K' : IVal → IVal → Prop := fun w u =>
    ∃ u', Yields (stepD (semAt (n + 1) C.c fuel) (env.put l w) s) u' ∧ K u' u
  have hst' : Stable Φ' (U ++ sc.map (·.2.1)) := by
    intro ρ' z v hz ⟨h1, h2⟩
    refine ⟨hst ρ' z v (fun h => hz (List.mem_append_left _ h)) h1, h2.extend ?_ v⟩
    refine List.all_eq_true.2 fun ⟨l', z', t'⟩ hm => ?_
    simp only [bne_iff_ne, ne_eq]
    rintro rfl
    exact hz (List.mem_append_right _ (List.mem_map.2 ⟨_, hm, rfl⟩))
  have hK' : KSpec C Φ' KE' K' (.bind y ar) ly fty := by
    intro ρ' t w ⟨h1, h2⟩ ht hw ⟨k1, k2⟩
    simp only [Kont.ap]
    have : evalActionM cfgE ρ' (.letAct y t ar) =
        evalActionM cfgE (ρ'.extend y (bk C.c.prog w)) ar := by
      simp [evalActionM, ht]
    rw [this]
    exact har Φ KE K (n + 1) fuel _ _ hst (h2.put hl hf hw) (hst ρ' y _ hy h1) hK k1 k2
  have hΦ' : Φ' (extendAll ρ xs (bkL C.c.prog vals)) := hst'.extendAll hxU ⟨hΦ, hR⟩
  have hin : ∀ w, Yields (stepD (semAt n C.c fuel) (Env.ofArgs vals act.locals.length) act.body) w →
      w ∈ succs := fun w hw => (hmem w).2 hw
  have hb := hbody Φ' KE' K' n fuel _ _ hst' hRc hΦ' hK' hcne fun w hw =>
    ⟨noErr_oneOf hne (hin w hw), fun u hu => hke u (SpockIR.run_oneOf.2 ⟨w, hin w hw, hu⟩)⟩
  refine hb.congr fun u => ?_
  constructor
  · rintro ⟨w, h1, u', h2, h3⟩
    exact ⟨u', SpockIR.run_oneOf.2 ⟨w, hin w h1, h2⟩, h3⟩
  · rintro ⟨u', h1, h2⟩
    obtain ⟨w, hw, h1⟩ := SpockIR.run_oneOf.1 h1
    exact ⟨w, (hmem w).1 hw, u', h1, h2⟩

theorem simS_req {cnd : SpockIR.Expr} {t : Step} {tc : TypedTLA.Expr} {aT : Action}
    (hc : Sim C N sc cnd tc) (ht : SimS C N sc U κ ty fty t aT) :
    SimS C N sc U κ ty fty (.ite cnd t .stop) (.req tc aT) :=
  simS_ite_gen hc ht simS_stop fun ρ b hv => by
    cases b <;> simp [evalActionM, evalActionsM, hv]

theorem simS_ite {cnd : SpockIR.Expr} {t e : Step} {tc : TypedTLA.Expr} {aT ae : Action}
    (hc : Sim C N sc cnd tc) (ht : SimS C N sc U κ ty fty t aT)
    (he : SimS C N sc U κ ty fty e ae) :
    SimS C N sc U κ ty fty (.ite cnd t e) (.any [.req tc aT, .req (.not tc) ae]) :=
  simS_ite_gen hc ht he fun ρ b hv => by
    cases b <;> simp [evalActionM, evalActionsM, TypedTLA.evalM, hv]

/-! ### The executable lift -/

/-- **The lift of a step** on the frame `ls`, its scope `sc`, under the continuation `κ` whose
environment property reads the names `U`, the yields of type `ty`. `k` is the inlining depth,
which names the variables; `none` where a rule does not apply or a check fails. -/
def liftS (C : Cx) : Nat → Nat → List SpockIR.Local → Scope → List Var → Kont → TyId → Step →
    Option Action
  | 0, _, _, _, _, _, _, _ => none
  | f + 1, k, ls, sc, U, κ, ty, st =>
    let r := liftP C f k ls.length sc
    match st with
    | .yield e => do
      let t ← r e
      if tyEqv C.c.prog tyFuel (tyOf e) ty then some (κ.ap t) else none
    | .stop => some (.any [])
    | .let_ l v s => do
      let x := localVar k l
      let tv ← r v
      let a ← liftS C f k ls ((l, x, tyOf v) :: sc) U κ ty s
      if decide (l < ls.length) && freshFor sc l x && !U.contains x then some (.letAct x tv a)
      else none
    | .oneOf l d s => do
      let (el, td) ← liftDom C r d
      let x := localVar k l
      let a ← liftS C f k ls ((l, x, el) :: sc) U κ ty s
      if decide (l < ls.length) && freshFor sc l x && !U.contains x then some (.oneOf x td a)
      else none
    | .any bs => do
      let as ← bs.mapM (liftS C f k ls sc U κ ty)
      some (.any as)
    | .ite cnd t .stop => do
      let tc ← r cnd
      let aT ← liftS C f k ls sc U κ ty t
      some (.req tc aT)
    | .ite cnd t e => do
      let tc ← r cnd
      let aT ← liftS C f k ls sc U κ ty t
      let ae ← liftS C f k ls sc U κ ty e
      some (.any [.req tc aT, .req (.not tc) ae])
    | .bind l a args s => do
      let act ← C.c.prog.actions[a]?
      let lc ← ls[l]?
      let targs ← args.mapM r
      let y := localVar k l
      let ar ← liftS C f k ls ((l, y, lc.ty) :: sc) U κ ty s
      let xs := paramVars (k + 1) args.length
      let U' := U ++ sc.map (·.2.1)
      let body ← liftS C f (k + 1) act.locals (paramScope 0 xs (args.map tyOf)) U'
        (.bind y ar) lc.ty act.body
      if decide (l < ls.length) && freshFor sc l y && !U.contains y && decide xs.Nodup &&
          xs.all (unused sc) && xs.all (fun x => !U'.contains x) then
        some (letsA (xs.zip targs) body)
      else none
    | _ => none

theorem not_mem_of_contains {x : Var} {U : List Var} (h : U.contains x = false) : x ∉ U := by
  simpa using h

theorem simSs_of_mapM {N : Nat} {sc : Scope} {U : List Var} {κ : Kont} {ty fty : TyId}
    {g : Step → Option Action} (hg : ∀ b a, g b = some a → SimS C N sc U κ ty fty b a) :
    ∀ {bs : List Step} {as : List Action}, bs.mapM g = some as → SimSs C N sc U κ ty fty bs as
  | [], as, h => by simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; trivial
  | b :: bs, as, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, as', has, rfl⟩ := h
    exact ⟨hg b a ha, simSs_of_mapM hg has⟩

/-- **The lift of steps is sound.** -/
theorem liftS_sound : ∀ (f k : Nat) (ls : List SpockIR.Local) (sc : Scope) (U : List Var)
    (κ : Kont) (ty fty : TyId) (st : Step) (a : Action),
    liftS C f k ls sc U κ ty st = some a → SimS C ls.length sc U κ ty fty st a
  | 0, _, _, _, _, _, _, _, _, _, h => by simp [liftS] at h
  | f + 1, k, ls, sc, U, κ, ty, fty, st, a, h => by
    have ih : ∀ {k ls sc U κ ty st a}, liftS C f k ls sc U κ ty st = some a →
        SimS C ls.length sc U κ ty fty st a :=
      fun h => liftS_sound f _ _ _ _ _ _ fty _ _ h
    have hr : ∀ {e t}, liftP C f k ls.length sc e = some t → Sim C ls.length sc e t :=
      fun h => liftP_sound f k _ sc _ _ h
    cases st with
    | yield e =>
      simp only [liftS] at h; peel h
      obtain ⟨t, ht, h⟩ := h
      split at h
      · next he => cases h; exact simS_yield (hr ht) he
      · cases h
    | stop => simp only [liftS, Option.some.injEq] at h; subst h; exact simS_stop
    | let_ l v s =>
      simp only [liftS] at h; peel h
      obtain ⟨tv, htv, a', ha', h⟩ := h
      split at h
      · next hc =>
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
        exact simS_let hc.1.1 hc.1.2 (not_mem_of_contains hc.2) (hr htv) (ih ha')
      · cases h
    | oneOf l d s =>
      simp only [liftS] at h; peel h
      obtain ⟨⟨el, td⟩, hd, a', ha', h⟩ := h
      split at h
      · next hc =>
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
        exact simS_oneOf hc.1.1 hc.1.2 (not_mem_of_contains hc.2)
          (liftDom_sound (fun _ _ h => hr h) hd) (ih ha')
      · cases h
    | any bs =>
      simp only [liftS] at h; peel h
      obtain ⟨as, has, h⟩ := h; cases h
      exact simS_any (simSs_of_mapM (fun _ _ h => ih h) has)
    | ite cnd t e =>
      cases e with
      | stop =>
        simp only [liftS] at h; peel h
        obtain ⟨tc, htc, aT, haT, h⟩ := h; cases h
        exact simS_req (hr htc) (ih haT)
      | _ =>
        simp only [liftS] at h; peel h
        obtain ⟨tc, htc, aT, haT, ae, hae, h⟩ := h; cases h
        exact simS_ite (hr htc) (ih haT) (ih hae)
    | bind l b args s =>
      simp only [liftS] at h; peel h
      obtain ⟨act, hact, lc, hlc, targs, htargs, ar, har, body, hbody, h⟩ := h
      split at h
      · next hc =>
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true]
          at hc
        obtain ⟨⟨⟨⟨⟨hl, hf⟩, hy⟩, hn⟩, hu⟩, hxU⟩ := hc
        exact simS_bind hact (sims_of_mapM (fun _ _ h => hr h) htargs) hl hf
          (not_mem_of_contains hy) (by simp [paramVars]) hn hu
          (fun x hx => not_mem_of_contains (by simpa using hxU x hx)) (ih har) (ih hbody)
      · cases h
    | match_ _ _ => simp [liftS] at h
    | random _ _ _ => simp [liftS] at h

end Pipeline.Lowering
