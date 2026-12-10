import Pipeline.IR.SimE

/-!
# The simulation of actions

A lowered action is an IR step, whose meaning is a program in `Act` (`SpockIR.stepD`) and whose
successors the evaluator reads off that program (`SpockIR.collect`). `sim_a`: when the IR lists
the successors `l` of a lowered action without error,

1. the Typed TLA action does not err;
2. every Typed TLA successor is canonical and its encoding is in `l`;
3. every element of `l` is the encoding of a Typed TLA successor.

The proof is on runs (`Agree`), by induction on the action: an IR error is a failing run, so a
program with no failing run evaluated each of its expressions, and `sim_e` applies to each.
-/

namespace Pipeline.IR

open TypedTLA
open SpockIR (Prog Step stepD anyD semAt evalF domainF Ctx Env M collect outs)
open Composed (Act Out)

/-- No run of `p` from `s₀` fails. -/
def NoErr (p : Prog) (s₀ : SpockIR.Val) : Prop := ∀ e s, ¬ p.Run s₀ (.err e s)

/-- The good runs of `p` end in exactly the encodings of the successors `r.1`, which are
canonical, and `r` has no error. -/
def Agree (p : Prog) (r : List Val × Bool) (s₀ : SpockIR.Val) : Prop :=
  r.2 = false ∧ (∀ s ∈ r.1, Canon s ∧ p.Run s₀ (.ok () (enc s))) ∧
    ∀ w, p.Run s₀ (.ok () w) → ∃ s ∈ r.1, enc s = w

section programs
variable {s₀ : SpockIR.Val}

/-- A program built on an evaluation that has no failing run: the evaluation succeeded. -/
theorem noErr_lift {α : Type} {m : M α} {k : α → Prog} (h : NoErr (Prog.lift m k) s₀) :
    ∃ a, m = .ok a ∧ NoErr (k a) s₀ := by
  cases m with
  | ok a => exact ⟨a, rfl, h⟩
  | error e => exact absurd (Act.run_fail.2 rfl) (h e s₀)

theorem noErr_oneOf {α : Type} {xs : List α} {k : α → Prog} (h : NoErr (Prog.oneOf xs k) s₀)
    {x : α} (hx : x ∈ xs) : NoErr (k x) s₀ :=
  fun e s hr => h e s (SpockIR.run_oneOf.2 ⟨x, hx, hr⟩)

theorem agree_none : Agree Prog.none ([], false) s₀ :=
  ⟨rfl, fun _ h => absurd h List.not_mem_nil, fun w h => by
    simp [Prog.none, Act.run_pick] at h⟩

theorem agree_or {p q : Prog} {r₁ r₂ : List Val × Bool} (hp : Agree p r₁ s₀)
    (hq : Agree q r₂ s₀) : Agree (Prog.or p q) (r₁.1 ++ r₂.1, r₁.2 || r₂.2) s₀ := by
  have run : ∀ o, (Prog.or p q).Run s₀ o ↔ p.Run s₀ o ∨ q.Run s₀ o := fun o => by
    simp [Prog.or, SpockIR.run_oneOf, or_comm]
  refine ⟨by simp [hp.1, hq.1], fun s hs => ?_, fun w hw => ?_⟩
  · rcases List.mem_append.1 hs with hs | hs
    · exact ⟨(hp.2.1 s hs).1, (run _).2 (Or.inl (hp.2.1 s hs).2)⟩
    · exact ⟨(hq.2.1 s hs).1, (run _).2 (Or.inr (hq.2.1 s hs).2)⟩
  · rcases (run _).1 hw with hw | hw
    · obtain ⟨s, hs, e⟩ := hp.2.2 w hw
      exact ⟨s, List.mem_append_left _ hs, e⟩
    · obtain ⟨s, hs, e⟩ := hq.2.2 w hw
      exact ⟨s, List.mem_append_right _ hs, e⟩

theorem noErr_or {p q : Prog} (h : NoErr (Prog.or p q) s₀) : NoErr p s₀ ∧ NoErr q s₀ :=
  ⟨fun e s hr => h e s (by simp [Prog.or, SpockIR.run_oneOf, hr]),
   fun e s hr => h e s (by simp [Prog.or, SpockIR.run_oneOf, hr])⟩

/-- A choice over a canonical domain, element by element. -/
theorem agree_oneOf {k : SpockIR.Val → Prog} {f : Val → List Val × Bool} {l : List Val}
    (h : ∀ v ∈ l, Agree (k (enc v)) (f v) s₀) :
    Agree (Prog.oneOf (encL l) k) (evalAction.evalOneOfList f l) s₀ := by
  refine ⟨evalOneOfList_noErr fun v hv => (h v hv).1, fun s hs => ?_, fun w hw => ?_⟩
  · obtain ⟨v, hv, hs⟩ := evalOneOfList_mem.1 hs
    refine ⟨((h v hv).2.1 s hs).1, SpockIR.run_oneOf.2 ⟨enc v, ?_, ((h v hv).2.1 s hs).2⟩⟩
    rw [encL_eq_map]; exact List.mem_map_of_mem hv
  · obtain ⟨x, hx, hr⟩ := SpockIR.run_oneOf.1 hw
    rw [encL_eq_map] at hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
    obtain ⟨s, hs, e⟩ := (h v hv).2.2 w hr
    exact ⟨s, evalOneOfList_mem.2 ⟨v, hv, hs⟩, e⟩

end programs

/-- The lowered step `st` simulates the action `a`, on runs. -/
def SimA (cfg : Cfg) (T : RecTable) (N : Nat) (σ : Scope) (a : Action) (st : Step) : Prop :=
  ∀ (n : Nat) (c : Ctx) (fuel : Nat) (ρ : ValEnv) (env : Env) (s₀ : SpockIR.Val),
    Rel cfg T [] N σ c fuel .empty ρ env → NoErr (stepD (semAt n c fuel) env st) s₀ →
    Agree (stepD (semAt n c fuel) env st) (evalActionM cfg ρ a) s₀

variable {cfg : Cfg} {T : RecTable} {N : Nat} {σ : Scope}

theorem sim_ret {e : Expr} {x : SpockIR.Expr} (he : SimE cfg T [] N σ e x) :
    SimA cfg T N σ (.ret e) (.yield x) := by
  intro n c fuel ρ env s₀ hR hne
  have hp : stepD (semAt n c fuel) env (.yield x) =
      Prog.lift (evalF n c fuel env x) Act.set := by simp only [stepD, semAt]
  rw [hp] at hne ⊢
  obtain ⟨w, hw, -⟩ := noErr_lift hne
  obtain ⟨v, hv, hc, rfl⟩ := he _ _ _ _ _ _ _ hR hw
  rw [hw]
  have : evalActionM cfg ρ (.ret e) = ([v], false) := by simp [evalActionM, hv]
  rw [this]
  refine ⟨rfl, fun s hs => ?_, fun w hr => ?_⟩
  · cases List.mem_singleton.1 hs
    exact ⟨hc, Act.run_set.2 rfl⟩
  · cases Act.run_set.1 hr
    exact ⟨v, List.mem_singleton.2 rfl, rfl⟩

theorem sim_letAct {x : Var} {e : Expr} {a : Action} {xe : SpockIR.Expr} {k : Step}
    (hd : σ.length < N) (he : SimE cfg T [] N σ e xe) (ha : SimA cfg T N (some x :: σ) a k) :
    SimA cfg T N σ (.letAct x e a) (.let_ σ.length xe k) := by
  intro n c fuel ρ env s₀ hR hne
  have hp : stepD (semAt n c fuel) env (.let_ σ.length xe k) =
      Prog.lift (evalF n c fuel env xe) fun w => stepD (semAt n c fuel) (env.put σ.length w) k := by
    simp only [stepD, semAt]
  rw [hp] at hne ⊢
  obtain ⟨w, hw, hne⟩ := noErr_lift hne
  obtain ⟨v, hv, hc, rfl⟩ := he _ _ _ _ _ _ _ hR hw
  rw [hw]
  have : evalActionM cfg ρ (.letAct x e a) = evalActionM cfg (ρ.extend x v) a := by simp [evalActionM, hv]
  rw [this]
  exact ha _ _ _ _ _ _ (hR.put_fresh hd x hc) hne

theorem sim_req {e : Expr} {a : Action} {xe : SpockIR.Expr} {k : Step}
    (he : SimE cfg T [] N σ e xe) (ha : SimA cfg T N σ a k) : SimA cfg T N σ (.req e a) (.ite xe k .stop) := by
  intro n c fuel ρ env s₀ hR hne
  have hp : stepD (semAt n c fuel) env (.ite xe k .stop) =
      Prog.lift (evalF n c fuel env xe >>= SpockIR.Val.asBool) fun b =>
        if b then stepD (semAt n c fuel) env k else Prog.none := by
    simp only [stepD, semAt]
  rw [hp] at hne ⊢
  obtain ⟨b, hb, hne⟩ := noErr_lift hne
  rw [hb]
  obtain ⟨w, hw, hwb⟩ := bind_ok.1 hb
  have hv := he.bool hR (by rw [hw, asBool_ok.1 hwb])
  cases b with
  | true =>
    have : evalActionM cfg ρ (.req e a) = evalActionM cfg ρ a := by simp [evalActionM, hv]
    rw [this]
    exact ha _ _ _ _ _ _ hR hne
  | false =>
    have : evalActionM cfg ρ (.req e a) = ([], false) := by simp [evalActionM, hv]
    rw [this]
    exact agree_none

theorem sim_oneOf {x : Var} {dom : Expr} {a : Action} {xd : SpockIR.Expr} {k : Step}
    (hd : σ.length < N) (hdom : SimE cfg T [] N σ dom xd) (ha : SimA cfg T N (some x :: σ) a k) :
    SimA cfg T N σ (.oneOf x dom a) (.oneOf σ.length (.set xd) k) := by
  intro n c fuel ρ env s₀ hR hne
  have hp : stepD (semAt n c fuel) env (.oneOf σ.length (.set xd) k) =
      Prog.lift (domainF n c fuel env (.set xd)) fun xs =>
        Prog.oneOf xs fun w => stepD (semAt n c fuel) (env.put σ.length w) k := by
    simp only [stepD, semAt]
  rw [hp] at hne ⊢
  obtain ⟨xs, hxs, hne⟩ := noErr_lift hne
  rw [hxs]
  obtain ⟨m, hm⟩ := domainF_set_ok hxs
  obtain ⟨l, hl, hcl, hil, rfl⟩ := hdom.domain hR hm
  have : evalActionM cfg ρ (.oneOf x dom a) =
      evalAction.evalOneOfList (fun v => evalActionM cfg (ρ.extend x v) a) l := by
    simp [evalActionM, hl, sortVals_inc hil]
  rw [this]
  refine agree_oneOf fun v hv => ha _ _ _ _ _ _ (hR.put_fresh hd x (canonL_iff.1 hcl v hv)) ?_
  refine noErr_oneOf hne ?_
  rw [encL_eq_map]; exact List.mem_map_of_mem hv

/-- The lowered branches `ks` simulate the branches `bs` of an `any`. -/
def SimAs (cfg : Cfg) (T : RecTable) (N : Nat) (σ : Scope) (bs : List Action) (ks : List Step) : Prop :=
  ∀ (n : Nat) (c : Ctx) (fuel : Nat) (ρ : ValEnv) (env : Env) (s₀ : SpockIR.Val),
    Rel cfg T [] N σ c fuel .empty ρ env → NoErr (anyD (semAt n c fuel) env ks) s₀ →
    Agree (anyD (semAt n c fuel) env ks) (evalActionsM cfg ρ bs) s₀

theorem sim_any_nil : SimAs cfg T N σ [] [] := by
  intro n c fuel ρ env s₀ _ _
  simp only [anyD, evalActionsM]
  exact agree_none

theorem sim_any_cons {a : Action} {bs : List Action} {k : Step} {ks : List Step}
    (ha : SimA cfg T N σ a k) (hbs : SimAs cfg T N σ bs ks) : SimAs cfg T N σ (a :: bs) (k :: ks) := by
  intro n c fuel ρ env s₀ hR hne
  simp only [anyD, evalActionsM] at hne ⊢
  obtain ⟨h1, h2⟩ := noErr_or hne
  exact agree_or (ha _ _ _ _ _ _ hR h1) (hbs _ _ _ _ _ _ hR h2)

theorem sim_any {bs : List Action} {ks : List Step} (h : SimAs cfg T N σ bs ks) :
    SimA cfg T N σ (.any bs) (.any ks) := by
  intro n c fuel ρ env s₀ hR hne
  simp only [stepD, evalActionM] at hne ⊢
  exact h _ _ _ _ _ _ hR hne

mutual
/-- The simulation of actions on runs, for every action `lowerA` lowers. -/
theorem sim_a_run {cfg : Cfg} {T : RecTable} {N : Nat} : ∀ (a : Action) {σ : Scope} {st : Step},
    lowerA N T σ a = some st → SimA cfg T N σ a st
  | .ret e, σ, st, h => by
    simp only [lowerA, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    exact sim_ret (sim_e e hx)
  | .letAct y e a, σ, st, h => by
    simp only [lowerA, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Scope.fresh_some] at h
    obtain ⟨d, ⟨rfl, hd⟩, xe, he, k, hk, rfl⟩ := h
    exact sim_letAct hd (sim_e e he) (sim_a_run a hk)
  | .req e a, σ, st, h => by
    simp only [lowerA, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨xe, he, k, hk, rfl⟩ := h
    exact sim_req (sim_e e he) (sim_a_run a hk)
  | .any bs, σ, st, h => by
    simp only [lowerA, Option.map_eq_some_iff] at h
    obtain ⟨ks, hks, rfl⟩ := h
    exact sim_any (sim_as_run bs hks)
  | .oneOf y dom a, σ, st, h => by
    simp only [lowerA, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Scope.fresh_some] at h
    obtain ⟨d, ⟨rfl, hd⟩, xd, hdom, k, hk, rfl⟩ := h
    exact sim_oneOf hd (sim_e dom hdom) (sim_a_run a hk)

theorem sim_as_run {cfg : Cfg} {T : RecTable} {N : Nat} : ∀ (bs : List Action) {σ : Scope} {ks : List Step},
    lowerAs N T σ bs = some ks → SimAs cfg T N σ bs ks
  | [], σ, ks, h => by
    simp only [lowerAs, Option.some.injEq] at h
    subst h
    exact sim_any_nil
  | a :: bs, σ, ks, h => by
    simp only [lowerAs, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨k, hk, ks', hks, rfl⟩ := h
    exact sim_any_cons (sim_a_run a hk) (sim_as_run bs hks)
end

/-- The IR's successor list `l` against a Typed TLA action's result `r`, in three clauses: `r`
has no error; every successor in `r` is canonical and its encoding is in `l`; every element of
`l` is the encoding of a successor in `r`. -/
def Listed (r : List Val × Bool) (l : List SpockIR.Val) : Prop :=
  r.2 = false ∧ (∀ s ∈ r.1, Canon s ∧ enc s ∈ l) ∧ ∀ w ∈ l, ∃ s ∈ r.1, enc s = w

/-- **The simulation of actions.** When the IR lists the successors `l` of a lowered action
without error, `l` is the Typed TLA action's successors (`Listed`). -/
theorem sim_a {cfg : Cfg} {T : RecTable} {N : Nat} {σ : Scope} {a : Action} {st : Step}
    (hl : lowerA N T σ a = some st)
    {n : Nat} {c : Ctx} {fuel : Nat} {ρ : ValEnv} {env : Env} {l : List SpockIR.Val}
    (hR : Rel cfg T [] N σ c fuel .empty ρ env) (h : collect (outs (stepD (semAt n c fuel) env st)) = .ok l) :
    Listed (evalActionM cfg ρ a) l := by
  obtain ⟨-, hne, hmem⟩ := SpockIR.collect_outs_ok (SpockIR.img_stepD _ _ _) h
  obtain ⟨h1, h2, h3⟩ := sim_a_run a hl n c fuel ρ env default hR hne
  exact ⟨h1, fun s hs => ⟨(h2 s hs).1, (hmem _).2 (h2 s hs).2⟩, fun w hw => h3 w ((hmem w).1 hw)⟩

end Pipeline.IR
