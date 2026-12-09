import Composed.EffectSource

/-!
# Good runs of a source term, listed

`Source.runs hd ob e env s` lists good runs of the term `e` under the handler `hd`: each entry
is a log, the datum and the handle state returned, and the final workload state. It reads the
outcomes of each workload step and of each operation off `Act.eval`, so it is a function the
kernel can run, and `seval_of_runs` says every entry is a run of `SEval`. This is how a good
run under a driver with its own state is exhibited where the term is too long to step by hand
(`Discipline.TokenRingBag`: the token ring's actions under a one-slot network).

The list is sound, not complete: a loop (`iter`) and a forged handle list nothing, and an
outcome `Act.eval` gave up on (`none`) is skipped.
-/

namespace Composed

namespace Source

variable {E : Type → Type} {ρ ε D τ : Type}

/-- A listed good run: the log, the datum, the handle state, the workload state. -/
abbrev GoodRun (E : Type → Type) (ρ D τ : Type) : Type 1 := List (Event E) × D × τ × ρ

/-- The good outcomes among listed ones. -/
def goods {σ α : Type} : List (Option (Out σ ε α)) → List (α × σ)
  | [] => []
  | some (.ok a s) :: l => (a, s) :: goods l
  | _ :: l => goods l

theorem mem_goods {σ α : Type} {a : α} {s : σ} :
    ∀ {l : List (Option (Out σ ε α))}, (a, s) ∈ goods l → some (.ok a s) ∈ l
  | [], h => by cases h
  | some (.ok a' s') :: l, h => by
    rcases List.mem_cons.1 h with h | h
    · cases h; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem_goods h)
  | some (.err _ _) :: l, h => List.mem_cons_of_mem _ (mem_goods (l := l) h)
  | none :: l, h => List.mem_cons_of_mem _ (mem_goods (l := l) h)

/-- Good runs of `e` from `env` and `s` under `hd`, in the order `Act.eval` lists outcomes. -/
def runs (hd : Handler E τ ε) (ob : τ → D) : Tm E ρ ε D → Env D τ → ρ → List (GoodRun E ρ D τ)
  | .ret x h, env, s => match env h with
    | .hnd t => [([], (env x).obs ob, t, s)]
    | .data _ => []
  | .act x a ys k, env, s =>
    (goods (Act.eval 0 (a (obsArgs ob env ys)) s)).flatMap fun p =>
      runs hd ob k (upd env x (.data p.1)) p.2
  | .op h' x c enc h ys k, env, s => match env h with
    | .hnd t =>
      (goods (Act.eval 0 (hd _ (c (obsArgs ob env ys))) t)).flatMap fun p =>
        (runs hd ob k (upd (upd env h' (.hnd p.2)) x (.data (enc p.1))) s).map fun r =>
          (⟨c (obsArgs ob env ys), p.1⟩ :: r.1, r.2)
    | .data _ => []
  | .cp y x k, env, s => runs hd ob k (upd env y (env x)) s
  | .ite p x e₁ e₂, env, s =>
    if p ((env x).obs ob) then runs hd ob e₁ env s else runs hd ob e₂ env s
  | .bnd h' x e₁ e₂, env, s =>
    (runs hd ob e₁ env s).flatMap fun r₁ =>
      (runs hd ob e₂ (upd (upd env h' (.hnd r₁.2.2.1)) x (.data r₁.2.1)) r₁.2.2.2).map fun r₂ =>
        (r₁.1 ++ r₂.1, r₂.2)
  | .iter _ _ _ _, _, _ => []
  | .forge _ _ _ _ _, _, _ => []

/-- **Every listed run is a run.** -/
theorem seval_of_runs {hd : Handler E τ ε} {ob : τ → D} :
    ∀ {e : Tm E ρ ε D} {env : Env D τ} {s : ρ} {r : GoodRun E ρ D τ}, r ∈ runs hd ob e env s →
      SEval hd ob e env s r.1 (.ok (r.2.1, r.2.2.1) r.2.2.2)
  | .ret x h, env, s, r, hr => by
    simp only [runs] at hr
    cases hh : env h with
    | data _ => rw [hh] at hr; cases hr
    | hnd t =>
      rw [hh] at hr
      cases List.mem_singleton.1 hr
      exact .ret hh
  | .act x a ys k, env, s, r, hr => by
    simp only [runs, List.mem_flatMap] at hr
    obtain ⟨p, hp, hk⟩ := hr
    exact .actOk (Act.eval_sound (mem_goods hp)) (seval_of_runs hk)
  | .op h' x c enc h ys k, env, s, r, hr => by
    simp only [runs] at hr
    cases hh : env h with
    | data _ => rw [hh] at hr; cases hr
    | hnd t =>
      rw [hh] at hr
      simp only [List.mem_flatMap, List.mem_map] at hr
      obtain ⟨p, hp, r', hk, rfl⟩ := hr
      exact .opOk hh (Act.eval_sound (mem_goods hp)) (seval_of_runs hk)
  | .cp y x k, env, s, r, hr => by
    simp only [runs] at hr
    exact .cp (seval_of_runs hr)
  | .ite p x e₁ e₂, env, s, r, hr => by
    simp only [runs] at hr
    cases hp : p ((env x).obs ob) with
    | true => rw [hp] at hr; exact .iteT hp (seval_of_runs hr)
    | false => rw [hp] at hr; exact .iteF hp (seval_of_runs hr)
  | .bnd h' x e₁ e₂, env, s, r, hr => by
    simp only [runs, List.mem_flatMap, List.mem_map] at hr
    obtain ⟨r₁, h₁, r₂, h₂, rfl⟩ := hr
    exact .bndOk (seval_of_runs h₁) (seval_of_runs h₂)
  | .iter _ _ _ _, _, _, _, hr => by simp only [runs] at hr; cases hr
  | .forge _ _ _ _ _, _, _, _, hr => by simp only [runs] at hr; cases hr

end Source

end Composed
