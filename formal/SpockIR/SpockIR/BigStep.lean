import SpockIR.Den

/-!
# A big-step semantics of steps, independent of `Act`, and its agreement with `stepD`

`Steps S env st r` is an inductive relation, one or two rules per construct, that says `r` is
an outcome of step `st` in environment `env`: `.ok s`, a successor, or `.error e`. It mentions
no program, no outcome list and no budget; `S` gives the meaning of the expressions in the
step, as in `stepD`.

`runs_stepD_iff`: the outcomes of the runs of `stepD S env st`, from any start state, are
exactly the outcomes `Steps` derives. So `stepD` is a denotation of this relation in `Act`,
the evaluator reads it off `Act.eval` (`SpockIR.Den`), and the start state is immaterial.
-/

namespace SpockIR

open Composed

/-- What an `Act` outcome says about a step: a successor or an error. -/
def toRes : Out Val Err Unit → M Val
  | .ok () s => .ok s
  | .err e _ => .error e

/-- The big-step relation of steps. -/
inductive Steps (S : Sem) : Env → Step → M Val → Prop where
  | yield {env e v} : S.eval env e = .ok v → Steps S env (.yield e) (.ok v)
  | yieldErr {env e er} : S.eval env e = .error er → Steps S env (.yield e) (.error er)
  | let_ {env l v k x r} : S.eval env v = .ok x → Steps S (env.put l x) k r →
      Steps S env (.let_ l v k) r
  | letErr {env l v k er} : S.eval env v = .error er → Steps S env (.let_ l v k) (.error er)
  | oneOf {env l d k xs x r} : S.domain env d = .ok xs → x ∈ xs → Steps S (env.put l x) k r →
      Steps S env (.oneOf l d k) r
  | oneOfErr {env l d k er} : S.domain env d = .error er → Steps S env (.oneOf l d k) (.error er)
  | any {env bs b r} : b ∈ bs → Steps S env b r → Steps S env (.any bs) r
  | ite {env c t f b r} : (do (← S.eval env c).asBool) = .ok b →
      Steps S env (if b then t else f) r → Steps S env (.ite c t f) r
  | iteErr {env c t f er} : (do (← S.eval env c).asBool) = .error er →
      Steps S env (.ite c t f) (.error er)
  | match_ {env s arms v env' k r} : S.eval env s = .ok v → findArm v env arms = some (env', k) →
      Steps S env' k r → Steps S env (.match_ s arms) r
  | matchNone {env s arms v} : S.eval env s = .ok v → findArm v env arms = none →
      Steps S env (.match_ s arms) (.error (.undefined "no arm of the match matches"))
  | matchErr {env s arms er} : S.eval env s = .error er → Steps S env (.match_ s arms) (.error er)
  | bind {env l a args k vals succs s' r} : S.evals env args = .ok vals →
      S.call a vals = .ok succs → s' ∈ succs → Steps S (env.put l s') k r →
      Steps S env (.bind l a args k) r
  | bindArgsErr {env l a args k er} : S.evals env args = .error er →
      Steps S env (.bind l a args k) (.error er)
  | bindCallErr {env l a args k vals er} : S.evals env args = .ok vals →
      S.call a vals = .error er → Steps S env (.bind l a args k) (.error er)
  | random {env l d o xs vs v} : S.domain env d = .ok xs →
      xs.mapM (fun x => S.eval (env.put l x) o) = .ok vs → v ∈ vs →
      Steps S env (.random l d o) (.ok v)
  | randomDomErr {env l d o er} : S.domain env d = .error er →
      Steps S env (.random l d o) (.error er)
  | randomErr {env l d o xs er} : S.domain env d = .ok xs →
      xs.mapM (fun x => S.eval (env.put l x) o) = .error er →
      Steps S env (.random l d o) (.error er)

/-- The results of a program's runs from `s₀`. -/
def Res (p : Prog) (s₀ : Val) (r : M Val) : Prop := ∃ o, p.Run s₀ o ∧ toRes o = r

section
variable {s₀ : Val} {r : M Val}

theorem res_fail {e : Err} : Res (Act.fail e) s₀ r ↔ r = .error e := by
  simp only [Res, Act.run_fail]
  exact ⟨fun ⟨o, ho, hr⟩ => by subst ho; exact hr.symm, fun h => ⟨_, rfl, h.symm⟩⟩

theorem res_set {v : Val} : Res (Act.set v) s₀ r ↔ r = .ok v := by
  simp only [Res, Act.run_set]
  exact ⟨fun ⟨o, ho, hr⟩ => by subst ho; exact hr.symm, fun h => ⟨_, rfl, h.symm⟩⟩

theorem res_none : ¬ Res Prog.none s₀ r := by
  rintro ⟨o, ho, -⟩
  simp [Prog.none, Act.run_pick] at ho

theorem res_lift {α : Type} {m : M α} {k : α → Prog} :
    Res (Prog.lift m k) s₀ r ↔ (∃ a, m = .ok a ∧ Res (k a) s₀ r) ∨ (∃ e, m = .error e ∧ r = .error e) := by
  cases m with
  | ok a => simp [Prog.lift]
  | error e => simp [Prog.lift, res_fail]

theorem res_oneOf {α : Type} {xs : List α} {k : α → Prog} :
    Res (Prog.oneOf xs k) s₀ r ↔ ∃ x ∈ xs, Res (k x) s₀ r := by
  simp only [Res, run_oneOf]
  exact ⟨fun ⟨o, ⟨x, hx, ho⟩, hr⟩ => ⟨x, hx, o, ho, hr⟩,
    fun ⟨x, hx, o, ho, hr⟩ => ⟨o, ⟨x, hx, ho⟩, hr⟩⟩

theorem res_or {p q : Prog} : Res (Prog.or p q) s₀ r ↔ Res p s₀ r ∨ Res q s₀ r := by
  simp only [Prog.or, res_oneOf, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left, ite_true, Bool.false_eq_true, ite_false]

theorem findArm_armsD (S : Sem) (env : Env) (v : Val) :
    ∀ arms : List (Pattern × Step), armsD S env v arms = match findArm v env arms with
      | some (env', k) => stepD S env' k
      | none => Act.fail (.undefined "no arm of the match matches")
  | [] => by simp [armsD, findArm]
  | (p, k) :: arms => by
    show (match matchPat p v env with
      | some env' => stepD S env' k
      | none => armsD S env v arms) = _
    simp only [findArm]
    cases h : matchPat p v env with
    | some env' => rfl
    | none => exact findArm_armsD S env v arms

mutual
/-- **`stepD` denotes `Steps`.** From any start state, the results of the runs of a step's
program are exactly the outcomes the big-step relation derives. -/
theorem res_stepD (S : Sem) (s₀ : Val) : ∀ (env : Env) (st : Step) (r : M Val),
    Res (stepD S env st) s₀ r ↔ Steps S env st r
  | env, .yield e, r => by
    simp only [stepD, res_lift, res_set]
    constructor
    · rintro (⟨v, hv, rfl⟩ | ⟨er, he, rfl⟩)
      · exact .yield hv
      · exact .yieldErr he
    · intro h; cases h with
      | yield hv => exact Or.inl ⟨_, hv, rfl⟩
      | yieldErr he => exact Or.inr ⟨_, he, rfl⟩
  | env, .stop, r => by
    simp only [stepD]
    exact ⟨fun h => absurd h res_none, fun h => nomatch h⟩
  | env, .let_ l v k, r => by
    simp only [stepD, res_lift]
    constructor
    · rintro (⟨x, hx, h⟩ | ⟨er, he, rfl⟩)
      · exact .let_ hx ((res_stepD S s₀ _ k r).1 h)
      · exact .letErr he
    · intro h; cases h with
      | let_ hx h => exact Or.inl ⟨_, hx, (res_stepD S s₀ _ k r).2 h⟩
      | letErr he => exact Or.inr ⟨_, he, rfl⟩
  | env, .oneOf l d k, r => by
    simp only [stepD, res_lift, res_oneOf]
    constructor
    · rintro (⟨xs, hxs, x, hx, h⟩ | ⟨er, he, rfl⟩)
      · exact .oneOf hxs hx ((res_stepD S s₀ _ k r).1 h)
      · exact .oneOfErr he
    · intro h; cases h with
      | oneOf hxs hx h => exact Or.inl ⟨_, hxs, _, hx, (res_stepD S s₀ _ k r).2 h⟩
      | oneOfErr he => exact Or.inr ⟨_, he, rfl⟩
  | env, .any bs, r => by
    simp only [stepD]
    rw [res_anyD S s₀ env bs r]
    constructor
    · rintro ⟨b, hb, h⟩; exact .any hb h
    · intro h; cases h with
      | any hb h => exact ⟨_, hb, h⟩
  | env, .ite c t f, r => by
    simp only [stepD, res_lift]
    constructor
    · rintro (⟨b, hb, h⟩ | ⟨er, he, rfl⟩)
      · refine .ite hb ?_
        cases b
        · exact (res_stepD S s₀ env f r).1 h
        · exact (res_stepD S s₀ env t r).1 h
      · exact .iteErr he
    · intro h; cases h with
      | @ite _ _ _ _ b _ hb h =>
        refine Or.inl ⟨b, hb, ?_⟩
        cases b
        · exact (res_stepD S s₀ env f r).2 h
        · exact (res_stepD S s₀ env t r).2 h
      | iteErr he => exact Or.inr ⟨_, he, rfl⟩
  | env, .match_ s arms, r => by
    simp only [stepD, res_lift]
    constructor
    · rintro (⟨v, hv, h⟩ | ⟨er, he, rfl⟩)
      · rcases (res_armsD S s₀ env v arms r).1 h with ⟨env', k, hf, h⟩ | ⟨hf, rfl⟩
        · exact .match_ hv hf h
        · exact .matchNone hv hf
      · exact .matchErr he
    · intro h; cases h with
      | match_ hv hf h => exact Or.inl ⟨_, hv, (res_armsD S s₀ env _ arms r).2 (Or.inl ⟨_, _, hf, h⟩)⟩
      | matchNone hv hf => exact Or.inl ⟨_, hv, (res_armsD S s₀ env _ arms _).2 (Or.inr ⟨hf, rfl⟩)⟩
      | matchErr he => exact Or.inr ⟨_, he, rfl⟩
  | env, .bind l a args k, r => by
    simp only [stepD, res_lift, res_oneOf]
    constructor
    · rintro (⟨vals, hv, (⟨succs, hc, s', hs, h⟩ | ⟨er, he, rfl⟩)⟩ | ⟨er, he, rfl⟩)
      · exact .bind hv hc hs ((res_stepD S s₀ _ k r).1 h)
      · exact .bindCallErr hv he
      · exact .bindArgsErr he
    · intro h; cases h with
      | bind hv hc hs h => exact Or.inl ⟨_, hv, Or.inl ⟨_, hc, _, hs, (res_stepD S s₀ _ k r).2 h⟩⟩
      | bindArgsErr he => exact Or.inr ⟨_, he, rfl⟩
      | bindCallErr hv he => exact Or.inl ⟨_, hv, Or.inr ⟨_, he, rfl⟩⟩
  | env, .random l d o, r => by
    simp only [stepD, res_lift, res_oneOf, res_set]
    constructor
    · rintro (⟨xs, hxs, (⟨vs, hvs, v, hv, rfl⟩ | ⟨er, he, rfl⟩)⟩ | ⟨er, he, rfl⟩)
      · exact .random hxs hvs hv
      · exact .randomErr hxs he
      · exact .randomDomErr he
    · intro h; cases h with
      | random hxs hvs hv => exact Or.inl ⟨_, hxs, Or.inl ⟨_, hvs, _, hv, rfl⟩⟩
      | randomDomErr he => exact Or.inr ⟨_, he, rfl⟩
      | randomErr hxs he => exact Or.inl ⟨_, hxs, Or.inr ⟨_, he, rfl⟩⟩

theorem res_anyD (S : Sem) (s₀ : Val) (env : Env) : ∀ (bs : List Step) (r : M Val),
    Res (anyD S env bs) s₀ r ↔ ∃ b ∈ bs, Steps S env b r
  | [], r => by simp only [anyD]; exact ⟨fun h => absurd h res_none, fun ⟨_, h, _⟩ => nomatch h⟩
  | b :: bs, r => by
    simp only [anyD, res_or, res_stepD S s₀ env b r, res_anyD S s₀ env bs r, List.mem_cons,
      exists_eq_or_imp]

theorem res_armsD (S : Sem) (s₀ : Val) (env : Env) (v : Val) :
    ∀ (arms : List (Pattern × Step)) (r : M Val),
    Res (armsD S env v arms) s₀ r ↔
      (∃ env' k, findArm v env arms = some (env', k) ∧ Steps S env' k r) ∨
      (findArm v env arms = none ∧ r = .error (.undefined "no arm of the match matches"))
  | [], r => by simp [armsD, findArm, res_fail]
  | (p, k) :: arms, r => by
    show Res (match matchPat p v env with
      | some env' => stepD S env' k
      | none => armsD S env v arms) s₀ r ↔ _
    simp only [findArm]
    cases h : matchPat p v env with
    | some env' =>
      simp only [res_stepD S s₀ env' k r, Option.some.injEq, Prod.mk.injEq, reduceCtorEq,
        false_and, or_false]
      exact ⟨fun h => ⟨_, _, ⟨rfl, rfl⟩, h⟩, fun ⟨_, _, ⟨h1, h2⟩, h⟩ => h1 ▸ h2 ▸ h⟩
    | none => exact res_armsD S s₀ env v arms r
end

end

/-- The theorem in terms of runs: a run of a step's program from `s₀` ends well in `s` iff
`Steps` derives `.ok s`; some run fails with `e` iff it derives `.error e`. -/
theorem run_stepD_iff (S : Sem) (s₀ : Val) (env : Env) (st : Step) :
    (∀ s, (stepD S env st).Run s₀ (.ok () s) ↔ Steps S env st (.ok s)) ∧
    (∀ e, (∃ s, (stepD S env st).Run s₀ (.err e s)) ↔ Steps S env st (.error e)) := by
  refine ⟨fun s => ?_, fun e => ?_⟩
  · rw [← res_stepD S s₀]
    constructor
    · intro h; exact ⟨_, h, rfl⟩
    · rintro ⟨o, ho, hr⟩
      cases o with
      | ok u s' => cases u; cases hr; exact ho
      | err e' s' => cases hr
  · rw [← res_stepD S s₀]
    constructor
    · rintro ⟨s, h⟩; exact ⟨_, h, rfl⟩
    · rintro ⟨o, ho, hr⟩
      cases o with
      | ok u s' => cases hr
      | err e' s' => cases hr; exact ⟨_, ho⟩

end SpockIR
