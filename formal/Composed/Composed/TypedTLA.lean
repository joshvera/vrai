import Composed.Act
import TypedTLA.Actions

/-!
# Typed TLA's actions in the step layer

`denote ρ a` is Typed TLA's nondeterministic action `a` (`formal/TypedTLA/Actions.lean`) as a
step program over the state `Val`: `ret e` writes the value of `e` as the next state, `req`
is a guard, `any` and `oneOf` are choices (`oneOf` over `sortVals`, as `evalAction` does), and
every evaluation error is `fail ()`. `ofAction envOf a` reads the current state, builds the
environment with `envOf`, and runs `denote`.

* `denote_ok`, `denote_err`: the outcomes of `denote` are exactly `evalAction`'s candidates and
  its error flag.
* `toTransition_ofAction`, `errs_ofAction`: so the transition relation the temporal layer sees
  is `evalAction`'s successor set, and an error is reachable iff `evalAction` reports one.
* `toTransition_ofAction_sem`: under typing and `wdAction`, it is also `semAction`.
* `halts_ofAction`: the image has no loop and never diverges, so `wp` and `wlp` agree on it.
* `listed_ofAction`: the image chooses only from lists, so `Act.eval_complete` applies: `eval`
  finds every outcome of it. Of the three embeddings this is the only one `eval` says
  anything about.
-/

namespace Composed

open TypedTLA

/-- Typed TLA's action `a` in environment `ρ`, as a step program writing the next state. -/
def denote (ρ : ValEnv) : Action → Act Val Unit Unit
  | .ret e =>
      match eval ρ e with
      | .ok v => Act.set v
      | .err => Act.fail ()
  | .letAct x e a =>
      match eval ρ e with
      | .ok v => denote (ρ.extend x v) a
      | .err => Act.fail ()
  | .req cond a =>
      match eval ρ cond with
      | .ok (.bool true) => denote ρ a
      | .ok (.bool false) => Act.assume False
      | _ => Act.fail ()
  | .any [] => Act.assume False
  | .any (a :: rest) =>
      Act.bind (Act.pick (.list [true, false])) fun b =>
        bif b then denote ρ a else denote ρ (.any rest)
  | .oneOf x dom a =>
      match eval ρ dom with
      | .ok (.set xs) =>
          Act.bind (Act.pick (.list (sortVals xs))) fun v => denote (ρ.extend x v) a
      | _ => Act.fail ()

/-- Run `a` from the current state, in the environment `envOf` builds from it. -/
def ofAction (envOf : Val → ValEnv) (a : Action) : Act Val Unit Unit :=
  Act.bind Act.get fun s => denote (envOf s) a

private theorem run_choose_bool {f : Bool → Act Val Unit Unit} {s : Val} {o : Out Val Unit Unit} :
    (Act.bind (Act.pick (.list [true, false])) f).Run s o ↔
      (f true).Run s o ∨ (f false).Run s o := by
  rw [Act.run_pick_bind]
  constructor
  · rintro ⟨b, _, h⟩
    cases b with
    | false => exact Or.inr h
    | true => exact Or.inl h
  · rintro (h | h)
    · have hm : true ∈ [true, false] := by simp
      exact ⟨true, hm, h⟩
    · have hm : false ∈ [true, false] := by simp
      exact ⟨false, hm, h⟩

private theorem run_choose_nil {s : Val} {o : Out Val Unit Unit} :
    ¬ (Act.assume False : Act Val Unit Unit).Run s o :=
  fun h => (Act.run_assume.1 h).1

private theorem mem_oneOfList {f : Val → List Val × Bool} {xs : List Val} {w : Val} :
    w ∈ (evalAction.evalOneOfList f xs).1 ↔ ∃ v, v ∈ xs ∧ w ∈ (f v).1 := by
  induction xs with
  | nil => simp [evalAction.evalOneOfList]
  | cons v vs ih =>
    simp only [evalAction.evalOneOfList, List.mem_append, List.mem_cons, ih]
    exact ⟨fun h => h.elim (fun h1 => ⟨v, Or.inl rfl, h1⟩)
                           (fun ⟨u, hu, hw⟩ => ⟨u, Or.inr hu, hw⟩),
           fun ⟨u, hu, hw⟩ => hu.elim (fun h1 => by subst h1; exact Or.inl hw)
                                      (fun h2 => Or.inr ⟨u, h2, hw⟩)⟩

private theorem err_oneOfList {f : Val → List Val × Bool} {xs : List Val} :
    (evalAction.evalOneOfList f xs).2 = true ↔ ∃ v, v ∈ xs ∧ (f v).2 = true := by
  induction xs with
  | nil => simp [evalAction.evalOneOfList]
  | cons v vs ih =>
    simp only [evalAction.evalOneOfList, Bool.or_eq_true, List.mem_cons, ih]
    exact ⟨fun h => h.elim (fun h1 => ⟨v, Or.inl rfl, h1⟩)
                           (fun ⟨u, hu, hw⟩ => ⟨u, Or.inr hu, hw⟩),
           fun ⟨u, hu, hw⟩ => hu.elim (fun h1 => by subst h1; exact Or.inl hw)
                                      (fun h2 => Or.inr ⟨u, h2, hw⟩)⟩

/-- The successful outcomes of `denote ρ a` are `evalAction ρ a`'s candidates. -/
theorem denote_ok : ∀ (ρ : ValEnv) (a : Action) (s v : Val),
    (denote ρ a).Run s (.ok () v) ↔ v ∈ (evalAction ρ a).1
  | ρ, .ret e, s, v => by
    cases h : eval ρ e with
    | ok w => simp [denote, evalAction, h, Act.run_set]
    | err => simp [denote, evalAction, h, Act.run_fail]
  | ρ, .letAct x e a, s, v => by
    cases h : eval ρ e with
    | ok w =>
      simp only [denote, evalAction, h]
      exact denote_ok (ρ.extend x w) a s v
    | err => simp [denote, evalAction, h, Act.run_fail]
  | ρ, .req cond a, s, v => by
    cases h : eval ρ cond with
    | err => simp [denote, evalAction, h, Act.run_fail]
    | ok vc =>
      cases vc with
      | bool b =>
        cases b with
        | false =>
          simp only [denote, evalAction, h, List.not_mem_nil, iff_false]
          exact run_choose_nil
        | true =>
          simp only [denote, evalAction, h]
          exact denote_ok ρ a s v
      | _ => simp [denote, evalAction, h, Act.run_fail]
  | ρ, .any [], s, v => by
    simp only [denote, evalAction, List.not_mem_nil, iff_false]
    exact run_choose_nil
  | ρ, .any (a :: rest), s, v => by
    have ih1 := denote_ok ρ a s v
    have ih2 := denote_ok ρ (.any rest) s v
    simp only [denote]
    rw [run_choose_bool]
    simp only [Bool.cond_true, Bool.cond_false, evalAction, List.mem_append]
    rw [ih1, ih2]
  | ρ, .oneOf x dom a, s, v => by
    cases h : eval ρ dom with
    | err => simp [denote, evalAction, h, Act.run_fail]
    | ok vd =>
      cases vd with
      | set xs =>
        simp only [denote, evalAction, h]
        rw [Act.run_pick_bind, mem_oneOfList]
        constructor
        · rintro ⟨u, hu, hr⟩; exact ⟨u, hu, (denote_ok _ a s v).1 hr⟩
        · rintro ⟨u, hu, hm⟩; exact ⟨u, hu, (denote_ok _ a s v).2 hm⟩
      | _ => simp [denote, evalAction, h, Act.run_fail]

/-- `denote ρ a` can fail iff `evalAction ρ a` reports an error. -/
theorem denote_err : ∀ (ρ : ValEnv) (a : Action) (s : Val),
    (∃ s', (denote ρ a).Run s (.err () s')) ↔ (evalAction ρ a).2 = true
  | ρ, .ret e, s => by
    cases h : eval ρ e with
    | ok w => simp [denote, evalAction, h, Act.run_set]
    | err => simp [denote, evalAction, h, Act.run_fail]
  | ρ, .letAct x e a, s => by
    cases h : eval ρ e with
    | ok w =>
      simp only [denote, evalAction, h]
      exact denote_err (ρ.extend x w) a s
    | err => simp [denote, evalAction, h, Act.run_fail]
  | ρ, .req cond a, s => by
    cases h : eval ρ cond with
    | err => simp [denote, evalAction, h, Act.run_fail]
    | ok vc =>
      cases vc with
      | bool b =>
        cases b with
        | false =>
          simp only [denote, evalAction, h, Bool.false_eq_true, iff_false]
          rintro ⟨s', hr⟩
          exact run_choose_nil hr
        | true =>
          simp only [denote, evalAction, h]
          exact denote_err ρ a s
      | _ => simp [denote, evalAction, h, Act.run_fail]
  | ρ, .any [], s => by
    simp only [denote, evalAction, Bool.false_eq_true, iff_false]
    rintro ⟨s', hr⟩
    exact run_choose_nil hr
  | ρ, .any (a :: rest), s => by
    have ih1 := denote_err ρ a s
    have ih2 := denote_err ρ (.any rest) s
    simp only [denote, evalAction, Bool.or_eq_true]
    rw [← ih1, ← ih2]
    constructor
    · rintro ⟨s', hr⟩
      rcases run_choose_bool.1 hr with h | h
      · exact Or.inl ⟨s', h⟩
      · exact Or.inr ⟨s', h⟩
    · rintro (⟨s', h⟩ | ⟨s', h⟩)
      · exact ⟨s', run_choose_bool.2 (Or.inl h)⟩
      · exact ⟨s', run_choose_bool.2 (Or.inr h)⟩
  | ρ, .oneOf x dom a, s => by
    cases h : eval ρ dom with
    | err => simp [denote, evalAction, h, Act.run_fail]
    | ok vd =>
      cases vd with
      | set xs =>
        simp only [denote, evalAction, h]
        rw [err_oneOfList]
        constructor
        · rintro ⟨s', hr⟩
          obtain ⟨u, hu, hr⟩ := Act.run_pick_bind.1 hr
          exact ⟨u, hu, (denote_err _ a s).1 ⟨s', hr⟩⟩
        · rintro ⟨u, hu, he⟩
          obtain ⟨s', hr⟩ := (denote_err _ a s).2 he
          exact ⟨s', Act.run_pick_bind.2 ⟨u, hu, hr⟩⟩
      | _ => simp [denote, evalAction, h, Act.run_fail]

/-- `denote ρ a` has no loop and chooses only from lists: every run is finite, and every
atomic step is listed. -/
theorem denote_halts_listed : ∀ (ρ : ValEnv) (a : Action),
    (∀ s : Val, (denote ρ a).Halts s) ∧ (denote ρ a).Listed
  | ρ, .ret e => by
    cases h : eval ρ e with
    | ok w =>
      simp only [denote, h]
      exact ⟨fun _ => Act.Halts.step, Act.listed_det⟩
    | err =>
      simp only [denote, h]
      exact ⟨fun _ => Act.Halts.step, Act.listed_det⟩
  | ρ, .letAct x e a => by
    cases h : eval ρ e with
    | ok w =>
      simp only [denote, h]
      exact denote_halts_listed (ρ.extend x w) a
    | err =>
      simp only [denote, h]
      exact ⟨fun _ => Act.Halts.step, Act.listed_det⟩
  | ρ, .req cond a => by
    cases h : eval ρ cond with
    | err =>
      simp only [denote, h]
      exact ⟨fun _ => Act.Halts.step, Act.listed_det⟩
    | ok vc =>
      cases vc with
      | bool b =>
        cases b with
        | false =>
          simp only [denote, h]
          exact ⟨fun _ => Act.Halts.step, Act.listed_pick⟩
        | true =>
          simp only [denote, h]
          exact denote_halts_listed ρ a
      | _ =>
        simp only [denote, h]
        exact ⟨fun _ => Act.Halts.step, Act.listed_det⟩
  | ρ, .any [] => by
    simp only [denote]
    exact ⟨fun _ => Act.Halts.step, Act.listed_pick⟩
  | ρ, .any (a :: rest) => by
    have ih1 := denote_halts_listed ρ a
    have ih2 := denote_halts_listed ρ (.any rest)
    simp only [denote]
    refine ⟨fun s => Act.Halts.bind Act.Halts.step ?_, Act.listed_pick, ?_⟩
    · intro b s' _
      cases b with
      | false => exact ih2.1 s'
      | true => exact ih1.1 s'
    · intro b
      cases b with
      | false => exact ih2.2
      | true => exact ih1.2
  | ρ, .oneOf x dom a => by
    cases h : eval ρ dom with
    | err =>
      simp only [denote, h]
      exact ⟨fun _ => Act.Halts.step, Act.listed_det⟩
    | ok vd =>
      cases vd with
      | set xs =>
        simp only [denote, h]
        exact ⟨fun s => Act.Halts.bind Act.Halts.step
            (fun v s' _ => (denote_halts_listed _ a).1 s'),
          Act.listed_pick, fun v => (denote_halts_listed _ a).2⟩
      | _ =>
        simp only [denote, h]
        exact ⟨fun _ => Act.Halts.step, Act.listed_det⟩

/-- The image of a Typed TLA action never diverges, so `wp` and `wlp` agree on it. -/
theorem halts_ofAction (envOf : Val → ValEnv) (a : Action) (s : Val) :
    (ofAction envOf a).Halts s :=
  Act.Halts.bind Act.Halts.step (fun s' _ _ => (denote_halts_listed (envOf s') a).1 _)

/-- The image of a Typed TLA action chooses only from lists, so `eval` finds every outcome
of it (`Act.eval_complete`). -/
theorem listed_ofAction (envOf : Val → ValEnv) (a : Action) : (ofAction envOf a).Listed :=
  ⟨Act.listed_det, fun s => (denote_halts_listed (envOf s) a).2⟩

/-- **Typed TLA embedding.** The transition relation of `ofAction envOf a` is `evalAction`'s
successor set. -/
theorem toTransition_ofAction (envOf : Val → ValEnv) (a : Action) (s s' : Val) :
    (ofAction envOf a).toTransition s s' ↔ s' ∈ (evalAction (envOf s) a).1 := by
  simp only [Act.toTransition, ofAction, Act.run_get_bind]
  constructor
  · rintro ⟨⟨⟩, h⟩; exact (denote_ok _ a s s').1 h
  · intro h; exact ⟨(), (denote_ok _ a s s').2 h⟩

/-- An error is reachable in one step iff `evalAction` reports one. -/
theorem errs_ofAction (envOf : Val → ValEnv) (a : Action) (s : Val) :
    (ofAction envOf a).Errs s ↔ (evalAction (envOf s) a).2 = true := by
  simp only [Act.Errs, ofAction, Act.run_get_bind]
  rw [← denote_err]
  constructor
  · rintro ⟨⟨⟩, s', h⟩; exact ⟨s', h⟩
  · rintro ⟨s', h⟩; exact ⟨(), s', h⟩

/-- Under typing and `wdAction`, the transition relation is also the classical denotation
`semAction`, and no error is reachable. -/
theorem toTransition_ofAction_sem {Γ : TyEnv} {τ : Ty} (envOf : Val → ValEnv) (a : Action)
    (s : Val) (ht : HasActionType Γ a τ) (hEnv : EnvOk Γ (envOf s))
    (hwd : wdAction (envOf s) a) :
    (∀ s', (ofAction envOf a).toTransition s s' ↔ semAction (envOf s) a s') ∧
      ¬ (ofAction envOf a).Errs s := by
  obtain ⟨herr, hmem⟩ := wd_action_adequacy ht hEnv hwd
  refine ⟨fun s' => (toTransition_ofAction envOf a s s').trans (hmem s'), ?_⟩
  rw [errs_ofAction, herr]
  exact Bool.false_ne_true

end Composed
