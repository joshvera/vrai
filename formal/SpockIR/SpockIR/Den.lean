import SpockIR.Eval

/-!
# The denotation of `spock_ir` actions in `Act`, and the evaluator on its image

`stepD` (`SpockIR.Eval`) gives every step of an action body a program in Vrai's `Act`:
`oneOf` and `any` are list choices, `stop` the empty choice, an error `Act.fail`, `yield`
sets the state, `bind` chooses among the callee's successors. Expressions are deterministic
and total (`evalF`, structural on a budget that is never the binding limit), so they are
evaluated while the program is built.

The evaluator does not walk an action body: `runAction` reads the outcomes of the action's
program off `Act.eval` (`collect`, `firstOk`). This file proves that reading exact:

* every program in the image is loop-free and lists its choices (`Img`), so `Act.eval` never
  gives up on it (`none_not_mem_outs`) and lists exactly its runs (`mem_outs_iff`);
* `runAction_ok`: when the evaluator returns successors, they are exactly the states in
  which a run of the action's program ends well, no run fails, and the program halts;
* `runAction_error`: when it returns an error, a run of the program fails with it;
* `firstOk_outs`, `enabled_actionProg` (`SpockIR.Mono`): `enabled` holds iff some run of the
  callee's program ends well (when it returns a value);
* `run_stepD_*`: the denotation clause by clause, in terms of `Act.Run`.

What this does and does not give. Actions (choice, failure, successors, `bind`, `enabled`)
have a meaning in `Act`, independent of the evaluator: `SpockIR.BigStep` gives the same
meaning as an inductive big-step relation, and `SpockIR.Mono` shows the budget never changes
an answer it does not itself cause (so `bind` runs the callee's own program,
`run_stepD_bind_actionProg`). `runAction_ok` itself holds of every program in `Img`; its
content is that the evaluator is `Act.eval` on the image. Expressions, domains, patterns and
constants have no second semantics: `evalF` is their definition, now total and structural, so
theorems about it are about a known function rather than an opaque constant. Still trusted:
that `evalF` and the step rules are Spock's semantics (tested by the walk diff), the front
end (JSON to `Program`), and, for kernel-checked certificates, that the `--lean` emitter
writes the program it read.
-/

namespace SpockIR

open Composed

/-- A program of the image: no loop, and every choice a list. -/
def Img : {α : Type} → Act Val Err α → Prop
  | _, .step f => ∀ s, ∃ xs, f s = .list xs
  | _, .bind x f => Img x ∧ ∀ a, Img (f a)
  | _, .loop _ _ => False

theorem none_not_mem_eval (n : Nat) : ∀ {α : Type} (x : Act Val Err α) (s : Val),
    Img x → none ∉ Act.eval n x s
  | _, .step f, s, h => by
    obtain ⟨xs, hxs⟩ := h s
    simp only [Act.eval, hxs, Dom.enum, List.mem_map, reduceCtorEq, and_false, exists_false,
      not_false_eq_true]
  | _, .bind x f, s, h => by
    intro hm
    simp only [Act.eval, List.mem_flatMap] at hm
    obtain ⟨y, hy, hn⟩ := hm
    match y, hy, hn with
    | none, hy, _ => exact none_not_mem_eval n x s h.1 hy
    | some (.err e s'), _, hn => simp [Act.evalK] at hn
    | some (.ok a s'), _, hn => exact none_not_mem_eval n (f a) s' (h.2 a) hn
  | _, .loop _ _, _, h => h.elim

theorem img_det {α : Type} {g : Val → Out Val Err α} : Img (Act.det g) := fun s => ⟨[g s], rfl⟩
theorem img_fail {α : Type} {e : Err} : Img (Act.fail e : Act Val Err α) := img_det
theorem img_set {s : Val} : Img (Act.set s : Act Val Err Unit) := img_det
theorem img_pick {α : Type} {xs : List α} : Img (Act.pick (.list xs) : Act Val Err α) :=
  fun s => ⟨xs.map fun x => .ok x s, rfl⟩
theorem img_none : Img Prog.none := img_pick

theorem img_lift {α : Type} {m : M α} {k : α → Prog} (h : ∀ a, Img (k a)) :
    Img (Prog.lift m k) := by
  cases m with
  | ok a => exact h a
  | error e => exact img_fail

theorem img_oneOf {α : Type} {xs : List α} {k : α → Prog} (h : ∀ a, Img (k a)) :
    Img (Prog.oneOf xs k) := ⟨img_pick, h⟩

theorem img_or {p q : Prog} (hp : Img p) (hq : Img q) : Img (Prog.or p q) :=
  img_oneOf fun b => by cases b <;> assumption

mutual
theorem img_stepD (S : Sem) : ∀ (env : Env) (st : Step), Img (stepD S env st)
  | _, .yield _ => img_lift fun _ => img_set
  | _, .stop => img_none
  | _, .let_ _ _ k => img_lift fun _ => img_stepD S _ k
  | _, .oneOf _ _ k => img_lift fun _ => img_oneOf fun _ => img_stepD S _ k
  | env, .any bs => img_anyD S env bs
  | env, .ite _ t f => img_lift fun b => by
      cases b
      · exact img_stepD S env f
      · exact img_stepD S env t
  | env, .match_ _ arms => img_lift fun v => img_armsD S env v arms
  | _, .bind _ _ _ k => img_lift fun _ => img_lift fun _ => img_oneOf fun _ => img_stepD S _ k
  | _, .random _ _ _ => img_lift fun _ => img_lift fun _ => img_oneOf fun _ => img_set

theorem img_anyD (S : Sem) (env : Env) : ∀ bs : List Step, Img (anyD S env bs)
  | [] => img_none
  | b :: bs => img_or (img_stepD S env b) (img_anyD S env bs)

theorem img_armsD (S : Sem) (env : Env) (v : Val) :
    ∀ arms : List (Pattern × Step), Img (armsD S env v arms)
  | [] => img_fail
  | (p, k) :: arms => by
    show Img (match matchPat p v env with
      | some env' => stepD S env' k
      | none => armsD S env v arms)
    split
    · exact img_stepD S _ k
    · exact img_armsD S env v arms
end

theorem img_actionD (S : Sem) (c : Ctx) (a : ActionId) (args : List Val) :
    Img (actionD S c a args) := by
  unfold actionD
  split
  · exact img_fail
  · split
    · exact img_fail
    · exact img_stepD S _ _

/-! ### Reading outcomes off `Act.eval` -/

theorem none_not_mem_outs {p : Prog} (hp : Img p) : none ∉ outs p :=
  none_not_mem_eval 0 p default hp

/-- On the image, `outs` lists exactly the runs from the initial state. -/
theorem mem_outs_iff {p : Prog} (hp : Img p) (o : Out Val Err Unit) :
    some o ∈ outs p ↔ p.Run default o :=
  Act.eval_exact (none_not_mem_outs hp) o

theorem halts_of_img {p : Prog} (hp : Img p) : p.Halts default :=
  Act.halts_of_eval (none_not_mem_outs hp)

theorem collect_ok : ∀ {xs : Outs} {l : List Val}, collect xs = .ok l →
    (∀ e s, some (.err e s) ∉ xs) ∧ ∀ s, s ∈ l ↔ some (.ok () s) ∈ xs
  | [], l, h => by
    simp only [collect, pure, Except.pure, Except.ok.injEq] at h
    subst h; simp
  | none :: _, _, h => by simp [collect, throw, throwThe, MonadExceptOf.throw] at h
  | some (.err _ _) :: _, _, h => by simp [collect, throw, throwThe, MonadExceptOf.throw] at h
  | some (.ok () s) :: rest, l, h => by
    simp only [collect] at h
    cases hr : collect rest with
    | error e => simp [hr, bind, Except.bind] at h
    | ok l' =>
      simp only [hr, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      subst h
      obtain ⟨h1, h2⟩ := collect_ok hr
      refine ⟨fun e s' hm => ?_, fun s' => ?_⟩
      · simp only [List.mem_cons, Option.some.injEq, reduceCtorEq, false_or] at hm
        exact h1 e s' hm
      · simp only [List.mem_cons, h2, Option.some.injEq, Out.ok.injEq, true_and]


theorem collect_error : ∀ {xs : Outs} {e : Err}, collect xs = .error e →
    none ∈ xs ∨ ∃ s, some (.err e s) ∈ xs
  | [], _, h => by simp [collect, pure, Except.pure] at h
  | none :: _, _, _ => Or.inl (List.mem_cons_self ..)
  | some (.err e' s) :: _, e, h => by
    simp only [collect, throw, throwThe, MonadExceptOf.throw, Except.error.injEq] at h
    subst h
    exact Or.inr ⟨s, List.mem_cons_self ..⟩
  | some (.ok () s) :: rest, e, h => by
    simp only [collect] at h
    cases hr : collect rest with
    | error e' =>
      simp only [hr, bind, Except.bind, Except.error.injEq] at h
      subst h
      rcases collect_error hr with h | ⟨s', h⟩
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact Or.inr ⟨s', List.mem_cons_of_mem _ h⟩
    | ok l' => simp [hr, bind, Except.bind, pure, Except.pure] at h

theorem firstOk_true : ∀ {xs : Outs}, firstOk xs = .ok true → ∃ s, some (.ok () s) ∈ xs
  | [], h => by simp [firstOk, pure, Except.pure] at h
  | none :: _, h => by simp [firstOk, throw, throwThe, MonadExceptOf.throw] at h
  | some (.err _ _) :: _, h => by simp [firstOk, throw, throwThe, MonadExceptOf.throw] at h
  | some (.ok () s) :: _, _ => ⟨s, List.mem_cons_self ..⟩

theorem firstOk_false : ∀ {xs : Outs}, firstOk xs = .ok false → xs = []
  | [], _ => rfl
  | none :: _, h => by simp [firstOk, throw, throwThe, MonadExceptOf.throw] at h
  | some (.err _ _) :: _, h => by simp [firstOk, throw, throwThe, MonadExceptOf.throw] at h
  | some (.ok () _) :: _, h => by simp [firstOk, pure, Except.pure] at h

theorem firstOk_error : ∀ {xs : Outs} {e : Err}, firstOk xs = .error e →
    none ∈ xs ∨ ∃ s, some (.err e s) ∈ xs
  | [], _, h => by simp [firstOk, pure, Except.pure] at h
  | none :: _, _, _ => Or.inl (List.mem_cons_self ..)
  | some (.err e' s) :: _, e, h => by
    simp only [firstOk, throw, throwThe, MonadExceptOf.throw, Except.error.injEq] at h
    subst h
    exact Or.inr ⟨s, List.mem_cons_self ..⟩
  | some (.ok () _) :: _, _, h => by simp [firstOk, pure, Except.pure] at h

/-! ### Agreement: the evaluator on the image -/

/-- The successors of a program the evaluator returned are exactly the states its good runs
end in; it has no failing run, and it halts. -/
theorem collect_outs_ok {p : Prog} (hp : Img p) {l : List Val} (h : collect (outs p) = .ok l) :
    p.Halts default ∧ (∀ e s, ¬ p.Run default (.err e s)) ∧
      ∀ s, s ∈ l ↔ p.Run default (.ok () s) := by
  obtain ⟨h1, h2⟩ := collect_ok h
  refine ⟨halts_of_img hp, fun e s hr => h1 e s ((mem_outs_iff hp _).2 hr), fun s => ?_⟩
  rw [h2, mem_outs_iff hp]

/-- An error the evaluator returned is the error of a failing run. -/
theorem collect_outs_error {p : Prog} (hp : Img p) {e : Err} (h : collect (outs p) = .error e) :
    ∃ s, p.Run default (.err e s) := by
  rcases collect_error h with h | ⟨s, h⟩
  · exact absurd h (none_not_mem_outs hp)
  · exact ⟨s, (mem_outs_iff hp _).1 h⟩

theorem runAction_eq (c : Ctx) (fuel : Nat) (a : ActionId) (args : List Val) :
    runAction c fuel a args = collect (outs (actionProg c fuel a args)) := rfl

/-- **The evaluator agrees with the denotation.** When `runAction` returns successors, they
are exactly the states in which a run of the action's `Act` program ends well; no run of it
fails, and it halts. -/
theorem runAction_ok {c : Ctx} {fuel : Nat} {a : ActionId} {args : List Val} {l : List Val}
    (h : runAction c fuel a args = .ok l) :
    (actionProg c fuel a args).Halts default ∧
      (∀ e s, ¬ (actionProg c fuel a args).Run default (.err e s)) ∧
      ∀ s, s ∈ l ↔ (actionProg c fuel a args).Run default (.ok () s) :=
  collect_outs_ok (img_actionD _ _ _ _) h

/-- An error of `runAction` is the error of a failing run of the action's program. -/
theorem runAction_error {c : Ctx} {fuel : Nat} {a : ActionId} {args : List Val} {e : Err}
    (h : runAction c fuel a args = .error e) :
    ∃ s, (actionProg c fuel a args).Run default (.err e s) :=
  collect_outs_error (img_actionD _ _ _ _) h

/-- `enabled`: `firstOk` of a program's outcomes, when it returns a value, says whether some
run ends well. (`evalF` reads `.enabled a args` as `firstOk (outsF n …)`, and `outsF (n + 1)`
is `outs` of the callee's program, `outsF_succ`.) -/
theorem firstOk_outs {p : Prog} (hp : Img p) {b : Bool} (h : firstOk (outs p) = .ok b) :
    b = true ↔ ∃ s, p.Run default (.ok () s) := by
  cases b with
  | true =>
    obtain ⟨s, hs⟩ := firstOk_true h
    exact ⟨fun _ => ⟨s, (mem_outs_iff hp _).1 hs⟩, fun _ => rfl⟩
  | false =>
    have he := firstOk_false h
    refine ⟨fun h => absurd h (by simp), fun ⟨s, hr⟩ => ?_⟩
    have := (mem_outs_iff hp _).2 hr
    rw [he] at this
    simp at this

/-- A callee's successors, as a `bind` step sees them, are the good runs of the callee's
program one budget down. -/
theorem call_semAt_ok {n : Nat} {c : Ctx} {fuel : Nat} {a : ActionId} {vals succs : List Val}
    (h : (semAt (n + 1) c fuel).call a vals = .ok succs) :
    ∀ s, s ∈ succs ↔ (actionD (semAt n c fuel) c a vals).Run default (.ok () s) := by
  have h' : collect (outs (actionD (semAt n c fuel) c a vals)) = .ok succs := by
    rw [← outsF_succ]; exact h
  exact (collect_outs_ok (img_actionD _ _ _ _) h').2.2

/-! ### The denotation, clause by clause -/

section clauses
variable {S : Sem} {env : Env} {s : Val} {o : Out Val Err Unit}

theorem run_lift_error {α : Type} {e : Err} {k : α → Prog} :
    (Prog.lift (.error e) k).Run s o ↔ o = .err e s := Act.run_fail

theorem run_oneOf {α : Type} {xs : List α} {k : α → Prog} :
    (Prog.oneOf xs k).Run s o ↔ ∃ x ∈ xs, (k x).Run s o := by
  simp only [Prog.oneOf, Act.run_pick_bind, Dom.mem_list]

theorem run_stepD_yield {e : Expr} {v : Val} (h : S.eval env e = .ok v) :
    (stepD S env (.yield e)).Run s o ↔ o = .ok () v := by
  simp only [stepD, h, Prog.lift]; exact Act.run_set

theorem run_stepD_stop : ¬ (stepD S env .stop).Run s o := by
  simp only [stepD, Prog.none, Act.run_pick, Dom.mem_list, List.not_mem_nil, false_and,
    exists_false, not_false_eq_true]

theorem run_stepD_oneOf {l : LocalId} {d : Domain} {k : Step} {xs : List Val}
    (h : S.domain env d = .ok xs) :
    (stepD S env (.oneOf l d k)).Run s o ↔ ∃ x ∈ xs, (stepD S (env.put l x) k).Run s o := by
  simp only [stepD, h, Prog.lift]; exact run_oneOf

theorem run_anyD : ∀ {bs : List Step},
    (anyD S env bs).Run s o ↔ ∃ b ∈ bs, (stepD S env b).Run s o
  | [] => by
    simp only [anyD, Prog.none, Act.run_pick, Dom.mem_list, List.not_mem_nil, false_and,
      exists_false]
  | b :: bs => by
    simp only [anyD, Prog.or, run_oneOf, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, ite_true, Bool.false_eq_true, ite_false, run_anyD]

theorem run_stepD_any {bs : List Step} :
    (stepD S env (.any bs)).Run s o ↔ ∃ b ∈ bs, (stepD S env b).Run s o := by
  simp only [stepD]; exact run_anyD

theorem run_stepD_bind {l : LocalId} {a : ActionId} {args : List Expr} {k : Step}
    {vals succs : List Val} (hv : S.evals env args = .ok vals) (hc : S.call a vals = .ok succs) :
    (stepD S env (.bind l a args k)).Run s o ↔
      ∃ s' ∈ succs, (stepD S (env.put l s') k).Run s o := by
  simp only [stepD, hv, hc, Prog.lift]; exact run_oneOf

end clauses

end SpockIR
