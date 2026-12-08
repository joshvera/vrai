import Composed.EffectReplay
import Composed.EvalFuel

/-!
# Commit: the run that performed an operation goes on to a line

The surface's commit rule (`docs/user-effects.md`, "Commit") says that after its first operation
an action cannot block: the implementation has already performed the operation, so a branch
with no successor would leave it moved with no line to describe it. This file states the rule
and proves what it is for.

* `PrefixL h x s tr t y`: a run of `x` from `s` has performed the operations `tr`, the last of
  them just now, and is in `t`; `y` is the rest of `x`, still to run. `tr` is not empty
  (`prefixL_ne_nil`), every good run that performed an operation passes through such a prefix
  (`prefix_of_runL`), and a run of `y` from `t` completes the prefix to a run of `x`
  (`PrefixL.resume`).
* `committed_completes`: the rest of a committed action has a finished run from `t`.
* `committed_extends`, **the model-side statement**: if the action also cannot fail, the rest has
  a good run from `t`, and so the prefix extends to a line (`committed_line` for `LStep`,
  `committed_wline` for `WStep`, with the observation of the end state). The conclusion is about
  the run that reached `t`, which is what the model checker reports on. A conclusion about the
  log alone is weaker: `ab` has a prefix whose log starts a good run while the run that wrote it
  is stuck (`ab_prefix`, `ab_stranded`, `ab_conclusion`).
* `driver_commit`, **the driver-side statement, and what commit buys**: a driver whose
  operations always return (`Total`), running a committed action that halts, goes on from every
  prefix to a finished run; if that run is good, the model has it, with the same log, from
  every related state (`HSim`, `PSim`). Nothing else is asked of the model's handler.
  `driver_commit_line` reads the good case as a wire line of the model, and
  `driver_commit_verdict` adds it to a log the validator has accepted so far
  (`verdict_accepts`).

A run that performed an operation can miss its line in four ways, and each has its own
hypothesis, discharged by a different check:

| no line because | hypothesis | discharged by |
| --- | --- | --- |
| the action's own code blocks | `Committed x`; no handler, no start state | the front end |
| a handler blocks a later operation | `OpsLive h x s []`, where it is reached | the model checker |
| the rest diverges | `(handle h x).Halts s` | the model checker, a variant (`Act.wpD_loop_var`) |
| the rest fails | `(handle h x).wlp ⊤ ⊥ s` | the safety proof (`Prog.soundness`) |

`Committed` is defined by recursion on the program, and does not mention a handler or a start
state. Code that runs before the first operation is unrestricted: a guard there disables the
action before anything happened. Code that may run after an operation is `NoGuard`: every atomic
step of it has an outcome from every state (`Act.NoGuard`). This is a condition on what each
step does, not on how it is written: a `require` whose condition always holds passes, while the
front end rejects every `require`, refutable `let` and `one_of` over a possibly empty set. So
`Committed` is implied by the front end's check, not equal to it, and no lemma here relates the
two (the surface language is not formalised). An outcome may be a failure; that is the fourth
row, not the first.

`OpsLive` is semantic and relative to the handler: every operation that a run reaches after it
performed an operation (`Pending`) has an outcome in the state where it is reached. It is not
a condition on all states (the bag network's `recv` is disabled when nothing is in flight); an
invariant is one way to prove it (`pending_loop`). The first operation is unrestricted: a
handler's guard on it disables the action. Two cases need nothing from the checker: an action
that performs at most one operation per run (`OneOp`, by recursion on the program;
`opsLive_of_oneOp`, `oneOp_extends`), and a handler whose operations always return (`Total`;
`opsLive_of_total`).

Limits.

* `Committed` is conservative in two places. After `bind x f`, `f` counts as running after an
  operation whenever `x` contains one, even if some branch of `x` performs none. A loop that
  contains an operation is `NoGuard` from its first round on, because any round may follow one
  that performed an operation.
* `NoGuard` asks for an outcome from every state; a guard that holds in every reachable state is
  still rejected. It ranges over every result of an earlier operation, so a guard on a received
  message is rejected (`Examples/NetTerms.lean`, `deliverGuardS`).
* Termination and absence of failure are assumed from the start state `s` of the action, for
  all of its runs, not only for the continuations of the given prefix.
* `OpsLive` has no executable counterpart here: nothing relates it to what the model checker
  computes.
* The model-side hypotheses are about the model's handler. A driver's handler may fail where the
  model's does not (`NetEffect.stranded`: a harness failure after a logged operation). Such a
  failure ends no line and stays possible; `driver_commit` says it is the only other way a
  total driver's run of a committed, halting action can end.
* Each hypothesis is needed: `Examples/NetCommit.lean` has, for each of the first three rows, an
  action that satisfies the others and has a prefix with no extension, and for `driver_commit` a
  total simulating driver that an uncommitted action strands (`sendGuard_driver`).
-/

namespace Composed

namespace Act

variable {σ τ ε α β : Type}

/-- No atomic step is a guard: each has an outcome, good or not, from every state. A recursion
on the program's shape with a condition on what each step does; it holds of a step however it is
written (`Act.assume True` passes), and it does not depend on a start state. -/
def NoGuard : {α : Type} → Act σ ε α → Prop
  | _, .step f => ∀ s, ∃ o, (f s).Mem o
  | _, .bind x f => NoGuard x ∧ ∀ a, NoGuard (f a)
  | _, .loop k _ => ∀ a, NoGuard (k a)

theorem noGuard_det {g : σ → Out σ ε α} : (det g).NoGuard :=
  fun s => ⟨g s, List.mem_singleton.2 rfl⟩

/-- A choice over a list is no guard when the list is not empty. -/
theorem noGuard_pick {xs : List α} (hne : xs ≠ []) :
    (Act.pick (.list xs) : Act σ ε α).NoGuard := by
  intro s
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil xs hne
  exact ⟨.ok x s, List.mem_map.2 ⟨x, hx, rfl⟩⟩

theorem noGuard_again {k : α → Act σ ε (α ⊕ β)} (hk : ∀ a, (k a).NoGuard) :
    ∀ r, (again k r).NoGuard
  | .inl _ => hk
  | .inr _ => noGuard_det

/-- Running inside a bigger state adds no guard. -/
theorem noGuard_zoom (L : Lens σ τ) : ∀ {α : Type} (x : Act τ ε α), x.NoGuard →
    (zoom L x).NoGuard := by
  intro α x
  induction x with
  | step f =>
    intro hn r
    obtain ⟨o, ho⟩ := hn (L.get r)
    exact ⟨_, Dom.mem_map.2 ⟨o, ho, rfl⟩⟩
  | bind x g ihx ihg => intro hn; exact ⟨ihx hn.1, fun a => ihg a (hn.2 a)⟩
  | loop k a ih => intro hn a'; exact ih a' (hn a')

/-- **A halting program without guards has an outcome**: it cannot block. The outcome may be a
failure. -/
theorem NoGuard.run : ∀ {α : Type} {x : Act σ ε α} {s : σ}, x.Halts s → x.NoGuard →
    ∃ o, x.Run s o := by
  intro α x s hh
  induction hh with
  | @step _ f s =>
    intro hn
    obtain ⟨o, ho⟩ := hn s
    exact ⟨o, Run.step ho⟩
  | @bind _ _ x f s _ _ ihx ihf =>
    intro hn
    have hn' : x.NoGuard ∧ ∀ a, (f a).NoGuard := hn
    obtain ⟨o, ho⟩ := ihx hn'.1
    cases o with
    | err e s' => exact ⟨.err e s', Run.bindErr ho⟩
    | ok a s' =>
      obtain ⟨o₂, ho₂⟩ := ihf a s' ho (hn'.2 a)
      exact ⟨o₂, Run.bindOk ho ho₂⟩
  | @loop _ _ k a s _ ih =>
    intro hn
    have hn' : ∀ a, (k a).NoGuard := hn
    obtain ⟨o, ho⟩ := ih ⟨hn' a, noGuard_again hn'⟩
    exact ⟨o, Run.loop ho⟩

/-- A program without loops halts. -/
theorem NoLoop.halts : ∀ {α : Type} {x : Act σ ε α}, x.NoLoop → ∀ s, x.Halts s := by
  intro α x
  induction x with
  | step f => intro _ s; exact Halts.step
  | bind x g ihx ihg =>
    intro hn s
    exact Halts.bind (ihx hn.1 s) (fun a s' _ => ihg a (hn.2 a) s')
  | loop k a _ => intro hn; exact hn.elim

theorem noLoop_zoom (L : Lens σ τ) : ∀ {α : Type} (x : Act τ ε α), x.NoLoop →
    (zoom L x).NoLoop := by
  intro α x
  induction x with
  | step f => intro _; exact True.intro
  | bind x g ihx ihg => intro hn; exact ⟨ihx hn.1, fun a => ihg a (hn.2 a)⟩
  | loop k a _ => intro hn; exact hn.elim

end Act

namespace Prog

variable {E : Type → Type} {σ ε α β : Type}

/-! ## The front end's half: `Committed` -/

/-- The program contains no operation. -/
def OpFree : {α : Type} → Prog E σ ε α → Prop
  | _, .act _ => True
  | _, .op _ => False
  | _, .bind x f => OpFree x ∧ ∀ a, OpFree (f a)
  | _, .loop k _ => ∀ a, OpFree (k a)

/-- None of the program's own step-layer code is a guard. Operations are not restricted: what
they do is the handler's. -/
def NoGuard : {α : Type} → Prog E σ ε α → Prop
  | _, .act x => x.NoGuard
  | _, .op _ => True
  | _, .bind x f => NoGuard x ∧ ∀ a, NoGuard (f a)
  | _, .loop k _ => ∀ a, NoGuard (k a)

/-- **The commit rule, the front end's half.** The program's own code that may run after an
operation has no guard. Code before the first operation is unrestricted. After `bind x f`, `f`
runs after an operation unless `x` contains none; a loop that contains an operation has no
guard at all, since any round may follow one that performed an operation. -/
def Committed : {α : Type} → Prog E σ ε α → Prop
  | _, .act _ => True
  | _, .op _ => True
  | _, .bind x f => (OpFree x ∧ ∀ a, Committed (f a)) ∨ (Committed x ∧ ∀ a, NoGuard (f a))
  | _, .loop k _ => (∀ a, OpFree (k a)) ∨ ∀ a, NoGuard (k a)

/-- A program with no guard at all is committed. -/
theorem committed_of_noGuard : ∀ {α : Type} {x : Prog E σ ε α}, x.NoGuard → x.Committed := by
  intro α x
  induction x with
  | act x => intro _; exact True.intro
  | op c => intro _; exact True.intro
  | bind x f ihx _ => intro hn; exact Or.inr ⟨ihx hn.1, hn.2⟩
  | loop k a _ => intro hn; exact Or.inr hn

theorem noGuard_again {k : α → Prog E σ ε (α ⊕ β)} (hk : ∀ a, (k a).NoGuard) :
    ∀ r, (again k r).NoGuard
  | .inl _ => hk
  | .inr _ => Act.noGuard_det

theorem opFree_again {k : α → Prog E σ ε (α ⊕ β)} (hk : ∀ a, (k a).OpFree) :
    ∀ r, (again k r).OpFree
  | .inl _ => hk
  | .inr _ => True.intro

/-- At most one operation per run, by the program's shape: of the two sides of a `bind`, one
contains no operation, and a loop contains none. -/
def OneOp : {α : Type} → Prog E σ ε α → Prop
  | _, .act _ => True
  | _, .op _ => True
  | _, .bind x f => (OpFree x ∧ ∀ a, OneOp (f a)) ∨ (OneOp x ∧ ∀ a, OpFree (f a))
  | _, .loop k _ => ∀ a, OpFree (k a)

section Lift

variable {ρ : Type} (F : Lens ρ σ)

theorem opFree_lift : ∀ {α : Type} (x : Prog E σ ε α), x.OpFree → (lift F x).OpFree := by
  intro α x
  induction x with
  | act x => intro _; exact True.intro
  | op c => intro h; exact h
  | bind x f ihx ihf => intro h; exact ⟨ihx h.1, fun a => ihf a (h.2 a)⟩
  | loop k a ih => intro h a'; exact ih a' (h a')

theorem noGuard_lift : ∀ {α : Type} (x : Prog E σ ε α), x.NoGuard → (lift F x).NoGuard := by
  intro α x
  induction x with
  | act x => intro h; exact Act.noGuard_zoom F x h
  | op c => intro _; exact True.intro
  | bind x f ihx ihf => intro h; exact ⟨ihx h.1, fun a => ihf a (h.2 a)⟩
  | loop k a ih => intro h a'; exact ih a' (h a')

/-- The commit rule does not depend on the state the program is placed in. -/
theorem committed_lift : ∀ {α : Type} (x : Prog E σ ε α), x.Committed → (lift F x).Committed := by
  intro α x
  induction x with
  | act x => intro _; exact True.intro
  | op c => intro _; exact True.intro
  | bind x f _ ihf =>
    rintro (h | h)
    · exact Or.inl ⟨opFree_lift F x h.1, fun a => ihf a (h.2 a)⟩
    · rename_i ihx
      exact Or.inr ⟨ihx h.1, fun a => noGuard_lift F (f a) (h.2 a)⟩
  | loop k a _ =>
    rintro (h | h)
    · exact Or.inl fun a' => opFree_lift F (k a') (h a')
    · exact Or.inr fun a' => noGuard_lift F (k a') (h a')

theorem oneOp_lift : ∀ {α : Type} (x : Prog E σ ε α), x.OneOp → (lift F x).OneOp := by
  intro α x
  induction x with
  | act x => intro _; exact True.intro
  | op c => intro _; exact True.intro
  | bind x f ihx ihf =>
    rintro (h | h)
    · exact Or.inl ⟨opFree_lift F x h.1, fun a => ihf a (h.2 a)⟩
    · exact Or.inr ⟨ihx h.1, fun a => opFree_lift F (f a) (h.2 a)⟩
  | loop k a _ => intro h a'; exact opFree_lift F (k a') (h a')

end Lift

/-! ## Prefixes of logged runs -/

/-- `PrefixL h x s tr t y`: a run of `x` from `s` under `h` has performed the operations `tr`,
the last of them just now and with a good result, and is in `t`; `y` is what remains of `x` and
has not run. This is the moment a driver is in after an operation returned: the implementation
has moved. A run of `y` from `t` continues this run, and no other (`PrefixL.resume`). -/
inductive PrefixL (h : Handler E σ ε) : {α : Type} → Prog E σ ε α → σ → List (Event E) → σ →
    Prog E σ ε α → Prop where
  | op {α : Type} {c : E α} {s t : σ} {b : α} (hc : (h α c).Run s (.ok b t)) :
      PrefixL h (.op c) s [⟨c, b⟩] t (.act (Act.pure b))
  | bindL {α β : Type} {x y : Prog E σ ε α} {f : α → Prog E σ ε β} {s t : σ}
      {tr : List (Event E)} (hx : PrefixL h x s tr t y) :
      PrefixL h (.bind x f) s tr t (.bind y f)
  | bindR {α β : Type} {x : Prog E σ ε α} {f : α → Prog E σ ε β} {y : Prog E σ ε β} {s s' t : σ}
      {a : α} {tr₁ tr₂ : List (Event E)} (hx : RunL h x s tr₁ (.ok a s'))
      (hf : PrefixL h (f a) s' tr₂ t y) : PrefixL h (.bind x f) s (tr₁ ++ tr₂) t y
  | loop {α β : Type} {k : α → Prog E σ ε (α ⊕ β)} {a : α} {y : Prog E σ ε β} {s t : σ}
      {tr : List (Event E)} (hl : PrefixL h (.bind (k a) (again k)) s tr t y) :
      PrefixL h (.loop k a) s tr t y

/-- **A run of the rest, from where the prefix stands, completes the prefix to a run of the
whole action**, with the two logs in order. So a statement about the runs of `y` from `t` is
about the continuations of the run that reached `t`, not about other runs with the same log. -/
theorem PrefixL.resume {h : Handler E σ ε} {x y : Prog E σ ε α} {s t : σ} {tr : List (Event E)}
    (hp : PrefixL h x s tr t y) :
    ∀ {tr' : List (Event E)} {o : Out σ ε α}, RunL h y t tr' o → RunL h x s (tr ++ tr') o := by
  induction hp with
  | op hc =>
    intro tr' o hr
    cases hr with
    | act hx =>
      rw [Act.run_pure] at hx
      subst hx
      exact RunL.op hc
  | bindL _ ih =>
    intro tr' o hr
    cases hr with
    | bindOk hy hf => rw [← List.append_assoc]; exact .bindOk (ih hy) hf
    | bindErr hy => exact .bindErr (ih hy)
  | bindR hx _ ih => intro tr' o hr; rw [List.append_assoc]; exact .bindOk hx (ih hr)
  | loop _ ih => intro tr' o hr; exact .loop (ih hr)

/-- A prefix has performed an operation. -/
theorem prefixL_ne_nil {h : Handler E σ ε} {x y : Prog E σ ε α} {s t : σ} {tr : List (Event E)}
    (hp : PrefixL h x s tr t y) : tr ≠ [] := by
  induction hp with
  | op _ => exact List.cons_ne_nil _ _
  | bindL _ ih => exact ih
  | bindR _ _ ih => exact fun he => ih (List.append_eq_nil_iff.1 he).2
  | loop _ ih => exact ih

/-- A program without operations has no prefix. -/
theorem not_opFree_of_prefixL {h : Handler E σ ε} {x y : Prog E σ ε α} {s t : σ}
    {tr : List (Event E)} (hp : PrefixL h x s tr t y) : ¬ x.OpFree := by
  induction hp with
  | op _ => exact fun hf => hf
  | bindL _ ih => exact fun hf => ih hf.1
  | bindR _ _ ih => exact fun hf => ih (hf.2 _)
  | loop _ ih => exact fun hf => ih ⟨hf _, opFree_again hf⟩

/-- **Every good run that performed an operation passes through a prefix with its whole log**:
the moment after its last operation, from which the rest runs to the same end and logs
nothing. -/
theorem prefix_of_runL {h : Handler E σ ε} {x : Prog E σ ε α} {s : σ} {tr : List (Event E)}
    {o : Out σ ε α} (hr : RunL h x s tr o) :
    o.IsOk → tr ≠ [] → ∃ t y, PrefixL h x s tr t y ∧ RunL h y t [] o := by
  induction hr with
  | act _ => intro _ hne; exact absurd rfl hne
  | @op _ c s o hc =>
    intro hok _
    cases o with
    | err _ _ => exact hok.elim
    | ok b t => exact ⟨t, _, .op hc, .act (Act.run_pure.2 rfl)⟩
  | @bindOk _ _ _ _ _ _ _ tr₁ tr₂ _ hx hf ih₁ ih₂ =>
    intro hok hne
    cases tr₂ with
    | nil =>
      rw [List.append_nil] at hne ⊢
      obtain ⟨t, y, ht, hy⟩ := ih₁ True.intro hne
      exact ⟨t, _, .bindL ht, RunL.bindOk (tr₁ := []) hy hf⟩
    | cons ev tr₂ =>
      obtain ⟨t, y, ht, hy⟩ := ih₂ hok (List.cons_ne_nil _ _)
      exact ⟨t, y, .bindR hx ht, hy⟩
  | bindErr _ _ => intro hok; exact hok.elim
  | loop _ ih =>
    intro hok hne
    obtain ⟨t, y, ht, hy⟩ := ih hok hne
    exact ⟨t, y, .loop ht, hy⟩

/-! ### Prefixes, by cases -/

theorem prefixL_act_false {h : Handler E σ ε} {x : Act σ ε α} {y : Prog E σ ε α} {s t : σ}
    {tr : List (Event E)} : ¬ PrefixL h (.act x) s tr t y := fun hp => by cases hp

theorem prefixL_op_inv {h : Handler E σ ε} {c : E α} {y : Prog E σ ε α} {s t : σ}
    {tr : List (Event E)} (hp : PrefixL h (.op c) s tr t y) :
    ∃ b, (h α c).Run s (.ok b t) ∧ tr = [⟨c, b⟩] := by
  cases hp with
  | op hc => exact ⟨_, hc, rfl⟩

theorem prefixL_bind_inv {h : Handler E σ ε} {x : Prog E σ ε α} {f : α → Prog E σ ε β}
    {y : Prog E σ ε β} {s t : σ} {tr : List (Event E)} (hp : PrefixL h (.bind x f) s tr t y) :
    (∃ y₁, PrefixL h x s tr t y₁ ∧ y = .bind y₁ f) ∨
    (∃ a s' tr₁ tr₂, RunL h x s tr₁ (.ok a s') ∧ PrefixL h (f a) s' tr₂ t y ∧
      tr = tr₁ ++ tr₂) := by
  cases hp with
  | bindL hx => exact Or.inl ⟨_, hx, rfl⟩
  | bindR hx hf => exact Or.inr ⟨_, _, _, _, hx, hf, rfl⟩

/-- The prefixes of a loop, round by round: some whole rounds, then a prefix of a round. -/
inductive LoopPrefix (h : Handler E σ ε) {γ β : Type} (k : γ → Prog E σ ε (γ ⊕ β)) :
    γ → σ → List (Event E) → σ → Prop where
  | here {a : γ} {s t : σ} {tr : List (Event E)} {y : Prog E σ ε (γ ⊕ β)}
      (hk : PrefixL h (k a) s tr t y) : LoopPrefix h k a s tr t
  | again {a a' : γ} {s s' t : σ} {tr₁ tr₂ : List (Event E)}
      (hk : RunL h (k a) s tr₁ (.ok (.inl a') s')) (hl : LoopPrefix h k a' s' tr₂ t) :
      LoopPrefix h k a s (tr₁ ++ tr₂) t

theorem loopPrefix_of_prefixL_aux {h : Handler E σ ε} {α : Type} {x y : Prog E σ ε α} {s t : σ}
    {tr : List (Event E)} (hp : PrefixL h x s tr t y) :
    ∀ {γ : Type} (k : γ → Prog E σ ε (γ ⊕ α)) (a : γ),
      (x = .loop k a ∨ x = .bind (k a) (again k)) → LoopPrefix h k a s tr t := by
  induction hp with
  | op _ => intro γ k a heq; rcases heq with heq | heq <;> cases heq
  | bindL hx _ =>
    intro γ k a heq
    rcases heq with heq | heq
    · cases heq
    · cases heq
      exact .here hx
  | @bindR _ _ _ _ _ _ _ _ a₀ _ _ hx hf ihf =>
    intro γ k a heq
    rcases heq with heq | heq
    · cases heq
    · cases heq
      cases a₀ with
      | inl a' => exact .again hx (ihf k a' (Or.inl rfl))
      | inr b => exact (prefixL_act_false hf).elim
  | loop _ ih =>
    intro γ k a heq
    rcases heq with heq | heq
    · cases heq
      exact ih _ _ (Or.inr rfl)
    · cases heq

/-- A prefix of a loop is some whole rounds and a prefix of a round. -/
theorem loopPrefix_of_prefixL {h : Handler E σ ε} {γ : Type} {k : γ → Prog E σ ε (γ ⊕ β)}
    {a : γ} {y : Prog E σ ε β} {s t : σ} {tr : List (Event E)}
    (hp : PrefixL h (.loop k a) s tr t y) : LoopPrefix h k a s tr t :=
  loopPrefix_of_prefixL_aux hp k a (Or.inl rfl)

/-! ## The checker's half: `OpsLive` -/

/-- `Pending h x s tr c t`: a run of `x` from `s` under `h` has performed the operations `tr`,
all with good results, and is about to perform the operation `c` in `t`. -/
inductive Pending (h : Handler E σ ε) : {α : Type} → Prog E σ ε α → σ → List (Event E) →
    {γ : Type} → E γ → σ → Prop where
  | op {α : Type} {c : E α} {s : σ} : Pending h (.op c) s [] c s
  | bindL {α β γ : Type} {x : Prog E σ ε α} {f : α → Prog E σ ε β} {s t : σ}
      {tr : List (Event E)} {c : E γ} (hx : Pending h x s tr c t) :
      Pending h (.bind x f) s tr c t
  | bindR {α β γ : Type} {x : Prog E σ ε α} {f : α → Prog E σ ε β} {s s' t : σ} {a : α}
      {tr₁ tr₂ : List (Event E)} {c : E γ} (hx : RunL h x s tr₁ (.ok a s'))
      (hf : Pending h (f a) s' tr₂ c t) : Pending h (.bind x f) s (tr₁ ++ tr₂) c t
  | loop {α β γ : Type} {k : α → Prog E σ ε (α ⊕ β)} {a : α} {s t : σ} {tr : List (Event E)}
      {c : E γ} (hl : Pending h (.bind (k a) (again k)) s tr c t) : Pending h (.loop k a) s tr c t

/-- **The commit rule, the checker's half.** In a run of `x` from `s` that comes after the
operations `tr₀`, every operation reached after some operation was performed has an outcome,
good or not, in the state where it is reached. `OpsLive h x s []` is the condition on an
action: its first operation is unrestricted. What the model checker reports as "performed an
operation and then has no successor", for a program whose own code has no guard there, is a
failure of this. -/
def OpsLive (h : Handler E σ ε) (x : Prog E σ ε α) (s : σ) (tr₀ : List (Event E)) : Prop :=
  ∀ (tr : List (Event E)) (γ : Type) (c : E γ) (t : σ),
    Pending h x s tr c t → tr₀ ++ tr ≠ [] → ∃ o, (h γ c).Run t o

theorem OpsLive.bindL {h : Handler E σ ε} {x : Prog E σ ε α} {f : α → Prog E σ ε β} {s : σ}
    {tr₀ : List (Event E)} (hl : OpsLive h (.bind x f) s tr₀) : OpsLive h x s tr₀ :=
  fun tr γ c t hp hne => hl tr γ c t (.bindL hp) hne

theorem OpsLive.bindR {h : Handler E σ ε} {x : Prog E σ ε α} {f : α → Prog E σ ε β} {s s' : σ}
    {a : α} {tr₀ tr₁ : List (Event E)} (hl : OpsLive h (.bind x f) s tr₀)
    (hx : RunL h x s tr₁ (.ok a s')) : OpsLive h (f a) s' (tr₀ ++ tr₁) :=
  fun tr γ c t hp hne => hl (tr₁ ++ tr) γ c t (.bindR hx hp) (by rwa [← List.append_assoc])

theorem OpsLive.loop {h : Handler E σ ε} {k : α → Prog E σ ε (α ⊕ β)} {a : α} {s : σ}
    {tr₀ : List (Event E)} (hl : OpsLive h (.loop k a) s tr₀) :
    OpsLive h (.bind (k a) (again k)) s tr₀ :=
  fun tr γ c t hp hne => hl tr γ c t (.loop hp) hne

/-- A program without operations logs nothing. -/
theorem log_of_opFree {h : Handler E σ ε} {x : Prog E σ ε α} {s : σ} {tr : List (Event E)}
    {o : Out σ ε α} (hr : RunL h x s tr o) : x.OpFree → tr = [] := by
  induction hr with
  | act _ => intro _; rfl
  | op _ => intro hf; exact hf.elim
  | bindOk _ _ ih₁ ih₂ => intro hf; rw [ih₁ hf.1, ih₂ (hf.2 _)]; rfl
  | bindErr _ ih => intro hf; exact ih hf.1
  | loop _ ih => intro hf; exact ih ⟨hf _, opFree_again hf⟩

/-- A program without operations reaches none. -/
theorem not_opFree_of_pending {h : Handler E σ ε} {x : Prog E σ ε α} {s t : σ}
    {tr : List (Event E)} {γ : Type} {c : E γ} (hp : Pending h x s tr c t) : ¬ x.OpFree := by
  induction hp with
  | op => exact fun hf => hf
  | bindL _ ih => exact fun hf => ih hf.1
  | bindR _ _ ih => exact fun hf => ih (hf.2 _)
  | loop _ ih => exact fun hf => ih ⟨hf _, opFree_again hf⟩

/-- With at most one operation per run, an operation is reached only before any was
performed. -/
theorem log_of_pending_oneOp {h : Handler E σ ε} {x : Prog E σ ε α} {s t : σ}
    {tr : List (Event E)} {γ : Type} {c : E γ} (hp : Pending h x s tr c t) :
    x.OneOp → tr = [] := by
  induction hp with
  | op => intro _; rfl
  | bindL hx ih =>
    rintro (h1 | h1)
    · exact absurd h1.1 (not_opFree_of_pending hx)
    · exact ih h1.1
  | bindR hx hf ih =>
    rintro (h1 | h1)
    · rw [log_of_opFree hx h1.1, ih (h1.2 _)]; rfl
    · exact absurd (h1.2 _) (not_opFree_of_pending hf)
  | loop hl _ =>
    intro h1
    exact absurd (And.intro (h1 _) (opFree_again h1)) (not_opFree_of_pending hl)

/-- **An action with at most one operation per run needs nothing from the checker**: no
operation comes after another. -/
theorem opsLive_of_oneOp (h : Handler E σ ε) {x : Prog E σ ε α} (hx : x.OneOp) (s : σ) :
    OpsLive h x s [] :=
  fun _ _ _ _ hp hne => absurd (log_of_pending_oneOp hp hx) hne

/-- **An operation reached in a loop is reached in one round of its body**, from some loop
variable and state. So a property of the operations a body reaches from any state holds of
those the loop reaches: the invariant rule for `OpsLive`. -/
theorem pending_loop {h : Handler E σ ε} {P : (γ : Type) → E γ → σ → Prop} :
    ∀ {α : Type} {x : Prog E σ ε α} {s t : σ} {tr : List (Event E)} {γ : Type} {c : E γ},
      Pending h x s tr c t →
      ∀ {δ : Type} (k : δ → Prog E σ ε (δ ⊕ α)) (a : δ),
        (∀ a s tr γ (c : E γ) t, Pending h (k a) s tr c t → P γ c t) →
        (x = .loop k a ∨ x = .bind (k a) (again k)) → P γ c t := by
  intro α x s t tr γ c hp
  induction hp with
  | op =>
    intro δ k a _ heq
    rcases heq with heq | heq <;> cases heq
  | bindL hx _ =>
    intro δ k a hk heq
    rcases heq with heq | heq
    · cases heq
    · cases heq
      exact hk _ _ _ _ _ _ hx
  | @bindR _ _ _ _ _ _ _ _ r _ _ _ _ hf ihf =>
    intro δ k a hk heq
    rcases heq with heq | heq
    · cases heq
    · cases heq
      cases r with
      | inl a' => exact ihf k a' hk (Or.inl rfl)
      | inr b => cases hf
  | loop _ ih =>
    intro δ k a hk heq
    rcases heq with heq | heq
    · cases heq
      exact ih _ _ hk (Or.inr rfl)
    · cases heq

/-! ## The theorem -/

/-- A halting program whose own code has no guard, and whose operations all have an outcome
where they are reached, has a run. -/
theorem runs_of_noGuard {h : Handler E σ ε} {α : Type} {y : Act σ ε α} {s : σ} (hh : y.Halts s) :
    ∀ x : Prog E σ ε α, handle h x = y → x.NoGuard →
      (∀ tr γ (c : E γ) t, Pending h x s tr c t → ∃ o, (h γ c).Run t o) →
      ∃ tr o, RunL h x s tr o := by
  have hact : ∀ {α : Type} {x' : Act σ ε α} {s : σ}, x'.Halts s →
      (Prog.act x' : Prog E σ ε α).NoGuard → ∃ tr o, RunL h (.act x') s tr o := by
    intro α x' s hx hn
    obtain ⟨o, ho⟩ := Act.NoGuard.run hx hn
    exact ⟨[], o, .act ho⟩
  have hop : ∀ {α : Type} {c : E α} {s : σ},
      (∀ tr γ (c' : E γ) t, Pending h (.op c) s tr c' t → ∃ o, (h γ c').Run t o) →
      ∃ tr o, RunL h (.op c) s tr o := by
    intro α c s hl
    obtain ⟨o, ho⟩ := hl _ _ _ _ .op
    exact ⟨_, o, .op ho⟩
  induction hh with
  | step =>
    intro x heq hn hl
    cases x with
    | act x' => simp only [handle] at heq; subst heq; exact hact Act.Halts.step hn
    | op c => exact hop hl
    | bind => simp only [handle] at heq; cases heq
    | loop => simp only [handle] at heq; cases heq
  | bind hx hf ihx ihf =>
    intro x heq hn hl
    cases x with
    | act x' => simp only [handle] at heq; subst heq; exact hact (Act.Halts.bind hx hf) hn
    | op c => exact hop hl
    | bind x₁ f₁ =>
      simp only [handle] at heq
      cases heq
      obtain ⟨tr₁, o₁, h₁⟩ := ihx x₁ rfl hn.1 (fun tr γ c t hp => hl tr γ c t (.bindL hp))
      cases o₁ with
      | err e s' => exact ⟨tr₁, .err e s', .bindErr h₁⟩
      | ok a s' =>
        obtain ⟨tr₂, o₂, h₂⟩ := ihf a s' (run_of_runL h₁) (f₁ a) rfl (hn.2 a)
          (fun tr γ c t hp => hl _ γ c t (.bindR h₁ hp))
        exact ⟨_, o₂, .bindOk h₁ h₂⟩
    | loop => simp only [handle] at heq; cases heq
  | @loop _ _ _ a₀ _ hl' ih =>
    intro x heq hn hl
    cases x with
    | act x' => simp only [handle] at heq; subst heq; exact hact (Act.Halts.loop hl') hn
    | op c => exact hop hl
    | bind => simp only [handle] at heq; cases heq
    | loop k₁ a₁ =>
      simp only [handle] at heq
      cases heq
      obtain ⟨tr, o, h₁⟩ := ih (Prog.bind (k₁ a₀) (again k₁))
        (by simp only [handle]; rw [handle_again]) (And.intro (hn a₀) (noGuard_again hn))
        (fun tr γ c t hp => hl tr γ c t (.loop hp))
      exact ⟨tr, o, .loop h₁⟩

/-- **A prefix of a committed action extends to a finished run: the rest of the action has a
run from where the prefix stands.** The action's own code after the first operation has no
guard (`Committed`, the front end), no later operation blocks where it is reached (`OpsLive`,
the checker), and the action halts. The run may end in a failure. With `PrefixL.resume` it is a
run of the whole action whose log starts with the prefix. -/
theorem committed_completes {h : Handler E σ ε} {x y : Prog E σ ε α} {s t : σ}
    {tr : List (Event E)} (hp : PrefixL h x s tr t y) :
    ∀ {tr₀ : List (Event E)}, x.Committed → OpsLive h x s tr₀ → (handle h x).Halts s →
      ∃ tr' o, RunL h y t tr' o := by
  induction hp with
  | op hc =>
    intro _ _ _ _
    exact ⟨[], _, .act (Act.run_pure.2 rfl)⟩
  | @bindL _ _ x y f s t tr hx ih =>
    intro tr₀ hc hl hh
    have hh' := Act.halts_bind.1 (show (Act.bind (handle h x) fun a => handle h (f a)).Halts s
      from hh)
    rcases hc with hc | hc
    · exact absurd hc.1 (not_opFree_of_prefixL hx)
    · obtain ⟨tr', o, hr⟩ := ih hc.1 hl.bindL hh'.1
      have hr' := hx.resume hr
      cases o with
      | err e s' => exact ⟨tr', .err e s', .bindErr hr⟩
      | ok a s' =>
        obtain ⟨tr₂, o₂, h₂⟩ := runs_of_noGuard (hh'.2 a s' (run_of_runL hr')) (f a) rfl (hc.2 a)
          (fun tr₃ γ c t' hp' => hl _ γ c t' (.bindR hr' hp') (fun he =>
            prefixL_ne_nil hx (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1
              (List.append_eq_nil_iff.1 he).2).1).1))
        exact ⟨tr' ++ tr₂, o₂, .bindOk hr h₂⟩
  | @bindR _ _ x f y s s' t a tr₁ tr₂ hx _ ih =>
    intro tr₀ hc hl hh
    have hh' := Act.halts_bind.1 (show (Act.bind (handle h x) fun a => handle h (f a)).Halts s
      from hh)
    have hcf : (f a).Committed := by
      rcases hc with hc | hc
      · exact hc.2 a
      · exact committed_of_noGuard (hc.2 a)
    exact ih hcf (hl.bindR hx) (hh'.2 a s' (run_of_runL hx))
  | @loop _ _ k a y s t tr hl' ih =>
    intro tr₀ hc hl hh
    rcases hc with hc | hc
    · exact absurd (show OpFree (Prog.bind (k a) (again k)) from ⟨hc a, opFree_again hc⟩)
        (not_opFree_of_prefixL hl')
    · have hh' : (handle h (Prog.bind (k a) (again k))).Halts s := by
        simp only [handle]; rw [handle_again]
        exact Act.halts_loop.1 hh
      exact ih (Or.inr ⟨committed_of_noGuard (hc a), noGuard_again hc⟩) hl.loop hh'

/-- **Commit: every logged prefix extends to a good run, and it is the run that reached the
prefix that goes on.** For a committed action (the front end) whose later operations do not
block where they are reached (the checker), which halts and cannot fail from `s`: the rest `y`
of the action has a good run from the state `t` the prefix stands in, and with it the whole
action has a good run whose log starts with the prefix. The first conjunct is what the model
checker's report denies ("performed an operation and has no successor"); the second alone would
also hold when another run with the same log goes on and this one is stuck (`ab_conclusion`). -/
theorem committed_extends {h : Handler E σ ε} {x y : Prog E σ ε α} {s t : σ}
    {tr : List (Event E)} (hc : x.Committed) (hl : OpsLive h x s [])
    (hh : (handle h x).Halts s)
    (hs : (handle h x).wlp (fun _ _ => True) (fun _ _ => False) s)
    (hp : PrefixL h x s tr t y) :
    ∃ tr' a s', RunL h y t tr' (.ok a s') ∧ RunL h x s (tr ++ tr') (.ok a s') := by
  obtain ⟨tr', o, hr⟩ := committed_completes hp hc hl hh
  have hr' := hp.resume hr
  cases o with
  | ok a s' => exact ⟨tr', a, s', hr, hr'⟩
  | err e s' => exact (hs _ (run_of_runL hr')).elim

/-- **One operation per run: the front end alone.** A committed action with at most one
operation per run (`OneOp`, syntactic) needs nothing from the checker: its prefixes extend when
it halts and cannot fail. This is the case of `pass` and `deliver`. -/
theorem oneOp_extends {h : Handler E σ ε} {x y : Prog E σ ε α} {s t : σ}
    {tr : List (Event E)} (hc : x.Committed) (h1 : x.OneOp) (hh : (handle h x).Halts s)
    (hs : (handle h x).wlp (fun _ _ => True) (fun _ _ => False) s)
    (hp : PrefixL h x s tr t y) :
    ∃ tr' a s', RunL h y t tr' (.ok a s') ∧ RunL h x s (tr ++ tr') (.ok a s') :=
  committed_extends hc (opsLive_of_oneOp h h1 s) hh hs hp

/-- **Every logged prefix of a committed action extends to a line**: the run that reached the
prefix goes on to a step of the handled system whose operations start with the prefix. -/
theorem committed_line {Lab : Type} {h : Handler E σ ε} {acts : Lab → Prog E σ ε α} {l : Lab}
    {y : Prog E σ ε α} {s t : σ} {tr : List (Event E)} (hc : (acts l).Committed)
    (hl : OpsLive h (acts l) s []) (hh : (handle h (acts l)).Halts s)
    (hs : (handle h (acts l)).wlp (fun _ _ => True) (fun _ _ => False) s)
    (hp : PrefixL h (acts l) s tr t y) :
    ∃ tr' a s', RunL h y t tr' (.ok a s') ∧ LStep h acts s (l, tr ++ tr') s' :=
  let ⟨tr', a, s', hy, hr⟩ := committed_extends hc hl hh hs hp
  ⟨tr', a, s', hy, a, hr⟩

/-- The same on the wire: the prefix, as the driver wrote it, starts the operations of a line
the model accepts, and the line may carry the observation of the state the run ends in. -/
theorem committed_wline {Lab W Ob : Type} [DecidableEq W] [DecidableEq Ob] {h : Handler E σ ε}
    (M : Matcher E W) {acts : Lab → Prog E σ ε α} (view : σ → Ob) {l : Lab}
    {y : Prog E σ ε α} {s t : σ} {tr : List (Event E)} (hc : (acts l).Committed)
    (hl : OpsLive h (acts l) s []) (hh : (handle h (acts l)).Halts s)
    (hs : (handle h (acts l)).wlp (fun _ _ => True) (fun _ _ => False) s)
    (hp : PrefixL h (acts l) s tr t y) :
    ∃ tr' a s', RunL h y t tr' (.ok a s') ∧
      WStep h M acts view s ⟨l, tr.map M.enc ++ tr'.map M.enc, some (view s')⟩ s' :=
  let ⟨tr', a, s', hy, hstep⟩ := committed_line hc hl hh hs hp
  ⟨tr', a, s', hy, List.map_append ▸
    (wStep_iff h M acts view s s' l (tr ++ tr') (some (view s'))).2
      ⟨hstep, fun _ hb => Option.some.inj hb⟩⟩

/-! ## What commit buys a driver -/

/-- A handler whose operations always return, with a result or a failure: a call into an
implementation returns. -/
def Total (h : Handler E σ ε) : Prop := ∀ β (c : E β) s, ∃ o, (h β c).Run s o

/-- A total handler discharges the checker's half for every program. -/
theorem opsLive_of_total {h : Handler E σ ε} (ht : Total h) (x : Prog E σ ε α) (s : σ)
    (tr₀ : List (Event E)) : OpsLive h x s tr₀ :=
  fun _ γ c t _ _ => ht γ c t

/-- A total handler is total in any state it is placed in. -/
theorem total_at {ρ : Type} (L : Lens ρ σ) {h : Handler E σ ε} (ht : Total h) :
    Total (Handler.at L h) := fun β c s =>
  let ⟨o, ho⟩ := ht β c (L.get s)
  ⟨_, (Act.run_zoom L (h β c) s _).2 ⟨o, ho, rfl⟩⟩

/-- `Total` is closed under the sum of signatures: two total drivers make one. -/
theorem total_sum {F : Type → Type} {h : Handler E σ ε} {k : Handler F σ ε}
    (ht : Total h) (kt : Total k) : Total (Handler.sum h k) := by
  intro β c s
  cases c with
  | inl c => exact ht β c s
  | inr c => exact kt β c s

variable {σ₁ σ₂ : Type}

/-- **Commit, for a driver (blame).** A driver whose operations always return (`Total`) runs a
committed action that halts. Then the run that performed a prefix goes on to a finished run of
the driver: the rest `y₁` has a run from `t₁`. If that run is good, the model has a run with the
same log from every related state, with a related end. So an operation the driver performed is
never left with no continuation: the action ends in a harness or model failure, or in a run
whose line the model has. The model's handler is asked for the simulation only: no `OpsLive`,
no safety proof. Without `Committed` this fails for a total simulating driver
(`Examples/NetCommit.lean`, `sendGuard_driver`). -/
theorem driver_commit {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) (ht : Total h₁) {x₁ y₁ : Prog E σ₁ ε α} {x₂ : Prog E σ₂ ε α}
    (hps : PSim R x₁ x₂) (hc : x₁.Committed) {s₁ t₁ : σ₁} {s₂ : σ₂} (hR : R s₁ s₂)
    (hhalt : (handle h₁ x₁).Halts s₁) {tr : List (Event E)} (hp : PrefixL h₁ x₁ s₁ tr t₁ y₁) :
    ∃ tr' o₁, RunL h₁ y₁ t₁ tr' o₁ ∧ RunL h₁ x₁ s₁ (tr ++ tr') o₁ ∧
      (o₁.IsOk → ∃ o₂, RunL h₂ x₂ s₂ (tr ++ tr') o₂ ∧ ORel R o₁ o₂) := by
  obtain ⟨tr', o₁, hr⟩ := committed_completes hp hc (opsLive_of_total ht x₁ s₁ []) hhalt
  have hr' := hp.resume hr
  exact ⟨tr', o₁, hr, hr', fun hok => runL_sim hh hr' hok x₂ s₂ hps hR⟩

theorem Steps.snoc.{u, v} {S : Type u} {L : Type v} {r : S → L → S → Prop} {s s₁ s' : S}
    {ls : List L} {l : L} (hs : Steps r s ls s₁) (h₁ : r s₁ l s') : Steps r s (ls ++ [l]) s' := by
  induction hs with
  | refl _ => exact .step h₁ (.refl _)
  | step h _ ih => exact .step h (ih h₁)

section Lines

variable {Lab W Ob : Type} [DecidableEq W] [DecidableEq Ob]

/-- **Commit, on the wire.** In the setting of the driver theorem (`verdict_accepts`): a total
driver that simulates the model has performed the operations `tr` of a committed, halting
action `l`. The run goes on to a finished run of the driver, and if that run is good, the
prefix as written, completed by the rest, is a line of the model, with the driver's
observation, from every related state. -/
theorem driver_commit_line {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) (ht : Total h₁) (M : Matcher E W) {acts₁ : Lab → Prog E σ₁ ε α}
    {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l))
    {view₁ : σ₁ → Ob} {view₂ : σ₂ → Ob} (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view₂ s₂)
    {l : Lab} (hc : (acts₁ l).Committed) {s₁ t₁ : σ₁} {s₂ : σ₂} (hR : R s₁ s₂)
    (hhalt : (handle h₁ (acts₁ l)).Halts s₁) {y₁ : Prog E σ₁ ε α} {tr : List (Event E)}
    (hp : PrefixL h₁ (acts₁ l) s₁ tr t₁ y₁) :
    ∃ tr' o₁, RunL h₁ y₁ t₁ tr' o₁ ∧ (o₁.IsOk → ∃ s₂',
      WStep h₂ M acts₂ view₂ s₂ ⟨l, tr.map M.enc ++ tr'.map M.enc, some (view₁ o₁.state)⟩ s₂' ∧
      R o₁.state s₂') := by
  obtain ⟨tr', o₁, hy, -, hm⟩ := driver_commit hh ht (ha l) hc hR hhalt hp
  refine ⟨tr', o₁, hy, fun hok => ?_⟩
  obtain ⟨o₂, ho₂, he, hR'⟩ := hm hok
  cases o₁ with
  | err _ _ => exact hok.elim
  | ok a s₁' =>
    cases o₂ with
    | err _ _ => cases he
    | ok a₂ s₂' =>
      refine ⟨s₂', ?_, hR'⟩
      rw [← List.map_append]
      exact (wStep_iff h₂ M acts₂ view₂ s₂ s₂' l (tr ++ tr') _).2
        ⟨⟨a₂, ho₂⟩, fun _ hb => (hv _ _ hR').symm.trans (Option.some.inj hb)⟩

/-- **Commit and the validator.** A total simulating driver has written the lines `lines` and
then performed the operations `tr` of a committed, halting action. The run goes on to a
finished run of the driver; if that run is good, the log with the completed line added is not
rejected: whenever the validator answers, it lists an end state related to the driver's. -/
theorem driver_commit_verdict {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) (ht : Total h₁) (M : Matcher E W) {acts₁ : Lab → Prog E σ₁ ε α}
    {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l))
    {view₁ : σ₁ → Ob} {view₂ : σ₂ → Ob} (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view₂ s₂)
    {u₁ s₁ t₁ : σ₁} {u₂ : σ₂} {lines : List (Line Lab W Ob)} (hR : R u₁ u₂)
    (hs : Steps (WStep h₁ M acts₁ view₁) u₁ lines s₁) {l : Lab} (hc : (acts₁ l).Committed)
    (hhalt : (handle h₁ (acts₁ l)).Halts s₁) {y₁ : Prog E σ₁ ε α} {tr : List (Event E)}
    (hp : PrefixL h₁ (acts₁ l) s₁ tr t₁ y₁) :
    ∃ tr' o₁, RunL h₁ y₁ t₁ tr' o₁ ∧ (o₁.IsOk → ∀ (n : Nat) (ends : List σ₂),
      verdict n h₂ M acts₂ view₂ [u₂]
        (lines ++ [⟨l, tr.map M.enc ++ tr'.map M.enc, some (view₁ o₁.state)⟩]) = some ends →
      ∃ s₂' ∈ ends, R o₁.state s₂') := by
  obtain ⟨tr', o₁, hy⟩ := committed_completes hp hc (opsLive_of_total ht _ s₁ []) hhalt
  refine ⟨tr', o₁, hy, fun hok n ends hver => ?_⟩
  cases o₁ with
  | err _ _ => exact hok.elim
  | ok a s₁' =>
    have hw : WStep h₁ M acts₁ view₁ s₁
        ⟨l, tr.map M.enc ++ tr'.map M.enc, some (view₁ s₁')⟩ s₁' := by
      rw [← List.map_append]
      exact (wStep_iff h₁ M acts₁ view₁ s₁ s₁' l (tr ++ tr') _).2
        ⟨⟨a, hp.resume hy⟩, fun _ hb => Option.some.inj hb⟩
    exact verdict_accepts hh M ha hv hR (hs.snoc hw) hver

end Lines

/-! ## The conclusion is about the run: a separating example -/

/-- Two operations with no result. -/
inductive AB : Type → Type where
  | a : AB Unit
  | b : AB Unit

/-- `a` moves `0` to `1` or to `2`, with the same result; `b` is enabled in `1` only. -/
def hAB : Handler AB Nat Unit
  | _, .a => .step fun _ => .list [.ok () 1, .ok () 2]
  | _, .b => .step fun s => .list (if s = 1 then [.ok () 1] else [])

/-- `a`, then `b`. -/
def ab : Prog AB Nat Unit Unit := .bind (.op .a) fun _ => .op .b

/-- A run of `ab` performed `a` and is in state `2`... -/
theorem ab_prefix :
    PrefixL hAB ab 0 [⟨AB.a, ()⟩] 2 (.bind (.act (Act.pure ())) fun _ => .op AB.b) :=
  .bindL (.op (Act.Run.step (by simp [Dom.Mem])))

/-- ...where it is stranded: the rest of `ab` has no run from `2`... -/
theorem ab_stranded (tr' : List (Event AB)) (o : Out Nat Unit Unit) :
    ¬ RunL hAB (.bind (.act (Act.pure ())) fun _ => .op AB.b) 2 tr' o := by
  intro hr
  have h := run_of_runL hr
  simp [handle, hAB, Act.run_bind, Act.run_pure, Act.run_step, Dom.Mem] at h

/-- ...and yet another run of `ab` with the same first event ends well. A conclusion about the
log alone holds of this prefix; the conclusion of `committed_extends` does not. -/
theorem ab_conclusion : ∃ tr' a s', RunL hAB ab 0 ([⟨AB.a, ()⟩] ++ tr') (.ok a s') :=
  ⟨[⟨AB.b, ()⟩], (), 1,
    RunL.bindOk (tr₁ := [⟨AB.a, ()⟩]) (tr₂ := [⟨AB.b, ()⟩])
      (RunL.op (o := .ok () 1) (Act.Run.step (by simp [Dom.Mem])))
      (RunL.op (o := .ok () 1) (Act.Run.step (by simp [Dom.Mem])))⟩

/-- The checker's half fails for `ab`, as it must: `b` is reached in `2` after `a`. -/
theorem ab_not_opsLive : ¬ OpsLive hAB ab 0 [] := fun hl => by
  obtain ⟨o, ho⟩ := hl [⟨AB.a, ()⟩] _ AB.b 2
    (.bindR (tr₁ := [⟨AB.a, ()⟩]) (RunL.op (o := .ok () 2) (Act.Run.step (by simp [Dom.Mem]))) .op)
    (by simp)
  simp [hAB, Act.run_step, Dom.Mem] at ho

end Prog

end Composed
