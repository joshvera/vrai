/-!
# The step layer: actions as programs, and their readings

An action is a program in `Act σ ε α` over a state `σ`, errors `ε` and a result `α`. It has
three constructors: an atomic `step`, sequencing `bind`, and the loop `loop` (Kleisli
iteration: the body returns `.inl a` to go round again from `a`, or `.inr b` to finish with
`b`). An atomic step maps the state to a set of outcomes, given as a list or as a predicate
(`Dom`); `pure`, `get`, `set`, `fail`, `pick` and `assume` are atomic steps.

A run of an action ends in one of two outcomes, `ok a s'` or `err e s'`, and the two inductive
predicates below are the whole semantics:

* `Run x s o`: some finite run of `x` from `s` ends in `o`;
* `Halts x s`: the inductive termination predicate, read as "every run of `x` from `s` is
  finite". `Diverges` is its negation; infinite runs are not defined.

A choice with no candidate (a disabled guard, the miracle) has no outcome and needs no rule.
So the three ways not to return are kept apart: an error is an outcome, an empty choice has
none and halts, divergence has none and does not halt.

The readings are defined from the two predicates, so they agree by definition, and the
theorems say that they can be computed from the syntax:

* `wlp x Q E s`: every outcome satisfies the postcondition (partial correctness);
* `wpD D x Q E s := (D ∨ Halts x s) ∧ wlp x Q E s`: the same, and a run that diverges needs
  `D`. `wpD True` is `wlp`, and `wp := wpD False` is total correctness (Nelson's pairing,
  `wp_iff`), so the rules of both are proved once, for any `D`;
* `wpA x Q E s`: some outcome satisfies the postcondition (enabledness, transitions).

`eval n x s` is not read from the two predicates. It is defined on the syntax: the outcomes
found with loop fuel `n`, as a list in which `none` marks a search that gave up (a loop out
of fuel, or a choice over a predicate). `eval_lists` relates it to `Run` and `Halts`. Fuel
occurs nowhere else: `wlp_loop_inv` and `wpD_loop_var` are the loop rules. Both are sound
and neither is claimed complete; `Velvet.loop_var_incomplete` is a terminating loop that
`wpD_loop_var` cannot prove, because its measure is in `Nat`.

The `Monad` instance is syntax: `pure a >>= f` and `f a` are different programs with the
same runs. The monad laws hold up to runs and halting: `Composed.Lawful` quotients `Act` by
that equivalence into `Sem`, a `LawfulMonad` with a `Std.Do.WPMonad` instance.

| | `wlp` | `wp` | `wpA` |
|---|---|---|---|
| `fail e` | `E e` | `E e` | `E e` |
| empty choice | true | true | false |
| divergence | true | false | false |
-/

namespace Composed

/-- A set of candidates: a list, which `eval` can enumerate, or any predicate, which it
cannot. -/
inductive Dom (τ : Type) where
  | list (xs : List τ) : Dom τ
  | pred (p : τ → Prop) : Dom τ

namespace Dom

variable {τ : Type}

/-- `x` is a candidate. -/
def Mem : Dom τ → τ → Prop
  | .list xs, x => x ∈ xs
  | .pred p, x => p x

@[simp] theorem mem_list {xs : List τ} {x : τ} : (Dom.list xs).Mem x ↔ x ∈ xs := Iff.rfl
@[simp] theorem mem_pred {p : τ → Prop} {x : τ} : (Dom.pred p).Mem x ↔ p x := Iff.rfl

/-- The candidates as a list; `none` says that they cannot be enumerated. -/
def enum : Dom τ → List (Option τ)
  | .list xs => xs.map some
  | .pred _ => [none]

theorem mem_of_enum {d : Dom τ} {x : τ} (h : some x ∈ d.enum) : d.Mem x := by
  cases d with
  | list xs =>
    have h1 : some x ∈ xs.map some := h
    obtain ⟨y, hy, he⟩ := List.mem_map.1 h1
    cases he
    exact hy
  | pred p =>
    have h1 : some x ∈ [(none : Option τ)] := h
    have h2 := List.mem_singleton.1 h1
    cases h2

theorem enum_of_mem {d : Dom τ} {x : τ} (hn : none ∉ d.enum) (h : d.Mem x) :
    some x ∈ d.enum := by
  cases d with
  | list xs =>
    have h1 : x ∈ xs := h
    have h2 : some x ∈ xs.map some := List.mem_map.2 ⟨x, h1, rfl⟩
    exact h2
  | pred p =>
    have hn' : ¬ (none : Option τ) ∈ [(none : Option τ)] := hn
    exact False.elim (hn' (List.mem_singleton.2 rfl))

end Dom

/-- The outcome of one finite run: a result and final state, or an error and the state it was
raised in. -/
inductive Out (σ ε α : Type) where
  | ok (a : α) (s : σ) : Out σ ε α
  | err (e : ε) (s : σ) : Out σ ε α

/-- A postcondition `Q` for results and `E` for errors, read on an outcome. -/
def Out.post {σ ε α : Type} (Q : α → σ → Prop) (E : ε → σ → Prop) : Out σ ε α → Prop
  | .ok a s => Q a s
  | .err e s => E e s

/-- A step program over state `σ`, errors `ε` and result `α`. The result type is an index: a
loop body returns `α ⊕ β`, whatever the loop returns. -/
inductive Act (σ ε : Type) : Type → Type 1 where
  /-- An atomic step: from `s`, any outcome in `f s`. With none, there is no run. -/
  | step {α : Type} (f : σ → Dom (Out σ ε α)) : Act σ ε α
  /-- Run `x`, then `f` on its result. An error of `x` ends the run. -/
  | bind {α β : Type} (x : Act σ ε α) (f : α → Act σ ε β) : Act σ ε β
  /-- Run `k a`; on `.inl a'` go round again from `a'`, on `.inr b` return `b`. -/
  | loop {α β : Type} (k : α → Act σ ε (α ⊕ β)) (a : α) : Act σ ε β

namespace Act

variable {σ ε α β γ : Type}

/-- A deterministic atomic step. -/
def det (g : σ → Out σ ε α) : Act σ ε α := .step fun s => .list [g s]
/-- Return `a`. -/
protected def pure (a : α) : Act σ ε α := det fun s => .ok a s
/-- Read the state. -/
protected def get : Act σ ε σ := det fun s => .ok s s
/-- Replace the state. -/
protected def set (s : σ) : Act σ ε Unit := det fun _ => .ok () s
/-- Apply `f` to the state. -/
protected def modify (f : σ → σ) : Act σ ε Unit := det fun s => .ok () (f s)
/-- Fail with error `e`, in the current state. -/
def fail (e : ε) : Act σ ε α := det fun s => .err e s
/-- Choose any candidate of `d`: an element of a list, or a value that satisfies a predicate
(Velvet's `pickSuchThat`). With no candidate there is no run. -/
def pick (d : Dom α) : Act σ ε α := .step fun s =>
  match d with
  | .list xs => .list (xs.map fun x => .ok x s)
  | .pred p => .pred fun o => ∃ x, p x ∧ o = .ok x s
/-- Continue only if `c` holds: a guard. -/
def assume (c : Prop) [Decidable c] : Act σ ε Unit := pick (.list (if c then [()] else []))
/-- The loop that never ends: `while true do skip`. -/
def diverge : Act σ ε α := .loop (fun _ : Unit => Act.pure (Sum.inl ())) ()

instance : Monad (Act σ ε) where
  pure a := Act.pure a
  bind x f := Act.bind x f

@[simp] theorem bind_eq (x : Act σ ε α) (f : α → Act σ ε β) : (x >>= f) = Act.bind x f := rfl
@[simp] theorem pure_eq (a : α) : (Pure.pure a : Act σ ε α) = Act.pure a := rfl

/-- What follows one round of a loop: another round, or the result. -/
def again (k : α → Act σ ε (α ⊕ β)) : α ⊕ β → Act σ ε β
  | .inl a => .loop k a
  | .inr b => Act.pure b

/-- The postcondition of a loop body: `I` to go round again, `Q` to finish. -/
def sumPost (I : α → σ → Prop) (Q : β → σ → Prop) : α ⊕ β → σ → Prop
  | .inl a, s => I a s
  | .inr b, s => Q b s

/-! ## The semantics -/

/-- `Run x s o`: some finite run of `x` from `s` ends in `o`. A loop is its unfolding. -/
inductive Run {σ ε : Type} : {α : Type} → Act σ ε α → σ → Out σ ε α → Prop where
  | step {α : Type} {f : σ → Dom (Out σ ε α)} {s : σ} {o : Out σ ε α} (h : (f s).Mem o) :
      Run (Act.step f) s o
  | bindOk {α β : Type} {x : Act σ ε α} {f : α → Act σ ε β} {s s' : σ} {a : α}
      {o : Out σ ε β} (hx : Run x s (Out.ok a s')) (hf : Run (f a) s' o) :
      Run (Act.bind x f) s o
  | bindErr {α β : Type} {x : Act σ ε α} {f : α → Act σ ε β} {s s' : σ} {e : ε}
      (hx : Run x s (Out.err e s')) : Run (Act.bind x f) s (Out.err e s')
  | loop {α β : Type} {k : α → Act σ ε (α ⊕ β)} {a : α} {s : σ} {o : Out σ ε β}
      (h : Run (Act.bind (k a) (again k)) s o) : Run (Act.loop k a) s o

/-- `Halts x s`: every run of `x` from `s` is finite. A run may still end in an error or stop
at an empty choice. With a choice over an infinite type this is not "some fuel suffices". -/
inductive Halts {σ ε : Type} : {α : Type} → Act σ ε α → σ → Prop where
  | step {α : Type} {f : σ → Dom (Out σ ε α)} {s : σ} : Halts (Act.step f) s
  | bind {α β : Type} {x : Act σ ε α} {f : α → Act σ ε β} {s : σ} (hx : Halts x s)
      (hf : ∀ a s', Run x s (Out.ok a s') → Halts (f a) s') : Halts (Act.bind x f) s
  | loop {α β : Type} {k : α → Act σ ε (α ⊕ β)} {a : α} {s : σ}
      (h : Halts (Act.bind (k a) (again k)) s) : Halts (Act.loop k a) s

/-- `x` does not halt from `s`. This is the definition of divergence: "some run is infinite"
is its reading, and no infinite run is defined to state it against. -/
def Diverges (x : Act σ ε α) (s : σ) : Prop := ¬ x.Halts s

/-- Demonic weakest liberal precondition: every outcome satisfies the postcondition. An empty
choice and divergence impose nothing. -/
def wlp (x : Act σ ε α) (Q : α → σ → Prop) (E : ε → σ → Prop) (s : σ) : Prop :=
  ∀ o, x.Run s o → o.post Q E

/-- Demonic weakest precondition with a postcondition `D` for divergence: `D` holds or `x`
halts, and every outcome satisfies the postcondition. Classically the first conjunct is
`Diverges x s → D` (`wpD_iff`). Loom's partial and total algebras of `DivM` and Velvet's
`div_pre` are this parameter. -/
def wpD (D : Prop) (x : Act σ ε α) (Q : α → σ → Prop) (E : ε → σ → Prop) (s : σ) : Prop :=
  (D ∨ x.Halts s) ∧ x.wlp Q E s

/-- Demonic weakest precondition, total correctness: `x` halts and every outcome satisfies
the postcondition (`wp_iff`). -/
abbrev wp (x : Act σ ε α) (Q : α → σ → Prop) (E : ε → σ → Prop) (s : σ) : Prop :=
  x.wpD False Q E s

/-- Angelic weakest precondition: some outcome satisfies the postcondition. -/
def wpA (x : Act σ ε α) (Q : α → σ → Prop) (E : ε → σ → Prop) (s : σ) : Prop :=
  ∃ o, x.Run s o ∧ o.post Q E

/-- A Hoare triple `{P} x {Q | E}`, partial correctness. With `E = fun _ _ => False` it also
says that `x` cannot fail from `P`. -/
def Triple (P : σ → Prop) (x : Act σ ε α) (Q : α → σ → Prop) (E : ε → σ → Prop) : Prop :=
  ∀ s, P s → x.wlp Q E s

/-! ## Runs -/

theorem run_step {f : σ → Dom (Out σ ε α)} {s : σ} {o : Out σ ε α} :
    (Act.step f).Run s o ↔ (f s).Mem o := by
  constructor
  · intro h
    cases h with
    | step h => exact h
  · intro h
    exact Run.step h

/-- Runs of a sequence: a run of `x` that ends well, then a run of `f`; or a run of `x` that
fails. -/
theorem run_bind {x : Act σ ε α} {f : α → Act σ ε β} {s : σ} {o : Out σ ε β} :
    (Act.bind x f).Run s o ↔
      (∃ a s', x.Run s (.ok a s') ∧ (f a).Run s' o) ∨
      (∃ e s', x.Run s (.err e s') ∧ o = .err e s') := by
  constructor
  · intro h
    cases h with
    | bindOk hx hf => exact Or.inl ⟨_, _, hx, hf⟩
    | bindErr hx => exact Or.inr ⟨_, _, hx, rfl⟩
  · intro h
    rcases h with ⟨a, s', hx, hf⟩ | ⟨e, s', hx, ho⟩
    · exact Run.bindOk hx hf
    · subst ho
      exact Run.bindErr hx

/-- A loop is its unfolding (interaction trees' `unfold_iter`). -/
theorem run_loop {k : α → Act σ ε (α ⊕ β)} {a : α} {s : σ} {o : Out σ ε β} :
    (Act.loop k a).Run s o ↔ (Act.bind (k a) (again k)).Run s o := by
  constructor
  · intro h
    cases h with
    | loop h => exact h
  · intro h
    exact Run.loop h

theorem run_det {g : σ → Out σ ε α} {s : σ} {o : Out σ ε α} :
    (det g).Run s o ↔ o = g s := by
  constructor
  · intro h
    have h1 : o ∈ [g s] := run_step.1 h
    exact List.mem_singleton.1 h1
  · intro h
    have h1 : o ∈ [g s] := List.mem_singleton.2 h
    refine Run.step ?_
    exact h1

theorem run_pure {a : α} {s : σ} {o : Out σ ε α} :
    (Act.pure a : Act σ ε α).Run s o ↔ o = .ok a s := run_det

theorem run_get {s : σ} {o : Out σ ε σ} : (Act.get : Act σ ε σ).Run s o ↔ o = .ok s s :=
  run_det

theorem run_set {s s' : σ} {o : Out σ ε Unit} :
    (Act.set s' : Act σ ε Unit).Run s o ↔ o = .ok () s' := run_det

theorem run_fail {e : ε} {s : σ} {o : Out σ ε α} :
    (Act.fail e : Act σ ε α).Run s o ↔ o = .err e s := run_det

theorem run_pick {d : Dom α} {s : σ} {o : Out σ ε α} :
    (Act.pick d : Act σ ε α).Run s o ↔ ∃ x, d.Mem x ∧ o = .ok x s := by
  cases d with
  | list xs =>
    constructor
    · intro h
      have h1 : o ∈ xs.map (fun x => (Out.ok x s : Out σ ε α)) := run_step.1 h
      obtain ⟨x, hx, hxo⟩ := List.mem_map.1 h1
      exact ⟨x, hx, hxo.symm⟩
    · intro h
      obtain ⟨x, hx, hxo⟩ := h
      have hx' : x ∈ xs := hx
      have h1 : o ∈ xs.map (fun x => (Out.ok x s : Out σ ε α)) :=
        List.mem_map.2 ⟨x, hx', hxo.symm⟩
      refine Run.step ?_
      exact h1
  | pred p =>
    constructor
    · intro h
      have h1 : ∃ x, p x ∧ o = Out.ok x s := run_step.1 h
      exact h1
    · intro h
      have h1 : ∃ x, p x ∧ o = Out.ok x s := h
      refine Run.step ?_
      exact h1

theorem run_assume {c : Prop} [Decidable c] {s : σ} {o : Out σ ε Unit} :
    (Act.assume c : Act σ ε Unit).Run s o ↔ c ∧ o = .ok () s := by
  constructor
  · intro h
    obtain ⟨x, hx, ho⟩ := run_pick.1 h
    have hx' : x ∈ (if c then [()] else []) := hx
    by_cases hc : c
    · exact ⟨hc, ho⟩
    · rw [ite_cond_eq_false _ _ (eq_false hc)] at hx'
      cases hx'
  · intro h
    obtain ⟨hc, ho⟩ := h
    have hx : () ∈ (if c then [()] else []) := by
      rw [ite_cond_eq_true _ _ (eq_true hc)]
      exact List.mem_singleton.2 rfl
    exact run_pick.2 ⟨(), hx, ho⟩

/-- A read, then the rest. -/
theorem run_get_bind {f : σ → Act σ ε β} {s : σ} {o : Out σ ε β} :
    (Act.bind Act.get f).Run s o ↔ (f s).Run s o := by
  constructor
  · intro h
    rcases run_bind.1 h with ⟨a, s', hx, hf⟩ | ⟨e, s', hx, _⟩
    · have h1 := run_get.1 hx
      cases h1
      exact hf
    · have h1 := run_get.1 hx
      cases h1
  · intro h
    exact Run.bindOk (run_get.2 rfl) h

/-- A choice, then the rest. -/
theorem run_pick_bind {d : Dom α} {f : α → Act σ ε β} {s : σ} {o : Out σ ε β} :
    (Act.bind (Act.pick d) f).Run s o ↔ ∃ x, d.Mem x ∧ (f x).Run s o := by
  constructor
  · intro h
    rcases run_bind.1 h with ⟨a, s', hx, hf⟩ | ⟨e, s', hx, _⟩
    · obtain ⟨x, hx1, hx2⟩ := run_pick.1 hx
      cases hx2
      exact ⟨_, hx1, hf⟩
    · obtain ⟨x, _, hx2⟩ := run_pick.1 hx
      cases hx2
  · intro h
    obtain ⟨x, hx, hf⟩ := h
    exact Run.bindOk (run_pick.2 ⟨x, hx, rfl⟩) hf

/-! ## Halting -/

theorem halts_bind {x : Act σ ε α} {f : α → Act σ ε β} {s : σ} :
    (Act.bind x f).Halts s ↔ x.Halts s ∧ ∀ a s', x.Run s (.ok a s') → (f a).Halts s' := by
  constructor
  · intro h
    cases h with
    | bind hx hf => exact ⟨hx, hf⟩
  · intro h
    exact Halts.bind h.1 h.2

theorem halts_loop {k : α → Act σ ε (α ⊕ β)} {a : α} {s : σ} :
    (Act.loop k a).Halts s ↔ (Act.bind (k a) (again k)).Halts s := by
  constructor
  · intro h
    cases h with
    | loop h => exact h
  · intro h
    exact Halts.loop h

private theorem not_halts_aux : ∀ {α : Type} {x : Act σ ε α} {s : σ}, x.Halts s →
    ∀ {γ : Type} (k : γ → Act σ ε (γ ⊕ α)) (R : γ → σ → Prop),
      (∀ a s, R a s → ∃ a' s', (k a).Run s (.ok (.inl a') s') ∧ R a' s') →
      ∀ a, R a s → (x = Act.loop k a ∨ x = Act.bind (k a) (again k)) → False := by
  intro α x s h
  induction h with
  | step =>
    intro γ k R _ a _ heq
    rcases heq with heq | heq
    · cases heq
    · cases heq
  | bind hx hf ihx ihf =>
    intro γ k R hR a ha heq
    rcases heq with heq | heq
    · cases heq
    · cases heq
      obtain ⟨a', s', hr, ha'⟩ := hR _ _ ha
      exact ihf (Sum.inl a') s' hr _ R hR a' ha' (Or.inl rfl)
  | loop h ih =>
    intro γ k R hR a ha heq
    rcases heq with heq | heq
    · cases heq
      exact ih _ R hR _ ha (Or.inr rfl)
    · cases heq

/-- **Divergence rule.** A loop diverges from a recurrent set: a set `R` from which the body
can always go round again into `R`. -/
theorem diverges_loop {k : α → Act σ ε (α ⊕ β)} {R : α → σ → Prop}
    (hR : ∀ a s, R a s → ∃ a' s', (k a).Run s (.ok (.inl a') s') ∧ R a' s')
    {a : α} {s : σ} (ha : R a s) : (Act.loop k a).Diverges s :=
  fun h => not_halts_aux h k R hR a ha (Or.inl rfl)

theorem diverges_diverge {s : σ} : (Act.diverge : Act σ ε α).Diverges s :=
  diverges_loop (k := fun _ : Unit => (Act.pure (Sum.inl ()) : Act σ ε (Unit ⊕ α)))
    (R := fun _ _ => True) (fun _ s _ => ⟨(), s, run_pure.2 rfl, True.intro⟩) True.intro

/-! ## Weakest preconditions -/

section wlp
variable {Q : β → σ → Prop} {E : ε → σ → Prop} {s : σ}

theorem wlp_mono {x : Act σ ε β} {Q Q' : β → σ → Prop} {E E' : ε → σ → Prop}
    (hQ : ∀ b t, Q b t → Q' b t) (hE : ∀ e t, E e t → E' e t) :
    x.wlp Q E s → x.wlp Q' E' s := by
  intro h o ho
  have h1 := h o ho
  cases o with
  | ok b t => exact hQ b t h1
  | err e t => exact hE e t h1

theorem wlp_det {g : σ → Out σ ε β} : (det g).wlp Q E s ↔ (g s).post Q E := by
  constructor
  · intro h
    exact h _ (run_det.2 rfl)
  · intro h o ho
    have ho' := run_det.1 ho
    subst ho'
    exact h

@[simp] theorem wlp_pure {b : β} : (Act.pure b : Act σ ε β).wlp Q E s ↔ Q b s := wlp_det

@[simp] theorem wlp_get {Q : σ → σ → Prop} : (Act.get : Act σ ε σ).wlp Q E s ↔ Q s s :=
  wlp_det

@[simp] theorem wlp_set {s' : σ} {Q : Unit → σ → Prop} :
    (Act.set s' : Act σ ε Unit).wlp Q E s ↔ Q () s' := wlp_det

@[simp] theorem wlp_modify {f : σ → σ} {Q : Unit → σ → Prop} :
    (Act.modify f : Act σ ε Unit).wlp Q E s ↔ Q () (f s) := wlp_det

@[simp] theorem wlp_fail {e : ε} : (Act.fail e : Act σ ε β).wlp Q E s ↔ E e s := wlp_det

@[simp] theorem wlp_pick {d : Dom β} :
    (Act.pick d : Act σ ε β).wlp Q E s ↔ ∀ x, d.Mem x → Q x s := by
  constructor
  · intro h x hx
    exact h _ (run_pick.2 ⟨x, hx, rfl⟩)
  · intro h o ho
    obtain ⟨x, hx, hxo⟩ := run_pick.1 ho
    subst hxo
    exact h x hx

@[simp] theorem wlp_assume {c : Prop} [Decidable c] {Q : Unit → σ → Prop} :
    (Act.assume c : Act σ ε Unit).wlp Q E s ↔ (c → Q () s) := by
  constructor
  · intro h hc
    exact h _ (run_assume.2 ⟨hc, rfl⟩)
  · intro h o ho
    obtain ⟨hc, ho'⟩ := run_assume.1 ho
    subst ho'
    exact h hc

@[simp] theorem wlp_bind {x : Act σ ε α} {f : α → Act σ ε β} :
    (Act.bind x f).wlp Q E s ↔ x.wlp (fun a s' => (f a).wlp Q E s') E s := by
  constructor
  · intro h o hx
    cases o with
    | ok a s' =>
      intro o' hf
      exact h o' (Run.bindOk hx hf)
    | err e s' => exact h _ (Run.bindErr hx)
  · intro h o hr
    rcases run_bind.1 hr with ⟨a, s', hx, hf⟩ | ⟨e, s', hx, ho⟩
    · exact h _ hx o hf
    · subst ho
      exact h _ hx

end wlp

private theorem loop_inv_aux : ∀ {α : Type} {x : Act σ ε α} {s : σ} {o : Out σ ε α},
    x.Run s o →
    ∀ {γ : Type} (k : γ → Act σ ε (γ ⊕ α)) (I : γ → σ → Prop) (Q : α → σ → Prop)
      (E : ε → σ → Prop),
      (∀ a s, I a s → (k a).wlp (sumPost I Q) E s) →
      ∀ a, I a s → (x = Act.loop k a ∨ x = Act.bind (k a) (again k)) → o.post Q E := by
  intro α x s o h
  induction h with
  | step h =>
    intro γ k I Q E _ a _ heq
    rcases heq with heq | heq
    · cases heq
    · cases heq
  | @bindOk _ _ _ _ _ s' r _ hx hf ihx ihf =>
    intro γ k I Q E hI a ha heq
    rcases heq with heq | heq
    · cases heq
    · cases heq
      have h1 : sumPost I Q r s' := hI _ _ ha _ hx
      cases r with
      | inl a' => exact ihf _ I Q E hI a' h1 (Or.inl rfl)
      | inr b =>
        have hf' : (Act.pure b : Act σ ε _).Run s' _ := hf
        have ho := run_pure.1 hf'
        subst ho
        exact h1
  | bindErr hx ihx =>
    intro γ k I Q E hI a ha heq
    rcases heq with heq | heq
    · cases heq
    · cases heq
      exact hI _ _ ha _ hx
  | loop h ih =>
    intro γ k I Q E hI a ha heq
    rcases heq with heq | heq
    · cases heq
      exact ih _ I Q E hI _ ha (Or.inr rfl)
    · cases heq

/-- **Loop invariant rule** (partial correctness): the body keeps `I` when it goes round again
and gives `Q` when it finishes. No measure and no fuel. -/
theorem wlp_loop_inv {k : α → Act σ ε (α ⊕ β)} {I : α → σ → Prop} {Q : β → σ → Prop}
    {E : ε → σ → Prop} (hI : ∀ a s, I a s → (k a).wlp (sumPost I Q) E s)
    {a : α} {s : σ} (ha : I a s) : (Act.loop k a).wlp Q E s :=
  fun _ ho => loop_inv_aux ho k I Q E hI a ha (Or.inl rfl)

/-- The loop that never ends has no outcome. -/
theorem not_run_diverge {s : σ} {o : Out σ ε α} : ¬ (Act.diverge : Act σ ε α).Run s o := by
  intro h
  have hw : (Act.diverge : Act σ ε α).wlp (fun _ _ => False) (fun _ _ => False) s :=
    wlp_loop_inv (k := fun _ : Unit => (Act.pure (Sum.inl ()) : Act σ ε (Unit ⊕ α)))
      (I := fun _ _ => True) (Q := fun _ _ => False) (E := fun _ _ => False)
      (fun _ _ _ => wlp_pure.2 True.intro) True.intro
  have hp := hw o h
  cases o with
  | ok a t => exact hp
  | err e t => exact hp

section wpD
variable {D : Prop} {Q : β → σ → Prop} {E : ε → σ → Prop} {s : σ}

theorem wpD_true {x : Act σ ε β} : x.wpD True Q E s ↔ x.wlp Q E s :=
  ⟨fun h => h.2, fun h => ⟨Or.inl True.intro, h⟩⟩

/-- Total correctness is termination paired with `wlp`. -/
theorem wp_iff {x : Act σ ε β} : x.wp Q E s ↔ x.Halts s ∧ x.wlp Q E s :=
  ⟨fun h => ⟨h.1.elim (fun hf => False.elim hf) (fun hh => hh), h.2⟩,
   fun h => ⟨Or.inr h.1, h.2⟩⟩

theorem wp_halts {x : Act σ ε β} (h : x.wp Q E s) : x.Halts s := (wp_iff.1 h).1

/-- The first conjunct, classically: a run that diverges needs `D`. -/
theorem wpD_iff {x : Act σ ε β} :
    x.wpD D Q E s ↔ (x.Diverges s → D) ∧ x.wlp Q E s := by
  constructor
  · intro h
    refine ⟨fun hd => ?_, h.2⟩
    rcases h.1 with hD | hh
    · exact hD
    · exact False.elim (hd hh)
  · intro h
    refine ⟨?_, h.2⟩
    by_cases hh : x.Halts s
    · exact Or.inr hh
    · exact Or.inl (h.1 hh)

theorem wpD_mono {x : Act σ ε β} {Q Q' : β → σ → Prop} {E E' : ε → σ → Prop}
    (hQ : ∀ b t, Q b t → Q' b t) (hE : ∀ e t, E e t → E' e t) (h : x.wpD D Q E s) :
    x.wpD D Q' E' s :=
  ⟨h.1, wlp_mono hQ hE h.2⟩

/-- A deterministic step halts, so `D` plays no part; likewise `wpD_pure` and `wpD_pick`. -/
theorem wpD_det {g : σ → Out σ ε β} : (det g).wpD D Q E s ↔ (g s).post Q E :=
  ⟨fun h => wlp_det.1 h.2, fun h => ⟨Or.inr Halts.step, wlp_det.2 h⟩⟩

theorem wpD_pure {b : β} : (Act.pure b : Act σ ε β).wpD D Q E s ↔ Q b s := wpD_det

theorem wpD_pick {d : Dom β} :
    (Act.pick d : Act σ ε β).wpD D Q E s ↔ ∀ x, d.Mem x → Q x s :=
  ⟨fun h => wlp_pick.1 h.2, fun h => ⟨Or.inr Halts.step, wlp_pick.2 h⟩⟩

theorem wpD_bind {x : Act σ ε α} {f : α → Act σ ε β} :
    (Act.bind x f).wpD D Q E s ↔ x.wpD D (fun a s' => (f a).wpD D Q E s') E s := by
  constructor
  · intro h
    obtain ⟨hh, hw⟩ := h
    refine ⟨hh.imp_right fun hb => (halts_bind.1 hb).1, fun o ho => ?_⟩
    cases o with
    | ok a s' =>
      have h1 : (f a).wpD D Q E s' :=
        ⟨hh.imp_right fun hb => (halts_bind.1 hb).2 a s' ho,
          fun o' ho' => hw o' (Run.bindOk ho ho')⟩
      exact h1
    | err e s' => exact hw _ (Run.bindErr ho)
  · intro h
    obtain ⟨hx, hw⟩ := h
    have hf : ∀ a s', x.Run s (.ok a s') → (f a).wpD D Q E s' := fun a s' ho => hw _ ho
    refine ⟨?_, fun o hr => ?_⟩
    · by_cases hD : D
      · exact Or.inl hD
      · exact Or.inr (Halts.bind (hx.resolve_left hD)
          (fun a s' ho => (hf a s' ho).1.resolve_left hD))
    · rcases run_bind.1 hr with ⟨a, s', ho, hfo⟩ | ⟨e, s', ho, heq⟩
      · exact (hf a s' ho).2 o hfo
      · subst heq
        exact hw _ ho

/-- The fixpoint equation of a loop. -/
theorem wpD_loop {k : α → Act σ ε (α ⊕ β)} {a : α} :
    (Act.loop k a).wpD D Q E s ↔
      (k a).wpD D (sumPost (fun a' s' => (Act.loop k a').wpD D Q E s') Q) E s := by
  have hpt : ∀ r t, (again k r).wpD D Q E t ↔
      sumPost (fun a' s' => (Act.loop k a').wpD D Q E s') Q r t := by
    intro r t
    cases r with
    | inl a' => exact Iff.rfl
    | inr b => exact wpD_pure
  constructor
  · intro h
    have h1 : (Act.bind (k a) (again k)).wpD D Q E s :=
      ⟨h.1.imp_right fun hh => halts_loop.1 hh, fun o ho => h.2 o (Run.loop ho)⟩
    exact wpD_mono (fun r t => (hpt r t).1) (fun _ _ he => he) (wpD_bind.1 h1)
  · intro h
    have h1 : (Act.bind (k a) (again k)).wpD D Q E s :=
      wpD_bind.2 (wpD_mono (fun r t => (hpt r t).2) (fun _ _ he => he) h)
    exact ⟨h1.1.imp_right fun hh => Halts.loop hh, fun o ho => h1.2 o (run_loop.1 ho)⟩

/-- **Loop variant rule**: the invariant rule, and a measure in `Nat` on the loop variable
and the state that decreases each time the body goes round again. At `D = False` this is
total correctness. The rule is sound; with a measure in `Nat` it does not prove every
terminating loop (`Velvet.loop_var_incomplete`). -/
theorem wpD_loop_var {k : α → Act σ ε (α ⊕ β)} {I : α → σ → Prop} {m : α → σ → Nat}
    (hI : ∀ a s, I a s →
      (k a).wpD D (sumPost (fun a' s' => I a' s' ∧ m a' s' < m a s) Q) E s)
    {a : α} (ha : I a s) : (Act.loop k a).wpD D Q E s := by
  have hstep : ∀ a s, I a s → (k a).wlp (sumPost I Q) E s := by
    intro a s ha
    have h1 := hI a s ha
    refine wlp_mono ?_ (fun _ _ he => he) h1.2
    intro r t hr
    cases r with
    | inl a' =>
      have hr' : I a' t ∧ m a' t < m a s := hr
      exact hr'.1
    | inr b => exact hr
  refine ⟨?_, wlp_loop_inv hstep ha⟩
  by_cases hD : D
  · exact Or.inl hD
  · have key : ∀ n a s, m a s < n → I a s → (Act.loop k a).Halts s := by
      intro n
      induction n with
      | zero =>
        intro a s hlt _
        exact absurd hlt (Nat.not_lt_zero _)
      | succ n ih =>
        intro a s hlt ha
        have h1 := hI a s ha
        refine Halts.loop (Halts.bind (h1.1.resolve_left hD) ?_)
        intro r s' hr
        have hp : sumPost (fun a' s' => I a' s' ∧ m a' s' < m a s) Q r s' := h1.2 _ hr
        cases r with
        | inl a' =>
          have hp' : I a' s' ∧ m a' s' < m a s := hp
          have hlt' : m a' s' < n := Nat.lt_of_lt_of_le hp'.2 (Nat.le_of_lt_succ hlt)
          exact ih a' s' hlt' hp'.1
        | inr b => exact Halts.step
    exact Or.inr (key (m a s + 1) a s (Nat.lt_succ_self _) ha)

end wpD

section wpA
variable {Q : β → σ → Prop} {E : ε → σ → Prop} {s : σ}

theorem wpA_mono {x : Act σ ε β} {Q Q' : β → σ → Prop} {E E' : ε → σ → Prop}
    (hQ : ∀ b t, Q b t → Q' b t) (hE : ∀ e t, E e t → E' e t) :
    x.wpA Q E s → x.wpA Q' E' s := by
  intro h
  obtain ⟨o, ho, hp⟩ := h
  cases o with
  | ok b t => exact ⟨.ok b t, ho, hQ b t hp⟩
  | err e t => exact ⟨.err e t, ho, hE e t hp⟩

theorem wpA_det {g : σ → Out σ ε β} : (det g).wpA Q E s ↔ (g s).post Q E := by
  constructor
  · intro h
    obtain ⟨o, ho, hp⟩ := h
    have ho' := run_det.1 ho
    subst ho'
    exact hp
  · intro h
    exact ⟨_, run_det.2 rfl, h⟩

@[simp] theorem wpA_pure {b : β} : (Act.pure b : Act σ ε β).wpA Q E s ↔ Q b s := wpA_det

@[simp] theorem wpA_get {Q : σ → σ → Prop} : (Act.get : Act σ ε σ).wpA Q E s ↔ Q s s :=
  wpA_det

@[simp] theorem wpA_set {s' : σ} {Q : Unit → σ → Prop} :
    (Act.set s' : Act σ ε Unit).wpA Q E s ↔ Q () s' := wpA_det

@[simp] theorem wpA_modify {f : σ → σ} {Q : Unit → σ → Prop} :
    (Act.modify f : Act σ ε Unit).wpA Q E s ↔ Q () (f s) := wpA_det

@[simp] theorem wpA_fail {e : ε} : (Act.fail e : Act σ ε β).wpA Q E s ↔ E e s := wpA_det

@[simp] theorem wpA_pick {d : Dom β} :
    (Act.pick d : Act σ ε β).wpA Q E s ↔ ∃ x, d.Mem x ∧ Q x s := by
  constructor
  · intro h
    obtain ⟨o, ho, hp⟩ := h
    obtain ⟨x, hx, hxo⟩ := run_pick.1 ho
    subst hxo
    exact ⟨x, hx, hp⟩
  · intro h
    obtain ⟨x, hx, hq⟩ := h
    exact ⟨_, run_pick.2 ⟨x, hx, rfl⟩, hq⟩

@[simp] theorem wpA_assume {c : Prop} [Decidable c] {Q : Unit → σ → Prop} :
    (Act.assume c : Act σ ε Unit).wpA Q E s ↔ (c ∧ Q () s) := by
  constructor
  · intro h
    obtain ⟨o, ho, hp⟩ := h
    obtain ⟨hc, ho'⟩ := run_assume.1 ho
    subst ho'
    exact ⟨hc, hp⟩
  · intro h
    exact ⟨_, run_assume.2 ⟨h.1, rfl⟩, h.2⟩

@[simp] theorem wpA_bind {x : Act σ ε α} {f : α → Act σ ε β} :
    (Act.bind x f).wpA Q E s ↔ x.wpA (fun a s' => (f a).wpA Q E s') E s := by
  constructor
  · intro h
    obtain ⟨o, hr, hp⟩ := h
    rcases run_bind.1 hr with ⟨a, s', hx, hf⟩ | ⟨e, s', hx, ho⟩
    · have h1 : (f a).wpA Q E s' := ⟨o, hf, hp⟩
      exact ⟨.ok a s', hx, h1⟩
    · subst ho
      exact ⟨.err e s', hx, hp⟩
  · intro h
    obtain ⟨o, hx, hp⟩ := h
    cases o with
    | ok a s' =>
      have h1 : (f a).wpA Q E s' := hp
      obtain ⟨o', hf, hp'⟩ := h1
      exact ⟨o', Run.bindOk hx hf, hp'⟩
    | err e s' => exact ⟨.err e s', Run.bindErr hx, hp⟩

/-- Demonic and angelic preconditions are dual. An empty choice and divergence count for the
demonic side and against the angelic one. -/
theorem wlp_iff_not_wpA {x : Act σ ε β} :
    x.wlp Q E s ↔ ¬ x.wpA (fun b t => ¬ Q b t) (fun e t => ¬ E e t) s := by
  constructor
  · intro h hA
    obtain ⟨o, ho, hn⟩ := hA
    have h1 := h o ho
    cases o with
    | ok b t => exact hn h1
    | err e t => exact hn h1
  · intro h o ho
    cases o with
    | ok b t => exact Classical.byContradiction fun hn => h ⟨.ok b t, ho, hn⟩
    | err e t => exact Classical.byContradiction fun hn => h ⟨.err e t, ho, hn⟩

end wpA

/-! ## The executable reading -/

/-- Continue a search from one found outcome: a timeout stays a timeout, an error ends the
run, a result goes on with `k`. -/
def evalK (k : α → σ → List (Option (Out σ ε β))) :
    Option (Out σ ε α) → List (Option (Out σ ε β))
  | none => [none]
  | some (.err e s) => [some (.err e s)]
  | some (.ok a s) => k a s

/-- What follows one round of a loop, in the search. -/
def evalAgain (again : α → σ → List (Option (Out σ ε β))) :
    α ⊕ β → σ → List (Option (Out σ ε β))
  | .inl a, s => again a s
  | .inr b, s => [some (.ok b s)]

/-- The search through a loop, at most `n` rounds deep; then it gives up. -/
def evalLoop (body : α → σ → List (Option (Out σ ε (α ⊕ β)))) :
    Nat → α → σ → List (Option (Out σ ε β))
  | 0 => fun _ _ => [none]
  | n + 1 => fun a s => (body a s).flatMap (evalK (evalAgain (evalLoop body n)))

/-- The outcomes of `x` from `s` found with loop fuel `n`. `none` marks a search that gave up:
a loop out of fuel, or a choice over a predicate. -/
def eval {σ ε : Type} (n : Nat) : {α : Type} → Act σ ε α → σ → List (Option (Out σ ε α))
  | _, .step f, s => (f s).enum
  | _, .bind x f, s => (eval n x s).flatMap (evalK fun a s' => eval n (f a) s')
  | _, .loop k a, s => evalLoop (fun a s => eval n (k a) s) n a s

/-- `l` lists the runs of `x` from `s`: every listed outcome is one of `Run`, and if no search
gave up then `x` halts and the list is complete. -/
def Lists (x : Act σ ε α) (s : σ) (l : List (Option (Out σ ε α))) : Prop :=
  (∀ o, some o ∈ l → x.Run s o) ∧ (none ∉ l → x.Halts s ∧ ∀ o, x.Run s o → some o ∈ l)

theorem lists_step {f : σ → Dom (Out σ ε α)} {s : σ} : Lists (Act.step f) s (f s).enum :=
  ⟨fun _ ho => Run.step (Dom.mem_of_enum ho),
   fun hn => ⟨Halts.step, fun _ ho => Dom.enum_of_mem hn (run_step.1 ho)⟩⟩

/-- The outcomes found after a continued search. -/
theorem mem_flatMap_evalK {l : List (Option (Out σ ε α))}
    {k : α → σ → List (Option (Out σ ε β))} {o : Out σ ε β} :
    some o ∈ l.flatMap (evalK k) ↔
      (∃ a s', some (.ok a s') ∈ l ∧ some o ∈ k a s') ∨
      (∃ e s', some (.err e s') ∈ l ∧ o = .err e s') := by
  constructor
  · intro h
    obtain ⟨y, hy, hoy⟩ := List.mem_flatMap.1 h
    cases y with
    | none =>
      have h1 : some o ∈ [(none : Option (Out σ ε β))] := hoy
      have h2 := List.mem_singleton.1 h1
      cases h2
    | some o1 =>
      cases o1 with
      | ok a s' => exact Or.inl ⟨a, s', hy, hoy⟩
      | err e s' =>
        have h1 : some o ∈ [some (Out.err e s' : Out σ ε β)] := hoy
        have h2 := List.mem_singleton.1 h1
        cases h2
        exact Or.inr ⟨e, s', hy, rfl⟩
  · intro h
    rcases h with ⟨a, s', hy, ho⟩ | ⟨e, s', hy, ho⟩
    · exact List.mem_flatMap.2 ⟨some (.ok a s'), hy, ho⟩
    · subst ho
      have h1 : some (Out.err e s' : Out σ ε β) ∈ [some (Out.err e s' : Out σ ε β)] :=
        List.mem_singleton.2 rfl
      exact List.mem_flatMap.2 ⟨some (.err e s'), hy, h1⟩

theorem lists_bind {x : Act σ ε α} {f : α → Act σ ε β} {s : σ}
    {l : List (Option (Out σ ε α))} {k : α → σ → List (Option (Out σ ε β))}
    (hx : Lists x s l) (hf : ∀ a s', Lists (f a) s' (k a s')) :
    Lists (Act.bind x f) s (l.flatMap (evalK k)) := by
  obtain ⟨hsound, hexact⟩ := hx
  constructor
  · intro o ho
    rcases mem_flatMap_evalK.1 ho with ⟨a, s', hy, h1⟩ | ⟨e, s', hy, h1⟩
    · exact Run.bindOk (hsound _ hy) ((hf a s').1 o h1)
    · subst h1
      exact Run.bindErr (hsound _ hy)
  · intro hn
    have h0 : (none : Option (Out σ ε β)) ∈ [(none : Option (Out σ ε β))] :=
      List.mem_singleton.2 rfl
    have hnl : none ∉ l := fun h => hn (List.mem_flatMap.2 ⟨none, h, h0⟩)
    obtain ⟨hh, hc⟩ := hexact hnl
    have hnk : ∀ a s', x.Run s (.ok a s') → none ∉ k a s' := fun a s' hr h =>
      hn (List.mem_flatMap.2 ⟨some (.ok a s'), hc _ hr, h⟩)
    refine ⟨Halts.bind hh (fun a s' hr => ((hf a s').2 (hnk a s' hr)).1), ?_⟩
    intro o hr
    rcases run_bind.1 hr with ⟨a, s', hr1, hr2⟩ | ⟨e, s', hr1, ho⟩
    · exact mem_flatMap_evalK.2
        (Or.inl ⟨a, s', hc _ hr1, ((hf a s').2 (hnk a s' hr1)).2 o hr2⟩)
    · exact mem_flatMap_evalK.2 (Or.inr ⟨e, s', hc _ hr1, ho⟩)

theorem lists_evalLoop {k : α → Act σ ε (α ⊕ β)}
    {body : α → σ → List (Option (Out σ ε (α ⊕ β)))}
    (hb : ∀ a s, Lists (k a) s (body a s)) :
    ∀ (n : Nat) (a : α) (s : σ), Lists (Act.loop k a) s (evalLoop body n a s) := by
  intro n
  induction n with
  | zero =>
    intro a s
    show Lists (Act.loop k a) s [none]
    constructor
    · intro o ho
      have h2 := List.mem_singleton.1 ho
      cases h2
    · intro hn
      exact False.elim (hn (List.mem_singleton.2 rfl))
  | succ n ih =>
    intro a s
    show Lists (Act.loop k a) s ((body a s).flatMap (evalK (evalAgain (evalLoop body n))))
    have h1 : Lists (Act.bind (k a) (again k)) s
        ((body a s).flatMap (evalK (evalAgain (evalLoop body n)))) := by
      refine lists_bind (hb a s) ?_
      intro r s'
      cases r with
      | inl a' => exact ih a' s'
      | inr b =>
        show Lists (Act.pure b) s' [some (Out.ok b s')]
        exact lists_step
    obtain ⟨hsound, hexact⟩ := h1
    exact ⟨fun o ho => Run.loop (hsound o ho),
      fun hn => ⟨Halts.loop (hexact hn).1, fun o ho => (hexact hn).2 o (run_loop.1 ho)⟩⟩

/-- **Execution agrees with the semantics.** For any fuel, `eval` lists runs of `x`; a list
without `none` is a proof that `x` halts and is the complete set of its outcomes. -/
theorem eval_lists (n : Nat) : ∀ {α : Type} (x : Act σ ε α) (s : σ), Lists x s (eval n x s) := by
  intro α x
  induction x with
  | step f =>
    intro s
    show Lists (Act.step f) s (f s).enum
    exact lists_step
  | bind x f ihx ihf =>
    intro s
    show Lists (Act.bind x f) s ((eval n x s).flatMap (evalK fun a s' => eval n (f a) s'))
    exact lists_bind (ihx s) (fun a s' => ihf a s')
  | loop k a ih =>
    intro s
    show Lists (Act.loop k a) s (evalLoop (fun a s => eval n (k a) s) n a s)
    exact lists_evalLoop (fun a s => ih a s) n a s

/-- Every outcome `eval` lists is an outcome of `Run`, with any fuel. -/
theorem eval_sound {n : Nat} {x : Act σ ε α} {s : σ} {o : Out σ ε α}
    (h : some o ∈ eval n x s) : x.Run s o :=
  (eval_lists n x s).1 o h

/-- A search that never gave up is a proof of termination. -/
theorem halts_of_eval {n : Nat} {x : Act σ ε α} {s : σ} (h : none ∉ eval n x s) : x.Halts s :=
  ((eval_lists n x s).2 h).1

/-- A search that never gave up lists exactly the outcomes of `Run`. -/
theorem eval_exact {n : Nat} {x : Act σ ε α} {s : σ} (h : none ∉ eval n x s)
    (o : Out σ ε α) : some o ∈ eval n x s ↔ x.Run s o :=
  ⟨eval_sound, ((eval_lists n x s).2 h).2 o⟩

/-- **Translation validation.** After a search that never gave up, total correctness is a
check of the listed outcomes. The hypothesis fails of any program that runs a choice over a
predicate, so this says nothing about the images of Velvet and Veil programs with `pick`. -/
theorem wp_iff_eval {n : Nat} {x : Act σ ε α} {s : σ} (h : none ∉ eval n x s)
    {Q : α → σ → Prop} {E : ε → σ → Prop} :
    x.wp Q E s ↔ ∀ o, some o ∈ eval n x s → o.post Q E :=
  ⟨fun hw o ho => hw.2 o (eval_sound ho),
   fun hl => ⟨Or.inr (halts_of_eval h), fun o ho => hl o ((eval_exact h o).2 ho)⟩⟩

/-! ### More fuel finds more

The theorems above hold of an evaluator that always gives up. These two say that `eval` does
not: more fuel never loses an outcome, and every outcome of a program whose atomic steps are
all lists is found with some fuel. -/

theorem evalLoop_mono {body body' : α → σ → List (Option (Out σ ε (α ⊕ β)))}
    (hb : ∀ a s r, some r ∈ body a s → some r ∈ body' a s) :
    ∀ (n m : Nat), n ≤ m → ∀ (a : α) (s : σ) (o : Out σ ε β),
      some o ∈ evalLoop body n a s → some o ∈ evalLoop body' m a s := by
  intro n
  induction n with
  | zero =>
    intro m _ a s o h
    have h1 : some o ∈ [(none : Option (Out σ ε β))] := h
    have h2 := List.mem_singleton.1 h1
    cases h2
  | succ n ih =>
    intro m hm a s o h
    cases m with
    | zero => exact absurd hm (Nat.not_succ_le_zero n)
    | succ m =>
      have h1 : some o ∈ (body a s).flatMap (evalK (evalAgain (evalLoop body n))) := h
      show some o ∈ (body' a s).flatMap (evalK (evalAgain (evalLoop body' m)))
      rcases mem_flatMap_evalK.1 h1 with ⟨r, s', hr, ho⟩ | ⟨e, s', hr, ho⟩
      · refine mem_flatMap_evalK.2 (Or.inl ⟨r, s', hb a s _ hr, ?_⟩)
        cases r with
        | inl a' => exact ih m (Nat.le_of_succ_le_succ hm) a' s' o ho
        | inr b => exact ho
      · exact mem_flatMap_evalK.2 (Or.inr ⟨e, s', hb a s _ hr, ho⟩)

/-- More fuel never loses an outcome. -/
theorem eval_mono {n m : Nat} (hnm : n ≤ m) :
    ∀ {α : Type} (x : Act σ ε α) (s : σ) (o : Out σ ε α),
      some o ∈ eval n x s → some o ∈ eval m x s := by
  intro α x
  induction x with
  | step f =>
    intro s o h
    exact h
  | bind x f ihx ihf =>
    intro s o h
    have h1 : some o ∈ (eval n x s).flatMap (evalK fun a s' => eval n (f a) s') := h
    show some o ∈ (eval m x s).flatMap (evalK fun a s' => eval m (f a) s')
    rcases mem_flatMap_evalK.1 h1 with ⟨a, s', hr, ho⟩ | ⟨e, s', hr, ho⟩
    · exact mem_flatMap_evalK.2 (Or.inl ⟨a, s', ihx s _ hr, ihf a s' o ho⟩)
    · exact mem_flatMap_evalK.2 (Or.inr ⟨e, s', ihx s _ hr, ho⟩)
  | loop k a ih =>
    intro s o h
    have h1 : some o ∈ evalLoop (fun a s => eval n (k a) s) n a s := h
    show some o ∈ evalLoop (fun a s => eval m (k a) s) m a s
    exact evalLoop_mono (fun a s r hr => ih a s r hr) n m hnm a s o h1

/-- Every atomic step of `x` gives its outcomes as a list, so `eval` can enumerate them. -/
def Listed {σ ε : Type} : {α : Type} → Act σ ε α → Prop
  | _, .step f => ∀ s, ∃ xs, f s = .list xs
  | _, .bind x f => Listed x ∧ ∀ a, Listed (f a)
  | _, .loop k _ => ∀ a, Listed (k a)

theorem listed_det {g : σ → Out σ ε α} : (det g).Listed := fun s => ⟨[g s], rfl⟩

theorem listed_pick {xs : List α} : (Act.pick (.list xs) : Act σ ε α).Listed :=
  fun s => ⟨xs.map fun x => .ok x s, rfl⟩

/-- **Execution is complete.** Every outcome of a listed program is found with some fuel.
`eval_incomplete_pred` shows that `Listed` is needed. -/
theorem eval_complete : ∀ {α : Type} {x : Act σ ε α} {s : σ} {o : Out σ ε α},
    x.Run s o → x.Listed → ∃ n, some o ∈ eval n x s := by
  intro α x s o h
  induction h with
  | @step _ f s o h =>
    intro hfin
    have hfin' : ∀ s, ∃ xs, f s = Dom.list xs := hfin
    obtain ⟨xs, hxs⟩ := hfin' s
    refine ⟨0, ?_⟩
    show some o ∈ (f s).enum
    rw [hxs] at h
    rw [hxs]
    have h1 : o ∈ xs := h
    have h2 : some o ∈ xs.map some := List.mem_map.2 ⟨o, h1, rfl⟩
    exact h2
  | @bindOk _ _ x f s s' a o hx hf ihx ihf =>
    intro hfin
    have hfin' : x.Listed ∧ ∀ a, (f a).Listed := hfin
    obtain ⟨n1, h1⟩ := ihx hfin'.1
    obtain ⟨n2, h2⟩ := ihf (hfin'.2 a)
    refine ⟨max n1 n2, ?_⟩
    show some o ∈ (eval (max n1 n2) x s).flatMap
      (evalK fun a s' => eval (max n1 n2) (f a) s')
    exact mem_flatMap_evalK.2 (Or.inl ⟨a, s', eval_mono (Nat.le_max_left n1 n2) x s _ h1,
      eval_mono (Nat.le_max_right n1 n2) (f a) s' o h2⟩)
  | @bindErr _ _ x f s s' e hx ihx =>
    intro hfin
    have hfin' : x.Listed ∧ ∀ a, (f a).Listed := hfin
    obtain ⟨n1, h1⟩ := ihx hfin'.1
    refine ⟨n1, ?_⟩
    show some (Out.err e s') ∈ (eval n1 x s).flatMap (evalK fun a s' => eval n1 (f a) s')
    exact mem_flatMap_evalK.2 (Or.inr ⟨e, s', h1, rfl⟩)
  | @loop _ _ k a s o h ih =>
    intro hfin
    have hfin' : ∀ a, (k a).Listed := hfin
    have hb : (Act.bind (k a) (again k)).Listed := by
      have hr : ∀ r, (again k r).Listed := by
        intro r
        cases r with
        | inl a' => exact hfin
        | inr b => exact fun s => ⟨[Out.ok b s], rfl⟩
      exact ⟨hfin' a, hr⟩
    obtain ⟨n, hn⟩ := ih hb
    have h1 : some o ∈ (eval n (k a) s).flatMap (evalK fun r s' => eval n (again k r) s') := hn
    refine ⟨n + 1, ?_⟩
    show some o ∈ (eval (n + 1) (k a) s).flatMap
      (evalK (evalAgain (evalLoop (fun a s => eval (n + 1) (k a) s) n)))
    rcases mem_flatMap_evalK.1 h1 with ⟨r, s', hr, ho⟩ | ⟨e, s', hr, ho⟩
    · refine mem_flatMap_evalK.2
        (Or.inl ⟨r, s', eval_mono (Nat.le_succ n) (k a) s _ hr, ?_⟩)
      cases r with
      | inl a' =>
        have ho' : some o ∈ evalLoop (fun a s => eval n (k a) s) n a' s' := ho
        exact evalLoop_mono (fun a s r hr => eval_mono (Nat.le_succ n) (k a) s r hr) n n
          (Nat.le_refl n) a' s' o ho'
      | inr b => exact ho
    · exact mem_flatMap_evalK.2 (Or.inr ⟨e, s', eval_mono (Nat.le_succ n) (k a) s _ hr, ho⟩)

/-- **`Listed` is needed.** A choice over a predicate has an outcome and `eval` finds none,
with any fuel. -/
theorem eval_incomplete_pred :
    (Act.pick (.pred fun _ : Unit => True) : Act Unit Unit Unit).Run () (.ok () ()) ∧
      ∀ n, some (Out.ok () () : Out Unit Unit Unit) ∉
        eval n (Act.pick (.pred fun _ : Unit => True) : Act Unit Unit Unit) () := by
  refine ⟨run_pick.2 ⟨(), True.intro, rfl⟩, fun n h => ?_⟩
  have h1 : some (Out.ok () () : Out Unit Unit Unit) ∈
      [(none : Option (Out Unit Unit Unit))] := h
  have h2 := List.mem_singleton.1 h1
  cases h2

/-! ## The bridge to two-state relations -/

/-- The transition relation of an action: some run from `s` ends well in `s'`. A run that
fails, stops at an empty choice or diverges is no transition. -/
def toTransition (x : Act σ ε α) (s s' : σ) : Prop := ∃ a, x.Run s (.ok a s')

/-- Some run from `s` fails. -/
def Errs (x : Act σ ε α) (s : σ) : Prop := ∃ e s', x.Run s (.err e s')

/-- `toTransition` is an angelic triple from `s` to `s'` in which errors count as failure.
Veil's `VeilM.toTransition` is the same triple over Loom's monads, and `Veil.toTransition_iff`
proves the two equal on a transcription. -/
theorem toTransition_iff_wpA {x : Act σ ε α} {s s' : σ} :
    x.toTransition s s' ↔ x.wpA (fun _ t => t = s') (fun _ _ => False) s := by
  constructor
  · intro h
    obtain ⟨a, h⟩ := h
    exact ⟨.ok a s', h, rfl⟩
  · intro h
    obtain ⟨o, h, hp⟩ := h
    cases o with
    | ok a t =>
      have ht : t = s' := hp
      subst ht
      exact ⟨a, h⟩
    | err e t => exact False.elim hp

/-- **Bridge.** A triple about the program is a fact about its transition relation. -/
theorem triple_preserves {P Q : σ → Prop} {E : ε → σ → Prop} {x : Act σ ε α}
    (h : Triple P x (fun _ => Q) E) {s s' : σ} (hP : P s) (ht : x.toTransition s s') : Q s' := by
  obtain ⟨a, ha⟩ := ht
  exact h s hP _ ha

/-- A triple whose error postcondition is `False` rules out failure. -/
theorem triple_noErr {P : σ → Prop} {Q : α → σ → Prop} {x : Act σ ε α}
    (h : Triple P x Q (fun _ _ => False)) {s : σ} (hP : P s) : ¬ x.Errs s := by
  intro he
  obtain ⟨e, s', he⟩ := he
  exact h s hP _ he

/-- Enabledness is an angelic precondition. -/
theorem enabled_iff_wpA {x : Act σ ε α} {s : σ} :
    (∃ s', x.toTransition s s') ↔ x.wpA (fun _ _ => True) (fun _ _ => False) s := by
  constructor
  · intro h
    obtain ⟨s', a, h⟩ := h
    exact ⟨.ok a s', h, True.intro⟩
  · intro h
    obtain ⟨o, h, hp⟩ := h
    cases o with
    | ok a t => exact ⟨t, a, h⟩
    | err e t => exact False.elim hp

end Act

end Composed
