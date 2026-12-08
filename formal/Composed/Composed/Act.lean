/-!
# The step layer: actions as programs, and their readings

An action is a program in `Act σ ε α`: it reads and writes a state `σ`, chooses
nondeterministically (`pick`, over a list or over any predicate), loops (`iter`, Velvet's
`repeatCont`), and can fail with an error `ε`. A run of an action ends in one of four ways, and
the definitions keep them apart:

* a normal return, `Run x s (.ok a s')`;
* an error, `Run x s (.err e s')`, which keeps the state it was raised in;
* an empty choice, `Blocks x s`: some run reaches a `pick` with no candidate (a disabled guard);
* divergence, `Diverges x s`: not every run is finite (`¬ Term x s`).

The readings, and the theorems that tie them together:

* `Run x s o`: the big-step relation, an inductive predicate; the meaning of the action;
* `enum x n s`: the outcomes found with loop fuel `n`, and a flag that says the search was
  exhaustive (`enum_sound`, `enum_complete`, `enum_term`);
* `wp x Q E s`: the demonic weakest precondition for partial correctness (blocked and
  divergent runs impose nothing), `wpT` for total correctness (neither is allowed), and `wpG`
  with one postcondition per way of ending;
* `wpA x Q E s`: the angelic weakest precondition, for enabledness and transitions.

All of them are defined from `Run`, `Blocks` and `Term`, so they agree by definition; what this
file proves is that they can be computed by the syntax of the action (`wp_bind`, `wp_pick`,
`wp_iter`, `wp_iter_inv`, `wpT_iter_measure`, ...). `toTransition` is the two-state relation the
temporal layer sees: a blocked or divergent run contributes no transition.
-/

namespace Composed

/-- The candidates of a choice: a list, which `enum` can enumerate, or any predicate (Velvet's
`pickSuchThat`, Loom's `pickCont`), which it cannot. -/
inductive Dom (τ : Type) where
  | list (xs : List τ) : Dom τ
  | pred (p : τ → Prop) : Dom τ

/-- `x` is a candidate of the choice. -/
def Dom.Mem {τ : Type} : Dom τ → τ → Prop
  | .list xs, x => x ∈ xs
  | .pred p, x => p x

/-- A step program over state `σ`, errors `ε` and result `α`. The result type is an index: a
loop body returns `ForInStep β`, whatever the loop returns. -/
inductive Act (σ ε : Type) : Type → Type 1 where
  /-- Return `a`. -/
  | pure {α : Type} (a : α) : Act σ ε α
  /-- Read the state. -/
  | get {α : Type} (k : σ → Act σ ε α) : Act σ ε α
  /-- Replace the state with `s`, then continue. -/
  | set {α : Type} (s : σ) (k : Act σ ε α) : Act σ ε α
  /-- Fail with error `e`; the run ends here. -/
  | fail {α : Type} (e : ε) : Act σ ε α
  /-- Choose any candidate of `d`; with none, the run is blocked and has no outcome. -/
  | pick {α τ : Type} (d : Dom τ) (k : τ → Act σ ε α) : Act σ ε α
  /-- Run `body` from `init` until it returns `.done b`, then continue with `k b` (Velvet's
  `repeatCont` and `FreerMonad.iter`). -/
  | iter {α β : Type} (init : β) (body : β → Act σ ε (ForInStep β)) (k : β → Act σ ε α) :
      Act σ ε α

/-- The outcome of one finite run: a result and final state, or an error and the state it was
raised in. -/
inductive Out (σ ε α : Type) where
  | ok (a : α) (s : σ) : Out σ ε α
  | err (e : ε) (s : σ) : Out σ ε α

/-- A postcondition `Q` for results and `E` for errors, read on an outcome. -/
def Out.post {σ ε α : Type} (Q : α → σ → Prop) (E : ε → σ → Prop) : Out σ ε α → Prop
  | .ok a s => Q a s
  | .err e s => E e s

namespace Act

/-- Sequential composition. -/
def bind {σ ε β : Type} : {α : Type} → Act σ ε α → (α → Act σ ε β) → Act σ ε β
  | _, .pure a, f => f a
  | _, .get k, f => .get (fun s => bind (k s) f)
  | _, .set s k, f => .set s (bind k f)
  | _, .fail e, _ => .fail e
  | _, .pick d k, f => .pick d (fun x => bind (k x) f)
  | _, .iter b body k, f => .iter b body (fun x => bind (k x) f)

instance {σ ε : Type} : Monad (Act σ ε) where
  pure a := Act.pure a
  bind x f := Act.bind x f

/-! ## The relation -/

/-- Big-step semantics: `Run x s o` when some finite run of `x` from `s` ends in `o`. -/
inductive Run {σ ε : Type} : {α : Type} → Act σ ε α → σ → Out σ ε α → Prop where
  | pure {α : Type} {a : α} {s : σ} : Run (Act.pure a) s (Out.ok a s)
  | get {α : Type} {k : σ → Act σ ε α} {s : σ} {o : Out σ ε α} (h : Run (k s) s o) :
      Run (Act.get k) s o
  | set {α : Type} {k : Act σ ε α} {s s' : σ} {o : Out σ ε α} (h : Run k s' o) :
      Run (Act.set s' k) s o
  | fail {α : Type} {e : ε} {s : σ} : Run (Act.fail e : Act σ ε α) s (Out.err e s)
  | pick {α τ : Type} {d : Dom τ} {k : τ → Act σ ε α} {s : σ} {o : Out σ ε α} (x : τ)
      (hx : d.Mem x) (h : Run (k x) s o) : Run (Act.pick d k) s o
  | iterErr {α β : Type} {b : β} {body : β → Act σ ε (ForInStep β)} {k : β → Act σ ε α}
      {s : σ} {e : ε} {s' : σ} (h : Run (body b) s (Out.err e s')) :
      Run (Act.iter b body k) s (Out.err e s')
  | iterDone {α β : Type} {b b' : β} {body : β → Act σ ε (ForInStep β)} {k : β → Act σ ε α}
      {s s' : σ} {o : Out σ ε α} (h : Run (body b) s (Out.ok (ForInStep.done b') s'))
      (hk : Run (k b') s' o) : Run (Act.iter b body k) s o
  | iterYield {α β : Type} {b b' : β} {body : β → Act σ ε (ForInStep β)} {k : β → Act σ ε α}
      {s s' : σ} {o : Out σ ε α} (h : Run (body b) s (Out.ok (ForInStep.yield b') s'))
      (hk : Run (Act.iter b' body k) s' o) : Run (Act.iter b body k) s o

/-- Every run of `x` from `s` is finite. A run may still end in an error or an empty choice. -/
inductive Term {σ ε : Type} : {α : Type} → Act σ ε α → σ → Prop where
  | pure {α : Type} {a : α} {s : σ} : Term (Act.pure a : Act σ ε α) s
  | get {α : Type} {k : σ → Act σ ε α} {s : σ} (h : Term (k s) s) : Term (Act.get k) s
  | set {α : Type} {k : Act σ ε α} {s s' : σ} (h : Term k s') : Term (Act.set s' k) s
  | fail {α : Type} {e : ε} {s : σ} : Term (Act.fail e : Act σ ε α) s
  | pick {α τ : Type} {d : Dom τ} {k : τ → Act σ ε α} {s : σ}
      (h : ∀ x, d.Mem x → Term (k x) s) : Term (Act.pick d k) s
  | iter {α β : Type} {b : β} {body : β → Act σ ε (ForInStep β)} {k : β → Act σ ε α} {s : σ}
      (hb : Term (body b) s)
      (hy : ∀ b' s', Run (body b) s (Out.ok (ForInStep.yield b') s') →
        Term (Act.iter b' body k) s')
      (hd : ∀ b' s', Run (body b) s (Out.ok (ForInStep.done b') s') → Term (k b') s') :
      Term (Act.iter b body k) s

/-- Some run of `x` from `s` reaches a choice with no candidate. -/
inductive Blocks {σ ε : Type} : {α : Type} → Act σ ε α → σ → Prop where
  | get {α : Type} {k : σ → Act σ ε α} {s : σ} (h : Blocks (k s) s) : Blocks (Act.get k) s
  | set {α : Type} {k : Act σ ε α} {s s' : σ} (h : Blocks k s') : Blocks (Act.set s' k) s
  | empty {α τ : Type} {d : Dom τ} {k : τ → Act σ ε α} {s : σ} (h : ∀ x, ¬ d.Mem x) :
      Blocks (Act.pick d k) s
  | pick {α τ : Type} {d : Dom τ} {k : τ → Act σ ε α} {s : σ} (x : τ) (hx : d.Mem x)
      (h : Blocks (k x) s) : Blocks (Act.pick d k) s
  | iterBody {α β : Type} {b : β} {body : β → Act σ ε (ForInStep β)} {k : β → Act σ ε α}
      {s : σ} (h : Blocks (body b) s) : Blocks (Act.iter b body k) s
  | iterDone {α β : Type} {b b' : β} {body : β → Act σ ε (ForInStep β)} {k : β → Act σ ε α}
      {s s' : σ} (h : Run (body b) s (Out.ok (ForInStep.done b') s')) (hk : Blocks (k b') s') :
      Blocks (Act.iter b body k) s
  | iterYield {α β : Type} {b b' : β} {body : β → Act σ ε (ForInStep β)} {k : β → Act σ ε α}
      {s s' : σ} (h : Run (body b) s (Out.ok (ForInStep.yield b') s'))
      (hk : Blocks (Act.iter b' body k) s') : Blocks (Act.iter b body k) s

variable {σ ε α β γ τ : Type}

@[simp] theorem bind_eq (x : Act σ ε α) (f : α → Act σ ε β) : (x >>= f) = bind x f := rfl
@[simp] theorem pure_eq (a : α) : (Pure.pure a : Act σ ε α) = Act.pure a := rfl

/-- Choose an element of the list `xs`; with `xs = []` there is no outcome (a guard). -/
def choose (xs : List τ) (k : τ → Act σ ε α) : Act σ ε α := Act.pick (Dom.list xs) k

/-- Read the state. -/
def read : Act σ ε σ := .get (fun s => .pure s)
/-- Overwrite the state. -/
def write (s : σ) : Act σ ε Unit := .set s (.pure ())
/-- Apply `f` to the state. -/
def modify (f : σ → σ) : Act σ ε Unit := .get (fun s => .set (f s) (.pure ()))
/-- Continue only if `c` holds; otherwise the run is blocked and has no outcome. -/
def assume (c : Prop) [Decidable c] : Act σ ε Unit :=
  choose (if c then [()] else []) (fun _ => .pure ())
/-- Choose an element of `xs`. -/
def oneOf (xs : List τ) : Act σ ε τ := choose xs (fun x => .pure x)
/-- Choose any value that satisfies `p` (Velvet's `pickSuchThat`). -/
def pickSuchThat (p : τ → Prop) : Act σ ε τ := Act.pick (Dom.pred p) (fun x => Act.pure x)
/-- Run `body` from `b` until it returns `.done` (Velvet's `repeat'`). -/
def loop (b : γ) (body : γ → Act σ ε (ForInStep γ)) : Act σ ε γ :=
  Act.iter b body (fun x => Act.pure x)
/-- The loop that never ends: `while true do skip`. -/
def diverge : Act σ ε α :=
  Act.iter () (fun _ => Act.pure (ForInStep.yield ()))
    (fun _ => Act.pick (Dom.list ([] : List α)) (fun x => Act.pure x))

/-- Some run of `x` from `s` is infinite. -/
def Diverges (x : Act σ ε α) (s : σ) : Prop := ¬ x.Term s

/-- The postcondition of a loop body: `Y` after `.yield`, `D` after `.done`. -/
def stepPost (Y D : γ → σ → Prop) : ForInStep γ → σ → Prop
  | .yield b, s => Y b s
  | .done b, s => D b s

/-! ### Inversion of `Run` -/

@[simp] theorem run_pure {a : α} {s : σ} {o : Out σ ε α} :
    (Act.pure a : Act σ ε α).Run s o ↔ o = .ok a s := by
  constructor
  · intro h; cases h; rfl
  · intro h; subst h; exact Run.pure

@[simp] theorem run_get {k : σ → Act σ ε α} {s : σ} {o : Out σ ε α} :
    (Act.get k).Run s o ↔ (k s).Run s o := by
  constructor
  · intro h; cases h; assumption
  · intro h; exact Run.get h

@[simp] theorem run_set {k : Act σ ε α} {s s' : σ} {o : Out σ ε α} :
    (Act.set s' k).Run s o ↔ k.Run s' o := by
  constructor
  · intro h; cases h; assumption
  · intro h; exact Run.set h

@[simp] theorem run_fail {e : ε} {s : σ} {o : Out σ ε α} :
    (Act.fail e : Act σ ε α).Run s o ↔ o = .err e s := by
  constructor
  · intro h; cases h; rfl
  · intro h; subst h; exact Run.fail

@[simp] theorem run_pick {d : Dom τ} {k : τ → Act σ ε α} {s : σ} {o : Out σ ε α} :
    (Act.pick d k).Run s o ↔ ∃ x, d.Mem x ∧ (k x).Run s o := by
  constructor
  · intro h
    cases h with
    | pick x hx h => exact ⟨x, hx, h⟩
  · rintro ⟨x, hx, h⟩; exact Run.pick x hx h

@[simp] theorem run_choose {xs : List τ} {k : τ → Act σ ε α} {s : σ} {o : Out σ ε α} :
    (Act.choose xs k).Run s o ↔ ∃ x, x ∈ xs ∧ (k x).Run s o := run_pick

/-- One unfolding of a loop: the body fails, or finishes, or goes round again. -/
theorem run_iter {b : γ} {body : γ → Act σ ε (ForInStep γ)} {k : γ → Act σ ε α} {s : σ}
    {o : Out σ ε α} :
    (Act.iter b body k).Run s o ↔
      (∃ e s', (body b).Run s (.err e s') ∧ o = .err e s') ∨
      (∃ b' s', (body b).Run s (.ok (.done b') s') ∧ (k b').Run s' o) ∨
      (∃ b' s', (body b).Run s (.ok (.yield b') s') ∧ (Act.iter b' body k).Run s' o) := by
  constructor
  · intro h
    cases h with
    | iterErr h => exact Or.inl ⟨_, _, h, rfl⟩
    | iterDone h hk => exact Or.inr (Or.inl ⟨_, _, h, hk⟩)
    | iterYield h hk => exact Or.inr (Or.inr ⟨_, _, h, hk⟩)
  · rintro (⟨e, s', h, rfl⟩ | ⟨b', s', h, hk⟩ | ⟨b', s', h, hk⟩)
    · exact Run.iterErr h
    · exact Run.iterDone h hk
    · exact Run.iterYield h hk

private theorem run_iter_aux : ∀ {α : Type} {x : Act σ ε α} {s : σ} {o : Out σ ε α},
    x.Run s o →
    ∀ {γ : Type} (body : γ → Act σ ε (ForInStep γ)) (k : γ → Act σ ε α) (C : γ → σ → Prop),
      (∀ b s e s', (body b).Run s (.err e s') → o = .err e s' → C b s) →
      (∀ b s b' s', (body b).Run s (.ok (.done b') s') → (k b').Run s' o → C b s) →
      (∀ b s b' s', (body b).Run s (.ok (.yield b') s') → (Act.iter b' body k).Run s' o →
        C b' s' → C b s) →
      ∀ (b : γ), x = Act.iter b body k → C b s := by
  intro α x s o h
  induction h with
  | pure => intro γ body k C _ _ _ b hx; cases hx
  | get h ih => intro γ body k C _ _ _ b hx; cases hx
  | set h ih => intro γ body k C _ _ _ b hx; cases hx
  | fail => intro γ body k C _ _ _ b hx; cases hx
  | pick x hx h ih => intro γ body k C _ _ _ b hx'; cases hx'
  | iterErr h ih =>
    intro γ body k C herr _ _ b hx
    cases hx
    exact herr _ _ _ _ h rfl
  | iterDone h hk ih ihk =>
    intro γ body k C _ hdone _ b hx
    cases hx
    exact hdone _ _ _ _ h hk
  | iterYield h hk ih ihk =>
    intro γ body k C herr hdone hyield b hx
    cases hx
    exact hyield _ _ _ _ h hk (ihk _ _ C herr hdone hyield _ rfl)

/-- **Loop induction.** To prove `C b s` from a run of a loop started at `b` in `s`, cover the
three ways one iteration can go; a further iteration gives the hypothesis for its start. -/
theorem run_iter_induction {body : γ → Act σ ε (ForInStep γ)} {k : γ → Act σ ε α}
    {o : Out σ ε α} {C : γ → σ → Prop}
    (herr : ∀ b s e s', (body b).Run s (.err e s') → o = .err e s' → C b s)
    (hdone : ∀ b s b' s', (body b).Run s (.ok (.done b') s') → (k b').Run s' o → C b s)
    (hyield : ∀ b s b' s', (body b).Run s (.ok (.yield b') s') →
      (Act.iter b' body k).Run s' o → C b' s' → C b s)
    {b : γ} {s : σ} (h : (Act.iter b body k).Run s o) : C b s :=
  run_iter_aux h body k C herr hdone hyield b rfl

/-- Runs of a sequence: a run of `x` that ends well, followed by a run of `f`, or a run of `x`
that fails. -/
theorem run_bind : ∀ {α : Type} (x : Act σ ε α) (f : α → Act σ ε β) (s : σ) (o : Out σ ε β),
    (bind x f).Run s o ↔
      (∃ a s', x.Run s (.ok a s') ∧ (f a).Run s' o) ∨
      (∃ e s', x.Run s (.err e s') ∧ o = .err e s') := by
  intro α x
  induction x with
  | pure a =>
    intro f s o
    simp only [bind, run_pure]
    constructor
    · intro h; exact Or.inl ⟨a, s, rfl, h⟩
    · rintro (⟨a', s', h1, h2⟩ | ⟨e, s', h1, _⟩)
      · cases h1; exact h2
      · cases h1
  | get k ih =>
    intro f s o
    simp only [bind, run_get]
    exact ih s f s o
  | set s' k ih =>
    intro f s o
    simp only [bind, run_set]
    exact ih f s' o
  | fail e =>
    intro f s o
    simp only [bind, run_fail]
    constructor
    · intro h; exact Or.inr ⟨e, s, rfl, h⟩
    · rintro (⟨a, s', h1, _⟩ | ⟨e', s', h1, h2⟩)
      · cases h1
      · cases h1; exact h2
  | pick d k ih =>
    intro f s o
    simp only [bind, run_pick]
    constructor
    · rintro ⟨x, hx, h⟩
      rcases (ih x f s o).1 h with ⟨a, s', h1, h2⟩ | ⟨e, s', h1, h2⟩
      · exact Or.inl ⟨a, s', ⟨x, hx, h1⟩, h2⟩
      · exact Or.inr ⟨e, s', ⟨x, hx, h1⟩, h2⟩
    · rintro (⟨a, s', ⟨x, hx, h1⟩, h2⟩ | ⟨e, s', ⟨x, hx, h1⟩, h2⟩)
      · exact ⟨x, hx, (ih x f s o).2 (Or.inl ⟨a, s', h1, h2⟩)⟩
      · exact ⟨x, hx, (ih x f s o).2 (Or.inr ⟨e, s', h1, h2⟩)⟩
  | iter b body k ihb ihk =>
    intro f s o
    simp only [bind]
    constructor
    · intro h
      refine run_iter_induction
        (C := fun b s => (∃ a s', (Act.iter b body k).Run s (.ok a s') ∧ (f a).Run s' o) ∨
          (∃ e s', (Act.iter b body k).Run s (.err e s') ∧ o = .err e s')) ?_ ?_ ?_ h
      · intro b s e s' hb ho
        exact Or.inr ⟨e, s', Run.iterErr hb, ho⟩
      · intro b s b' s' hb hk
        rcases (ihk b' f s' o).1 hk with ⟨a, s'', h1, h2⟩ | ⟨e, s'', h1, h2⟩
        · exact Or.inl ⟨a, s'', Run.iterDone hb h1, h2⟩
        · exact Or.inr ⟨e, s'', Run.iterDone hb h1, h2⟩
      · intro b s b' s' hb _ hC
        rcases hC with ⟨a, s'', h1, h2⟩ | ⟨e, s'', h1, h2⟩
        · exact Or.inl ⟨a, s'', Run.iterYield hb h1, h2⟩
        · exact Or.inr ⟨e, s'', Run.iterYield hb h1, h2⟩
    · rintro (⟨a, s', h1, h2⟩ | ⟨e, s', h1, h2⟩)
      · refine run_iter_induction
          (C := fun b s => (Act.iter b body (fun x => bind (k x) f)).Run s o) ?_ ?_ ?_ h1
        · intro b s e s'' hb ho
          cases ho
        · intro b s b' s'' hb hk
          exact Run.iterDone hb ((ihk b' f s'' o).2 (Or.inl ⟨a, s', hk, h2⟩))
        · intro b s b' s'' hb _ hC
          exact Run.iterYield hb hC
      · subst h2
        refine run_iter_induction
          (C := fun b s => (Act.iter b body (fun x => bind (k x) f)).Run s (.err e s'))
          ?_ ?_ ?_ h1
        · intro b s e' s'' hb ho
          cases ho
          exact Run.iterErr hb
        · intro b s b' s'' hb hk
          exact Run.iterDone hb ((ihk b' f s'' (.err e s')).2 (Or.inr ⟨e, s', hk, rfl⟩))
        · intro b s b' s'' hb _ hC
          exact Run.iterYield hb hC

/-- The loop that never ends has no finite run. -/
theorem not_run_spin {k : Unit → Act σ ε α} {s : σ} {o : Out σ ε α} :
    ¬ (Act.iter () (fun _ => Act.pure (ForInStep.yield ())) k).Run s o := by
  intro h
  refine run_iter_induction (C := fun _ _ => False) ?_ ?_ ?_ h
  · intro b s e s' hb _
    have h1 := run_pure.1 hb
    cases h1
  · intro b s b' s' hb _
    have h1 := run_pure.1 hb
    cases h1
  · intro b s b' s' _ _ hC
    exact hC

theorem not_run_diverge {s : σ} {o : Out σ ε α} : ¬ (diverge : Act σ ε α).Run s o :=
  not_run_spin

/-! ### Inversion of `Term` and `Blocks` -/

theorem term_get {k : σ → Act σ ε α} {s : σ} : (Act.get k).Term s ↔ (k s).Term s := by
  constructor
  · intro h; cases h; assumption
  · intro h; exact Term.get h

theorem term_set {k : Act σ ε α} {s s' : σ} : (Act.set s' k).Term s ↔ k.Term s' := by
  constructor
  · intro h; cases h; assumption
  · intro h; exact Term.set h

theorem term_pick {d : Dom τ} {k : τ → Act σ ε α} {s : σ} :
    (Act.pick d k).Term s ↔ ∀ x, d.Mem x → (k x).Term s := by
  constructor
  · intro h
    cases h with
    | pick h => exact h
  · intro h; exact Term.pick h

theorem term_iter {b : γ} {body : γ → Act σ ε (ForInStep γ)} {k : γ → Act σ ε α} {s : σ} :
    (Act.iter b body k).Term s ↔
      (body b).Term s ∧
      (∀ b' s', (body b).Run s (.ok (.yield b') s') → (Act.iter b' body k).Term s') ∧
      (∀ b' s', (body b).Run s (.ok (.done b') s') → (k b').Term s') := by
  constructor
  · intro h
    cases h with
    | iter hb hy hd => exact ⟨hb, hy, hd⟩
  · rintro ⟨hb, hy, hd⟩; exact Term.iter hb hy hd

theorem not_blocks_pure {a : α} {s : σ} : ¬ (Act.pure a : Act σ ε α).Blocks s := by
  intro h; cases h

theorem not_blocks_fail {e : ε} {s : σ} : ¬ (Act.fail e : Act σ ε α).Blocks s := by
  intro h; cases h

theorem blocks_get {k : σ → Act σ ε α} {s : σ} : (Act.get k).Blocks s ↔ (k s).Blocks s := by
  constructor
  · intro h; cases h; assumption
  · intro h; exact Blocks.get h

theorem blocks_set {k : Act σ ε α} {s s' : σ} : (Act.set s' k).Blocks s ↔ k.Blocks s' := by
  constructor
  · intro h; cases h; assumption
  · intro h; exact Blocks.set h

theorem blocks_pick {d : Dom τ} {k : τ → Act σ ε α} {s : σ} :
    (Act.pick d k).Blocks s ↔ (∀ x, ¬ d.Mem x) ∨ ∃ x, d.Mem x ∧ (k x).Blocks s := by
  constructor
  · intro h
    cases h with
    | empty h => exact Or.inl h
    | pick x hx h => exact Or.inr ⟨x, hx, h⟩
  · rintro (h | ⟨x, hx, h⟩)
    · exact Blocks.empty h
    · exact Blocks.pick x hx h

theorem blocks_iter {b : γ} {body : γ → Act σ ε (ForInStep γ)} {k : γ → Act σ ε α} {s : σ} :
    (Act.iter b body k).Blocks s ↔
      (body b).Blocks s ∨
      (∃ b' s', (body b).Run s (.ok (.done b') s') ∧ (k b').Blocks s') ∨
      (∃ b' s', (body b).Run s (.ok (.yield b') s') ∧ (Act.iter b' body k).Blocks s') := by
  constructor
  · intro h
    cases h with
    | iterBody h => exact Or.inl h
    | iterDone h hk => exact Or.inr (Or.inl ⟨_, _, h, hk⟩)
    | iterYield h hk => exact Or.inr (Or.inr ⟨_, _, h, hk⟩)
  · rintro (h | ⟨b', s', h, hk⟩ | ⟨b', s', h, hk⟩)
    · exact Blocks.iterBody h
    · exact Blocks.iterDone h hk
    · exact Blocks.iterYield h hk

private theorem term_spin_aux : ∀ {α : Type} {x : Act σ ε α} {s : σ}, x.Term s →
    ∀ (k : Unit → Act σ ε α),
      x = Act.iter () (fun _ => Act.pure (ForInStep.yield ())) k → False := by
  intro α x s h
  induction h with
  | pure => intro k hx; cases hx
  | get h ih => intro k hx; cases hx
  | set h ih => intro k hx; cases hx
  | fail => intro k hx; cases hx
  | pick h ih => intro k hx; cases hx
  | iter hb hy hd ihb ihy ihd =>
    intro k hx
    cases hx
    exact ihy () _ Run.pure _ rfl

/-- The loop that never ends diverges. -/
theorem diverges_spin {k : Unit → Act σ ε α} {s : σ} :
    (Act.iter () (fun _ => Act.pure (ForInStep.yield ())) k).Diverges s :=
  fun h => term_spin_aux h k rfl

theorem diverges_diverge {s : σ} : (diverge : Act σ ε α).Diverges s := diverges_spin

/-! ## The executable reading -/

/-- Continue a search: for each outcome found so far, the outcomes `f` finds from it. The flag
is true when both searches were exhaustive. -/
def collect {X Y : Type} (r : List X × Bool) (f : X → List Y × Bool) : List Y × Bool :=
  (r.1.flatMap (fun x => (f x).1), r.2 && r.1.all (fun x => (f x).2))

theorem mem_collect {X Y : Type} {r : List X × Bool} {f : X → List Y × Bool} {y : Y} :
    y ∈ (collect r f).1 ↔ ∃ x, x ∈ r.1 ∧ y ∈ (f x).1 := by
  simp only [collect, List.mem_flatMap]

theorem collect_exhaustive {X Y : Type} {r : List X × Bool} {f : X → List Y × Bool} :
    (collect r f).2 = true ↔ r.2 = true ∧ ∀ x, x ∈ r.1 → (f x).2 = true := by
  simp only [collect, Bool.and_eq_true, List.all_eq_true]

/-- The search at a choice: every element of a list, or nothing, not exhaustively, for a
predicate. -/
def enumPick {Y : Type} : Dom τ → (τ → List Y × Bool) → List Y × Bool
  | .list xs, f => collect (xs, true) f
  | .pred _, _ => ([], false)

/-- What follows one outcome of a loop body. -/
def loopNext (again cont : γ → σ → List (Out σ ε α) × Bool) :
    Out σ ε (ForInStep γ) → List (Out σ ε α) × Bool
  | .ok (.yield b) s => again b s
  | .ok (.done b) s => cont b s
  | .err e s => ([.err e s], true)

/-- The search through a loop, at most `n` iterations deep. -/
def enumLoop (step : γ → σ → List (Out σ ε (ForInStep γ)) × Bool)
    (cont : γ → σ → List (Out σ ε α) × Bool) : Nat → γ → σ → List (Out σ ε α) × Bool
  | 0, _, _ => ([], false)
  | n + 1, b, s => collect (step b s) (loopNext (fun b' s' => enumLoop step cont n b' s') cont)

/-- The outcomes of `x` from `s` found with loop fuel `n`, in the order of the choices, and
whether the search was exhaustive. It is not when a loop runs out of fuel or a choice is over a
predicate. -/
def enum {σ ε : Type} : {α : Type} → Act σ ε α → Nat → σ → List (Out σ ε α) × Bool
  | _, .pure a, _, s => ([.ok a s], true)
  | _, .get k, n, s => enum (k s) n s
  | _, .set s' k, n, _ => enum k n s'
  | _, .fail e, _, s => ([.err e s], true)
  | _, .pick d k, n, s => enumPick d (fun x => enum (k x) n s)
  | _, .iter b body k, n, s =>
      enumLoop (fun b s => enum (body b) n s) (fun b s => enum (k b) n s) n b s

theorem enumLoop_sound {body : γ → Act σ ε (ForInStep γ)} {k : γ → Act σ ε α}
    {step : γ → σ → List (Out σ ε (ForInStep γ)) × Bool}
    {cont : γ → σ → List (Out σ ε α) × Bool}
    (hs : ∀ b s o, o ∈ (step b s).1 → (body b).Run s o)
    (hc : ∀ b s o, o ∈ (cont b s).1 → (k b).Run s o) :
    ∀ (n : Nat) (b : γ) (s : σ) (o : Out σ ε α),
      o ∈ (enumLoop step cont n b s).1 → (Act.iter b body k).Run s o := by
  intro n
  induction n with
  | zero =>
    intro b s o h
    have h' : o ∈ ([] : List (Out σ ε α)) := h
    cases h'
  | succ n ih =>
    intro b s o h
    have h' : o ∈ (collect (step b s)
        (loopNext (fun b' s' => enumLoop step cont n b' s') cont)).1 := h
    obtain ⟨o1, ho1, ho⟩ := mem_collect.1 h'
    have hr := hs b s o1 ho1
    cases o1 with
    | ok r s1 =>
      cases r with
      | done b' =>
        have ho' : o ∈ (cont b' s1).1 := ho
        exact Run.iterDone hr (hc b' s1 o ho')
      | yield b' =>
        have ho' : o ∈ (enumLoop step cont n b' s1).1 := ho
        exact Run.iterYield hr (ih b' s1 o ho')
    | err e s1 =>
      have ho' : o ∈ [Out.err e s1] := ho
      have ho'' : o = Out.err e s1 := List.mem_singleton.1 ho'
      subst ho''
      exact Run.iterErr hr

theorem enumLoop_complete {body : γ → Act σ ε (ForInStep γ)} {k : γ → Act σ ε α}
    {step : γ → σ → List (Out σ ε (ForInStep γ)) × Bool}
    {cont : γ → σ → List (Out σ ε α) × Bool}
    (hs : ∀ b s, (step b s).2 = true → ∀ o, (body b).Run s o → o ∈ (step b s).1)
    (hc : ∀ b s, (cont b s).2 = true → ∀ o, (k b).Run s o → o ∈ (cont b s).1) :
    ∀ (n : Nat) (b : γ) (s : σ), (enumLoop step cont n b s).2 = true →
      ∀ o, (Act.iter b body k).Run s o → o ∈ (enumLoop step cont n b s).1 := by
  intro n
  induction n with
  | zero =>
    intro b s hfl
    have hfl' : false = true := hfl
    cases hfl'
  | succ n ih =>
    intro b s hfl o hr
    have hfl' : (collect (step b s)
        (loopNext (fun b' s' => enumLoop step cont n b' s') cont)).2 = true := hfl
    obtain ⟨h1, h2⟩ := collect_exhaustive.1 hfl'
    show o ∈ (collect (step b s) (loopNext (fun b' s' => enumLoop step cont n b' s') cont)).1
    apply mem_collect.2
    rcases run_iter.1 hr with ⟨e, s1, hb, ho⟩ | ⟨b', s1, hb, hk⟩ | ⟨b', s1, hb, hk⟩
    · subst ho
      have hmem := hs b s h1 _ hb
      have hlast : Out.err e s1 ∈ [(Out.err e s1 : Out σ ε α)] := List.mem_singleton.2 rfl
      exact ⟨Out.err e s1, hmem, hlast⟩
    · have hmem := hs b s h1 _ hb
      have hfl2 : (cont b' s1).2 = true := h2 _ hmem
      exact ⟨Out.ok (ForInStep.done b') s1, hmem, hc b' s1 hfl2 o hk⟩
    · have hmem := hs b s h1 _ hb
      have hfl2 : (enumLoop step cont n b' s1).2 = true := h2 _ hmem
      exact ⟨Out.ok (ForInStep.yield b') s1, hmem, ih b' s1 hfl2 o hk⟩

theorem enumLoop_term {body : γ → Act σ ε (ForInStep γ)} {k : γ → Act σ ε α}
    {step : γ → σ → List (Out σ ε (ForInStep γ)) × Bool}
    {cont : γ → σ → List (Out σ ε α) × Bool}
    (hs : ∀ b s, (step b s).2 = true → ∀ o, (body b).Run s o → o ∈ (step b s).1)
    (hst : ∀ b s, (step b s).2 = true → (body b).Term s)
    (hct : ∀ b s, (cont b s).2 = true → (k b).Term s) :
    ∀ (n : Nat) (b : γ) (s : σ), (enumLoop step cont n b s).2 = true →
      (Act.iter b body k).Term s := by
  intro n
  induction n with
  | zero =>
    intro b s hfl
    have hfl' : false = true := hfl
    cases hfl'
  | succ n ih =>
    intro b s hfl
    have hfl' : (collect (step b s)
        (loopNext (fun b' s' => enumLoop step cont n b' s') cont)).2 = true := hfl
    obtain ⟨h1, h2⟩ := collect_exhaustive.1 hfl'
    refine Term.iter (hst b s h1) ?_ ?_
    · intro b' s1 hb
      have hfl2 : (enumLoop step cont n b' s1).2 = true := h2 _ (hs b s h1 _ hb)
      exact ih b' s1 hfl2
    · intro b' s1 hb
      have hfl2 : (cont b' s1).2 = true := h2 _ (hs b s h1 _ hb)
      exact hct b' s1 hfl2

/-- **Execution is sound.** Every outcome the enumerator lists is an outcome of `Run`, with
any fuel. -/
theorem enum_sound : ∀ {α : Type} (x : Act σ ε α) (n : Nat) (s : σ) (o : Out σ ε α),
    o ∈ (x.enum n s).1 → x.Run s o := by
  intro α x
  induction x with
  | pure a =>
    intro n s o h
    have h' : o ∈ [Out.ok a s] := h
    have h'' : o = Out.ok a s := List.mem_singleton.1 h'
    subst h''
    exact Run.pure
  | get k ih =>
    intro n s o h
    exact Run.get (ih s n s o h)
  | set s' k ih =>
    intro n s o h
    exact Run.set (ih n s' o h)
  | fail e =>
    intro n s o h
    have h' : o ∈ [Out.err e s] := h
    have h'' : o = Out.err e s := List.mem_singleton.1 h'
    subst h''
    exact Run.fail
  | pick d k ih =>
    intro n s o h
    cases d with
    | list xs =>
      have h' : o ∈ (collect (xs, true) (fun x => enum (k x) n s)).1 := h
      obtain ⟨x, hx, ho⟩ := mem_collect.1 h'
      exact Run.pick x hx (ih x n s o ho)
    | pred p =>
      have h' : o ∈ ([] : List (Out σ ε _)) := h
      cases h'
  | iter b body k ihb ihk =>
    intro n s o h
    exact enumLoop_sound (step := fun b s => enum (body b) n s)
      (cont := fun b s => enum (k b) n s)
      (fun b s o ho => ihb b n s o ho) (fun b s o ho => ihk b n s o ho) n b s o h

/-- **Execution is complete up to exhaustion.** When the flag is set, the enumerator lists
every outcome of `Run`. -/
theorem enum_complete : ∀ {α : Type} (x : Act σ ε α) (n : Nat) (s : σ),
    (x.enum n s).2 = true → ∀ o, x.Run s o → o ∈ (x.enum n s).1 := by
  intro α x
  induction x with
  | pure a =>
    intro n s _ o hr
    have ho := run_pure.1 hr
    subst ho
    have h : Out.ok a s ∈ [(Out.ok a s : Out σ ε _)] := List.mem_singleton.2 rfl
    exact h
  | get k ih =>
    intro n s hfl o hr
    exact ih s n s hfl o (run_get.1 hr)
  | set s' k ih =>
    intro n s hfl o hr
    exact ih n s' hfl o (run_set.1 hr)
  | fail e =>
    intro n s _ o hr
    have ho := run_fail.1 hr
    subst ho
    have h : Out.err e s ∈ [(Out.err e s : Out σ ε _)] := List.mem_singleton.2 rfl
    exact h
  | pick d k ih =>
    intro n s hfl o hr
    cases d with
    | list xs =>
      have hfl' : (collect (xs, true) (fun x => enum (k x) n s)).2 = true := hfl
      obtain ⟨_, h2⟩ := collect_exhaustive.1 hfl'
      obtain ⟨x, hx, hrx⟩ := run_pick.1 hr
      have hx' : x ∈ xs := hx
      show o ∈ (collect (xs, true) (fun x => enum (k x) n s)).1
      exact mem_collect.2 ⟨x, hx', ih x n s (h2 x hx') o hrx⟩
    | pred p =>
      have hfl' : false = true := hfl
      cases hfl'
  | iter b body k ihb ihk =>
    intro n s hfl o hr
    exact enumLoop_complete (step := fun b s => enum (body b) n s)
      (cont := fun b s => enum (k b) n s)
      (fun b s hf o ho => ihb b n s hf o ho) (fun b s hf o ho => ihk b n s hf o ho)
      n b s hfl o hr

/-- With the flag set, the enumerator lists exactly the outcomes of `Run`. -/
theorem mem_enum (x : Act σ ε α) (n : Nat) (s : σ) (h : (x.enum n s).2 = true)
    (o : Out σ ε α) : o ∈ (x.enum n s).1 ↔ x.Run s o :=
  ⟨enum_sound x n s o, enum_complete x n s h o⟩

/-- An exhaustive search is a proof of termination: with the flag set, no run diverges. -/
theorem enum_term : ∀ {α : Type} (x : Act σ ε α) (n : Nat) (s : σ),
    (x.enum n s).2 = true → x.Term s := by
  intro α x
  induction x with
  | pure a => intro n s _; exact Term.pure
  | get k ih => intro n s hfl; exact Term.get (ih s n s hfl)
  | set s' k ih => intro n s hfl; exact Term.set (ih n s' hfl)
  | fail e => intro n s _; exact Term.fail
  | pick d k ih =>
    intro n s hfl
    cases d with
    | list xs =>
      have hfl' : (collect (xs, true) (fun x => enum (k x) n s)).2 = true := hfl
      obtain ⟨_, h2⟩ := collect_exhaustive.1 hfl'
      exact Term.pick (fun x hx => ih x n s (h2 x hx))
    | pred p =>
      have hfl' : false = true := hfl
      cases hfl'
  | iter b body k ihb ihk =>
    intro n s hfl
    exact enumLoop_term (step := fun b s => enum (body b) n s)
      (cont := fun b s => enum (k b) n s)
      (fun b s hf o ho => enum_complete (body b) n s hf o ho)
      (fun b s hf => ihb b n s hf) (fun b s hf => ihk b n s hf) n b s hfl

/-! ## Weakest preconditions -/

/-- Demonic weakest precondition, partial correctness: every finite run ends in an outcome
that satisfies the postcondition. Blocked and divergent runs impose nothing. -/
def wp (x : Act σ ε α) (Q : α → σ → Prop) (E : ε → σ → Prop) (s : σ) : Prop :=
  ∀ o, x.Run s o → o.post Q E

/-- Angelic weakest precondition: some finite run ends in an outcome that satisfies the
postcondition. -/
def wpA (x : Act σ ε α) (Q : α → σ → Prop) (E : ε → σ → Prop) (s : σ) : Prop :=
  ∃ o, x.Run s o ∧ o.post Q E

/-- Demonic weakest precondition, total correctness: every run is finite, none reaches an
empty choice, and every outcome satisfies the postcondition. -/
def wpT (x : Act σ ε α) (Q : α → σ → Prop) (E : ε → σ → Prop) (s : σ) : Prop :=
  x.Term s ∧ ¬ x.Blocks s ∧ x.wp Q E s

/-- Demonic weakest precondition with one postcondition for each way a run can end: `Q` for a
result, `E` for an error, `B` for an empty choice, `D` for divergence. -/
def wpG (x : Act σ ε α) (Q : α → σ → Prop) (E : ε → σ → Prop) (B D : Prop) (s : σ) : Prop :=
  x.wp Q E s ∧ (x.Blocks s → B) ∧ (x.Diverges s → D)

/-- A Hoare triple `{P} x {Q | E}`, partial correctness. With `E = fun _ _ => False` it also
says `x` cannot fail from `P`. -/
def Triple (P : σ → Prop) (x : Act σ ε α) (Q : α → σ → Prop) (E : ε → σ → Prop) : Prop :=
  ∀ s, P s → x.wp Q E s

/-- A Hoare triple for total correctness. -/
def TripleT (P : σ → Prop) (x : Act σ ε α) (Q : α → σ → Prop) (E : ε → σ → Prop) : Prop :=
  ∀ s, P s → x.wpT Q E s

section wp
variable {Q : β → σ → Prop} {E : ε → σ → Prop} {s : σ}

@[simp] theorem wp_pure {b : β} : (Act.pure b : Act σ ε β).wp Q E s ↔ Q b s := by
  simp only [wp, run_pure]
  exact ⟨fun h => h _ rfl, fun h o ho => ho ▸ h⟩

@[simp] theorem wp_get {k : σ → Act σ ε β} : (Act.get k).wp Q E s ↔ (k s).wp Q E s := by
  simp only [wp, run_get]

@[simp] theorem wp_set {k : Act σ ε β} {s' : σ} : (Act.set s' k).wp Q E s ↔ k.wp Q E s' := by
  simp only [wp, run_set]

@[simp] theorem wp_fail {e : ε} : (Act.fail e : Act σ ε β).wp Q E s ↔ E e s := by
  simp only [wp, run_fail]
  exact ⟨fun h => h _ rfl, fun h o ho => ho ▸ h⟩

@[simp] theorem wp_pick {d : Dom τ} {k : τ → Act σ ε β} :
    (Act.pick d k).wp Q E s ↔ ∀ x, d.Mem x → (k x).wp Q E s := by
  constructor
  · intro h x hx o ho; exact h o (Run.pick x hx ho)
  · intro h o ho
    obtain ⟨x, hx, hr⟩ := run_pick.1 ho
    exact h x hx o hr

@[simp] theorem wp_choose {xs : List τ} {k : τ → Act σ ε β} :
    (Act.choose xs k).wp Q E s ↔ ∀ x, x ∈ xs → (k x).wp Q E s := wp_pick

@[simp] theorem wp_bind {x : Act σ ε α} {f : α → Act σ ε β} :
    (bind x f).wp Q E s ↔ x.wp (fun a s' => (f a).wp Q E s') E s := by
  constructor
  · intro h o hx
    cases o with
    | ok a s' =>
      intro o' hf
      exact h o' ((run_bind x f s o').2 (Or.inl ⟨a, s', hx, hf⟩))
    | err e s' =>
      exact h (.err e s') ((run_bind x f s _).2 (Or.inr ⟨e, s', hx, rfl⟩))
  · intro h o hr
    rcases (run_bind x f s o).1 hr with ⟨a, s', hx, hf⟩ | ⟨e, s', hx, rfl⟩
    · exact h (.ok a s') hx o hf
    · exact h (.err e s') hx

@[simp] theorem wp_modify {f : σ → σ} {Q : Unit → σ → Prop} :
    (modify f : Act σ ε Unit).wp Q E s ↔ Q () (f s) := by
  simp only [modify, wp_get, wp_set, wp_pure]

@[simp] theorem wp_assume {c : Prop} [Decidable c] {Q : Unit → σ → Prop} :
    (assume c : Act σ ε Unit).wp Q E s ↔ (c → Q () s) := by
  by_cases h : c <;> simp [assume, h]

theorem wp_mono {x : Act σ ε β} {Q Q' : β → σ → Prop} {E E' : ε → σ → Prop}
    (hQ : ∀ b t, Q b t → Q' b t) (hE : ∀ e t, E e t → E' e t) :
    x.wp Q E s → x.wp Q' E' s := by
  intro h o ho
  have := h o ho
  cases o with
  | ok b t => exact hQ b t this
  | err e t => exact hE e t this

/-- The fixpoint equation of a loop: its `wp` is the body's, with the loop again after
`.yield` and the continuation after `.done`. -/
theorem wp_iter {b : γ} {body : γ → Act σ ε (ForInStep γ)} {k : γ → Act σ ε β} :
    (Act.iter b body k).wp Q E s ↔
      (body b).wp (stepPost (fun b' s' => (Act.iter b' body k).wp Q E s')
        (fun b' s' => (k b').wp Q E s')) E s := by
  constructor
  · intro h o ho
    cases o with
    | ok r s' =>
      cases r with
      | done b' =>
        intro o' ho'
        exact h o' (Run.iterDone ho ho')
      | yield b' =>
        intro o' ho'
        exact h o' (Run.iterYield ho ho')
    | err e s' => exact h _ (Run.iterErr ho)
  · intro h o ho
    rcases run_iter.1 ho with ⟨e, s', hb, ho'⟩ | ⟨b', s', hb, hk⟩ | ⟨b', s', hb, hk⟩
    · subst ho'
      exact h _ hb
    · exact h _ hb o hk
    · exact h _ hb o hk

/-- **Loop invariant rule** (partial correctness): an invariant the body re-establishes on
`.yield`, and from which `.done` gives the continuation's precondition. No measure is needed. -/
theorem wp_iter_inv {body : γ → Act σ ε (ForInStep γ)} {k : γ → Act σ ε β}
    {I : γ → σ → Prop}
    (hstep : ∀ b s, I b s →
      (body b).wp (stepPost I (fun b' s' => (k b').wp Q E s')) E s)
    {b : γ} (hI : I b s) : (Act.iter b body k).wp Q E s := by
  intro o ho
  refine run_iter_induction (C := fun b s => I b s → o.post Q E) ?_ ?_ ?_ ho hI
  · intro b s e s' hb hoe hI
    subst hoe
    exact hstep b s hI _ hb
  · intro b s b' s' hb hk hI
    exact hstep b s hI _ hb o hk
  · intro b s b' s' hb _ hC hI
    exact hC (hstep b s hI _ hb)

end wp

section wpA
variable {Q : β → σ → Prop} {E : ε → σ → Prop} {s : σ}

@[simp] theorem wpA_pure {b : β} : (Act.pure b : Act σ ε β).wpA Q E s ↔ Q b s := by
  simp only [wpA, run_pure]
  exact ⟨fun ⟨_, ho, hp⟩ => by subst ho; exact hp, fun h => ⟨_, rfl, h⟩⟩

@[simp] theorem wpA_get {k : σ → Act σ ε β} : (Act.get k).wpA Q E s ↔ (k s).wpA Q E s := by
  simp only [wpA, run_get]

@[simp] theorem wpA_set {k : Act σ ε β} {s' : σ} :
    (Act.set s' k).wpA Q E s ↔ k.wpA Q E s' := by
  simp only [wpA, run_set]

@[simp] theorem wpA_fail {e : ε} : (Act.fail e : Act σ ε β).wpA Q E s ↔ E e s := by
  simp only [wpA, run_fail]
  exact ⟨fun ⟨_, ho, hp⟩ => by subst ho; exact hp, fun h => ⟨_, rfl, h⟩⟩

@[simp] theorem wpA_pick {d : Dom τ} {k : τ → Act σ ε β} :
    (Act.pick d k).wpA Q E s ↔ ∃ x, d.Mem x ∧ (k x).wpA Q E s := by
  constructor
  · rintro ⟨o, ho, hp⟩
    obtain ⟨x, hx, hr⟩ := run_pick.1 ho
    exact ⟨x, hx, o, hr, hp⟩
  · rintro ⟨x, hx, o, ho, hp⟩; exact ⟨o, Run.pick x hx ho, hp⟩

@[simp] theorem wpA_choose {xs : List τ} {k : τ → Act σ ε β} :
    (Act.choose xs k).wpA Q E s ↔ ∃ x, x ∈ xs ∧ (k x).wpA Q E s := wpA_pick

@[simp] theorem wpA_bind {x : Act σ ε α} {f : α → Act σ ε β} :
    (bind x f).wpA Q E s ↔ x.wpA (fun a s' => (f a).wpA Q E s') E s := by
  constructor
  · rintro ⟨o, hr, hp⟩
    rcases (run_bind x f s o).1 hr with ⟨a, s', hx, hf⟩ | ⟨e, s', hx, rfl⟩
    · exact ⟨.ok a s', hx, o, hf, hp⟩
    · exact ⟨.err e s', hx, hp⟩
  · rintro ⟨o, hx, hp⟩
    cases o with
    | ok a s' =>
      obtain ⟨o', hf, hp'⟩ := hp
      exact ⟨o', (run_bind x f s o').2 (Or.inl ⟨a, s', hx, hf⟩), hp'⟩
    | err e s' =>
      exact ⟨.err e s', (run_bind x f s _).2 (Or.inr ⟨e, s', hx, rfl⟩), hp⟩

@[simp] theorem wpA_modify {f : σ → σ} {Q : Unit → σ → Prop} :
    (modify f : Act σ ε Unit).wpA Q E s ↔ Q () (f s) := by
  simp only [modify, wpA_get, wpA_set, wpA_pure]

@[simp] theorem wpA_assume {c : Prop} [Decidable c] {Q : Unit → σ → Prop} :
    (assume c : Act σ ε Unit).wpA Q E s ↔ (c ∧ Q () s) := by
  by_cases h : c <;> simp [assume, h]

theorem wpA_mono {x : Act σ ε β} {Q Q' : β → σ → Prop} {E E' : ε → σ → Prop}
    (hQ : ∀ b t, Q b t → Q' b t) (hE : ∀ e t, E e t → E' e t) :
    x.wpA Q E s → x.wpA Q' E' s := by
  rintro ⟨o, ho, hp⟩
  cases o with
  | ok b t => exact ⟨.ok b t, ho, hQ b t hp⟩
  | err e t => exact ⟨.err e t, ho, hE e t hp⟩

/-- The fixpoint equation of a loop, angelic. -/
theorem wpA_iter {b : γ} {body : γ → Act σ ε (ForInStep γ)} {k : γ → Act σ ε β} :
    (Act.iter b body k).wpA Q E s ↔
      (body b).wpA (stepPost (fun b' s' => (Act.iter b' body k).wpA Q E s')
        (fun b' s' => (k b').wpA Q E s')) E s := by
  constructor
  · rintro ⟨o, ho, hp⟩
    rcases run_iter.1 ho with ⟨e, s', hb, ho'⟩ | ⟨b', s', hb, hk⟩ | ⟨b', s', hb, hk⟩
    · subst ho'
      exact ⟨.err e s', hb, hp⟩
    · exact ⟨.ok (.done b') s', hb, o, hk, hp⟩
    · exact ⟨.ok (.yield b') s', hb, o, hk, hp⟩
  · rintro ⟨o1, hb, hp⟩
    cases o1 with
    | ok r s' =>
      cases r with
      | done b' =>
        obtain ⟨o, hk, hq⟩ := hp
        exact ⟨o, Run.iterDone hb hk, hq⟩
      | yield b' =>
        obtain ⟨o, hk, hq⟩ := hp
        exact ⟨o, Run.iterYield hb hk, hq⟩
    | err e s' => exact ⟨.err e s', Run.iterErr hb, hp⟩

/-- Demonic and angelic preconditions are dual. Divergent and blocked runs count for the
demonic side and against the angelic one. -/
theorem wp_iff_not_wpA {x : Act σ ε β} :
    x.wp Q E s ↔ ¬ x.wpA (fun b t => ¬ Q b t) (fun e t => ¬ E e t) s := by
  constructor
  · rintro h ⟨o, ho, hn⟩
    have := h o ho
    cases o with
    | ok b t => exact hn this
    | err e t => exact hn this
  · intro h o ho
    cases o with
    | ok b t => exact Classical.byContradiction fun hn => h ⟨.ok b t, ho, hn⟩
    | err e t => exact Classical.byContradiction fun hn => h ⟨.err e t, ho, hn⟩

end wpA

section wpT
variable {Q : β → σ → Prop} {E : ε → σ → Prop} {s : σ}

theorem wpT_pure {b : β} : (Act.pure b : Act σ ε β).wpT Q E s ↔ Q b s :=
  ⟨fun h => wp_pure.1 h.2.2, fun h => ⟨Term.pure, not_blocks_pure, wp_pure.2 h⟩⟩

theorem wpT_fail {e : ε} : (Act.fail e : Act σ ε β).wpT Q E s ↔ E e s :=
  ⟨fun h => wp_fail.1 h.2.2, fun h => ⟨Term.fail, not_blocks_fail, wp_fail.2 h⟩⟩

theorem wpT_get {k : σ → Act σ ε β} : (Act.get k).wpT Q E s ↔ (k s).wpT Q E s :=
  ⟨fun h => ⟨term_get.1 h.1, fun hb => h.2.1 (Blocks.get hb), wp_get.1 h.2.2⟩,
   fun h => ⟨Term.get h.1, fun hb => h.2.1 (blocks_get.1 hb), wp_get.2 h.2.2⟩⟩

theorem wpT_set {k : Act σ ε β} {s' : σ} : (Act.set s' k).wpT Q E s ↔ k.wpT Q E s' :=
  ⟨fun h => ⟨term_set.1 h.1, fun hb => h.2.1 (Blocks.set hb), wp_set.1 h.2.2⟩,
   fun h => ⟨Term.set h.1, fun hb => h.2.1 (blocks_set.1 hb), wp_set.2 h.2.2⟩⟩

/-- Total correctness asks a choice for a candidate; partial correctness (`wp_pick`) does
not. -/
theorem wpT_pick {d : Dom τ} {k : τ → Act σ ε β} :
    (Act.pick d k).wpT Q E s ↔ (∃ x, d.Mem x) ∧ ∀ x, d.Mem x → (k x).wpT Q E s := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨Classical.byContradiction fun hne =>
      h2 (Blocks.empty fun x hx => hne ⟨x, hx⟩), fun x hx => ?_⟩
    exact ⟨term_pick.1 h1 x hx, fun hb => h2 (Blocks.pick x hx hb), wp_pick.1 h3 x hx⟩
  · rintro ⟨⟨x0, hx0⟩, h⟩
    refine ⟨Term.pick fun x hx => (h x hx).1, ?_, wp_pick.2 fun x hx => (h x hx).2.2⟩
    intro hb
    rcases blocks_pick.1 hb with he | ⟨x, hx, hbx⟩
    · exact he x0 hx0
    · exact (h x hx).2.1 hbx

theorem wpT_mono {x : Act σ ε β} {Q Q' : β → σ → Prop} {E E' : ε → σ → Prop}
    (hQ : ∀ b t, Q b t → Q' b t) (hE : ∀ e t, E e t → E' e t) :
    x.wpT Q E s → x.wpT Q' E' s :=
  fun h => ⟨h.1, h.2.1, wp_mono hQ hE h.2.2⟩

/-- The fixpoint equation of a loop, total correctness. -/
theorem wpT_iter {b : γ} {body : γ → Act σ ε (ForInStep γ)} {k : γ → Act σ ε β} :
    (Act.iter b body k).wpT Q E s ↔
      (body b).wpT (stepPost (fun b' s' => (Act.iter b' body k).wpT Q E s')
        (fun b' s' => (k b').wpT Q E s')) E s := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨hb, hy, hd⟩ := term_iter.1 h1
    refine ⟨hb, fun hbl => h2 (Blocks.iterBody hbl), ?_⟩
    intro o ho
    cases o with
    | ok r s' =>
      cases r with
      | done b' =>
        have hgoal : (k b').wpT Q E s' :=
          ⟨hd b' s' ho, fun hbl => h2 (Blocks.iterDone ho hbl),
            fun o' ho' => h3 o' (Run.iterDone ho ho')⟩
        exact hgoal
      | yield b' =>
        have hgoal : (Act.iter b' body k).wpT Q E s' :=
          ⟨hy b' s' ho, fun hbl => h2 (Blocks.iterYield ho hbl),
            fun o' ho' => h3 o' (Run.iterYield ho ho')⟩
        exact hgoal
    | err e s' => exact h3 _ (Run.iterErr ho)
  · rintro ⟨hb, hnb, hw⟩
    have hY : ∀ b' s', (body b).Run s (.ok (.yield b') s') →
        (Act.iter b' body k).wpT Q E s' := fun b' s' hr => hw _ hr
    have hD : ∀ b' s', (body b).Run s (.ok (.done b') s') → (k b').wpT Q E s' :=
      fun b' s' hr => hw _ hr
    refine ⟨Term.iter hb (fun b' s' hr => (hY b' s' hr).1) (fun b' s' hr => (hD b' s' hr).1),
      ?_, ?_⟩
    · intro hbl
      rcases blocks_iter.1 hbl with h | ⟨b', s', hr, hk⟩ | ⟨b', s', hr, hk⟩
      · exact hnb h
      · exact (hD b' s' hr).2.1 hk
      · exact (hY b' s' hr).2.1 hk
    · intro o ho
      rcases run_iter.1 ho with ⟨e, s', hr, ho'⟩ | ⟨b', s', hr, hk⟩ | ⟨b', s', hr, hk⟩
      · subst ho'
        exact hw _ hr
      · exact (hD b' s' hr).2.2 o hk
      · exact (hY b' s' hr).2.2 o hk

/-- **Loop rule for total correctness**: an invariant and a measure in `Nat` that every
`.yield` decreases. Sound, and not complete: with a choice over an infinite type a loop can
terminate on every run and have no such measure (`Velvet.wp_false_incomplete`). -/
theorem wpT_iter_measure {body : γ → Act σ ε (ForInStep γ)} {k : γ → Act σ ε β}
    {I : γ → σ → Prop} {m : γ → Nat}
    (hstep : ∀ b s, I b s →
      (body b).wpT (stepPost (fun b' s' => I b' s' ∧ m b' < m b)
        (fun b' s' => (k b').wpT Q E s')) E s)
    {b : γ} (hI : I b s) : (Act.iter b body k).wpT Q E s := by
  have key : ∀ (n : Nat) (b : γ) (s : σ), m b < n → I b s →
      (Act.iter b body k).wpT Q E s := by
    intro n
    induction n with
    | zero => intro b s hlt _; exact absurd hlt (Nat.not_lt_zero _)
    | succ n ih =>
      intro b s hlt hI
      refine wpT_iter.2 (wpT_mono ?_ (fun _ _ h => h) (hstep b s hI))
      intro r t hr
      cases r with
      | done b' => exact hr
      | yield b' =>
        have hr' : I b' t ∧ m b' < m b := hr
        have hgoal : (Act.iter b' body k).wpT Q E t :=
          ih b' t (Nat.lt_of_lt_of_le hr'.2 (Nat.le_of_lt_succ hlt)) hr'.1
        exact hgoal
  exact key (m b + 1) b s (Nat.lt_succ_self _) hI

theorem wpT_iff_wpG {x : Act σ ε β} : x.wpT Q E s ↔ x.wpG Q E False False s :=
  ⟨fun h => ⟨h.2.2, h.2.1, fun hd => hd h.1⟩,
   fun h => ⟨Classical.byContradiction h.2.2, h.2.1, h.1⟩⟩

theorem wpG_true_iff_wp {x : Act σ ε β} : x.wpG Q E True True s ↔ x.wp Q E s :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ => True.intro, fun _ => True.intro⟩⟩

/-- Total correctness implies partial correctness. The converse fails on `diverge` and on
`assume False`. -/
theorem wpT_wp {x : Act σ ε β} (h : x.wpT Q E s) : x.wp Q E s := h.2.2

end wpT

/-! ## The bridge to two-state relations -/

/-- The transition relation of an action: some run from `s` ends well in `s'`. A run that
fails, blocks or diverges is no transition. -/
def toTransition (x : Act σ ε α) (s s' : σ) : Prop := ∃ a, x.Run s (.ok a s')

/-- Some run from `s` fails. -/
def Errs (x : Act σ ε α) (s : σ) : Prop := ∃ e s', x.Run s (.err e s')

/-- `toTransition` is an angelic triple from `s` to `s'` in which errors count as failure.
Veil's `VeilM.toTransition` is the same triple over Loom's monads, and `Veil.toTransition_iff`
proves the two equal on a transcription. -/
theorem toTransition_iff_wpA {x : Act σ ε α} {s s' : σ} :
    x.toTransition s s' ↔ x.wpA (fun _ t => t = s') (fun _ _ => False) s := by
  constructor
  · rintro ⟨a, h⟩; exact ⟨.ok a s', h, rfl⟩
  · rintro ⟨o, h, hp⟩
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
  rintro ⟨e, s', he⟩
  exact h s hP _ he

/-- A total triple also rules out empty choices and divergence. -/
theorem tripleT_safe {P : σ → Prop} {Q : α → σ → Prop} {x : Act σ ε α}
    (h : TripleT P x Q (fun _ _ => False)) {s : σ} (hP : P s) :
    ¬ x.Errs s ∧ ¬ x.Blocks s ∧ ¬ x.Diverges s :=
  ⟨triple_noErr (fun s hs => (h s hs).2.2) hP, (h s hP).2.1, fun hd => hd (h s hP).1⟩

/-- Enabledness is an angelic precondition. -/
theorem enabled_iff_wpA {x : Act σ ε α} {s : σ} :
    (∃ s', x.toTransition s s') ↔ x.wpA (fun _ _ => True) (fun _ _ => False) s := by
  constructor
  · rintro ⟨s', a, h⟩; exact ⟨.ok a s', h, trivial⟩
  · rintro ⟨o, h, hp⟩
    cases o with
    | ok a t => exact ⟨t, a, h⟩
    | err e t => exact False.elim hp

/-- A divergent action has no transition and no error: it is invisible to `toTransition`. -/
theorem diverge_silent {s : σ} :
    (¬ ∃ s', (diverge : Act σ ε α).toTransition s s') ∧ ¬ (diverge : Act σ ε α).Errs s ∧
      (diverge : Act σ ε α).Diverges s := by
  refine ⟨?_, ?_, diverges_diverge⟩
  · rintro ⟨s', a, h⟩; exact not_run_diverge h
  · rintro ⟨e, s', h⟩; exact not_run_diverge h

end Act

end Composed
