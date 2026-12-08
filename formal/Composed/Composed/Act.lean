/-!
# The step layer: actions as programs, and their four readings

An action is a program in `Act σ ε α`: it reads and writes a state `σ`, chooses
nondeterministically from finite lists, and can fail with an error `ε`. A guard is a choice
from an empty list, so a disabled action has no outcome; a failure is an outcome, and reaching
it is a safety violation (Typed TLA's runtime errors, Veil's `assert`, Velvet's `none`).

Each action has four readings, and the theorems in this file tie them together:

* `Run x s o`: the big-step relation, the meaning of the action;
* `enum x s`: the list of all outcomes, the executable reference (`mem_enum`);
* `wp x Q E s`: the demonic weakest precondition, for proofs;
* `wpA x Q E s`: the angelic weakest precondition, for enabledness and transitions.

`wp` and `wpA` are defined from `Run`, so they agree with it by definition; what this file
proves is that they can be computed by the syntax of the action (`wp_bind`, `wp_choose`, ...).
`toTransition` is the two-state relation the temporal layer sees, and `triple_preserves` is the
bridge: a Hoare triple about the program is a fact about the relation.

Loops and choice over arbitrary types (Velvet's `pickCont`) are not in this core yet (F0013).
-/

namespace Composed

/-- A step program over state `σ`, errors `ε` and result `α`. -/
inductive Act (σ ε α : Type) : Type 1 where
  /-- Return `a`. -/
  | pure (a : α) : Act σ ε α
  /-- Read the state. -/
  | get (k : σ → Act σ ε α) : Act σ ε α
  /-- Replace the state with `s`, then continue. -/
  | set (s : σ) (k : Act σ ε α) : Act σ ε α
  /-- Fail with error `e`; the run ends here. -/
  | fail (e : ε) : Act σ ε α
  /-- Choose any element of `xs`; with `xs = []` there is no outcome (a guard). -/
  | choose {τ : Type} (xs : List τ) (k : τ → Act σ ε α) : Act σ ε α

/-- The outcome of one run: a result and final state, or an error and the state it was
raised in. -/
inductive Out (σ ε α : Type) where
  | ok (a : α) (s : σ) : Out σ ε α
  | err (e : ε) (s : σ) : Out σ ε α

/-- A postcondition `Q` for results and `E` for errors, read on an outcome. -/
def Out.post {σ ε α : Type} (Q : α → σ → Prop) (E : ε → σ → Prop) : Out σ ε α → Prop
  | .ok a s => Q a s
  | .err e s => E e s

namespace Act

variable {σ ε α β τ : Type}

/-- Sequential composition. -/
def bind : Act σ ε α → (α → Act σ ε β) → Act σ ε β
  | .pure a, f => f a
  | .get k, f => .get (fun s => bind (k s) f)
  | .set s k, f => .set s (bind k f)
  | .fail e, _ => .fail e
  | .choose xs k, f => .choose xs (fun x => bind (k x) f)

instance : Monad (Act σ ε) where
  pure a := .pure a
  bind := bind

@[simp] theorem bind_eq (x : Act σ ε α) (f : α → Act σ ε β) : (x >>= f) = bind x f := rfl
@[simp] theorem pure_eq (a : α) : (Pure.pure a : Act σ ε α) = .pure a := rfl

/-- Read the state. -/
def read : Act σ ε σ := .get (fun s => .pure s)
/-- Overwrite the state. -/
def write (s : σ) : Act σ ε Unit := .set s (.pure ())
/-- Apply `f` to the state. -/
def modify (f : σ → σ) : Act σ ε Unit := .get (fun s => .set (f s) (.pure ()))
/-- Continue only if `c` holds; otherwise there is no outcome. -/
def assume (c : Prop) [Decidable c] : Act σ ε Unit :=
  .choose (if c then [()] else []) (fun _ => .pure ())
/-- Choose an element of `xs`. -/
def oneOf (xs : List τ) : Act σ ε τ := .choose xs (fun x => .pure x)

/-! ## The relation -/

/-- Big-step semantics: `Run x s o` when some run of `x` from `s` ends in `o`. -/
def Run : Act σ ε α → σ → Out σ ε α → Prop
  | .pure a, s, o => o = .ok a s
  | .get k, s, o => Run (k s) s o
  | .set s' k, _, o => Run k s' o
  | .fail e, s, o => o = .err e s
  | .choose xs k, s, o => ∃ x, x ∈ xs ∧ Run (k x) s o

@[simp] theorem run_pure {a : α} {s : σ} {o : Out σ ε α} :
    (Act.pure a : Act σ ε α).Run s o ↔ o = .ok a s := by simp only [Run]
@[simp] theorem run_get {k : σ → Act σ ε α} {s : σ} {o : Out σ ε α} :
    (Act.get k).Run s o ↔ (k s).Run s o := by simp only [Run]
@[simp] theorem run_set {k : Act σ ε α} {s s' : σ} {o : Out σ ε α} :
    (Act.set s' k).Run s o ↔ k.Run s' o := by simp only [Run]
@[simp] theorem run_fail {e : ε} {s : σ} {o : Out σ ε α} :
    (Act.fail e : Act σ ε α).Run s o ↔ o = .err e s := by simp only [Run]
@[simp] theorem run_choose {xs : List τ} {k : τ → Act σ ε α} {s : σ} {o : Out σ ε α} :
    (Act.choose xs k).Run s o ↔ ∃ x, x ∈ xs ∧ (k x).Run s o := by simp only [Run]

/-- Runs of a sequence: a run of `x` that ends well, followed by a run of `f`, or a run of `x`
that fails. -/
theorem run_bind (x : Act σ ε α) (f : α → Act σ ε β) (s : σ) (o : Out σ ε β) :
    (bind x f).Run s o ↔
      (∃ a s', x.Run s (.ok a s') ∧ (f a).Run s' o) ∨
      (∃ e s', x.Run s (.err e s') ∧ o = .err e s') := by
  induction x generalizing s with
  | pure a =>
    simp only [bind, run_pure]
    constructor
    · intro h; exact Or.inl ⟨a, s, rfl, h⟩
    · rintro (⟨a', s', h1, h2⟩ | ⟨e, s', h1, _⟩)
      · cases h1; exact h2
      · cases h1
  | get k ih =>
    simp only [bind, run_get]
    exact ih s s
  | set s' k ih =>
    simp only [bind, run_set]
    exact ih s'
  | fail e =>
    simp only [bind, run_fail]
    constructor
    · intro h; exact Or.inr ⟨e, s, rfl, h⟩
    · rintro (⟨a, s', h1, _⟩ | ⟨e', s', h1, h2⟩)
      · cases h1
      · cases h1; exact h2
  | choose xs k ih =>
    simp only [bind, run_choose]
    constructor
    · rintro ⟨x, hx, h⟩
      rcases (ih x s).1 h with ⟨a, s', h1, h2⟩ | ⟨e, s', h1, h2⟩
      · exact Or.inl ⟨a, s', ⟨x, hx, h1⟩, h2⟩
      · exact Or.inr ⟨e, s', ⟨x, hx, h1⟩, h2⟩
    · rintro (⟨a, s', ⟨x, hx, h1⟩, h2⟩ | ⟨e, s', ⟨x, hx, h1⟩, h2⟩)
      · exact ⟨x, hx, (ih x s).2 (Or.inl ⟨a, s', h1, h2⟩)⟩
      · exact ⟨x, hx, (ih x s).2 (Or.inr ⟨e, s', h1, h2⟩)⟩

/-! ## The executable reading -/

/-- Every outcome of a run, in the order of the choices. -/
def enum : Act σ ε α → σ → List (Out σ ε α)
  | .pure a, s => [.ok a s]
  | .get k, s => enum (k s) s
  | .set s' k, _ => enum k s'
  | .fail e, s => [.err e s]
  | .choose xs k, s => xs.flatMap (fun x => enum (k x) s)

/-- **Execution is the relation.** The enumerator lists exactly the outcomes of `Run`; this
is the link Veil leaves unproved (`Semantics/Theorems.lean:221-253` at b1128cc). -/
theorem mem_enum (x : Act σ ε α) (s : σ) (o : Out σ ε α) : o ∈ x.enum s ↔ x.Run s o := by
  induction x generalizing s with
  | pure a => simp only [enum, run_pure, List.mem_singleton]
  | get k ih => simp only [enum, run_get]; exact ih s s
  | set s' k ih => simp only [enum, run_set]; exact ih s'
  | fail e => simp only [enum, run_fail, List.mem_singleton]
  | choose xs k ih =>
    simp only [enum, run_choose, List.mem_flatMap]
    constructor
    · rintro ⟨x, hx, h⟩; exact ⟨x, hx, (ih x s).1 h⟩
    · rintro ⟨x, hx, h⟩; exact ⟨x, hx, (ih x s).2 h⟩

/-! ## Weakest preconditions -/

/-- Demonic weakest precondition: every outcome satisfies the postcondition. -/
def wp (x : Act σ ε α) (Q : α → σ → Prop) (E : ε → σ → Prop) (s : σ) : Prop :=
  ∀ o, x.Run s o → o.post Q E

/-- Angelic weakest precondition: some outcome satisfies the postcondition. -/
def wpA (x : Act σ ε α) (Q : α → σ → Prop) (E : ε → σ → Prop) (s : σ) : Prop :=
  ∃ o, x.Run s o ∧ o.post Q E

/-- A Hoare triple `{P} x {Q | E}`. With `E = fun _ _ => False` it also says `x` cannot fail
from `P`. -/
def Triple (P : σ → Prop) (x : Act σ ε α) (Q : α → σ → Prop) (E : ε → σ → Prop) : Prop :=
  ∀ s, P s → x.wp Q E s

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

@[simp] theorem wp_choose {xs : List τ} {k : τ → Act σ ε β} :
    (Act.choose xs k).wp Q E s ↔ ∀ x, x ∈ xs → (k x).wp Q E s := by
  simp only [wp, run_choose]
  constructor
  · intro h x hx o ho; exact h o ⟨x, hx, ho⟩
  · rintro h o ⟨x, hx, ho⟩; exact h x hx o ho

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
  by_cases h : c
  · simp only [assume, h, ↓reduceIte, wp_choose, List.mem_singleton, wp_pure]
    exact ⟨fun hq _ => hq () rfl, fun hq x hx => hx ▸ hq trivial⟩
  · simp only [assume, h, ↓reduceIte, wp_choose, List.not_mem_nil, false_implies,
      implies_true, iff_self]

theorem wp_mono {x : Act σ ε β} {Q Q' : β → σ → Prop} {E E' : ε → σ → Prop}
    (hQ : ∀ b t, Q b t → Q' b t) (hE : ∀ e t, E e t → E' e t) :
    x.wp Q E s → x.wp Q' E' s := by
  intro h o ho
  have := h o ho
  cases o with
  | ok b t => exact hQ b t this
  | err e t => exact hE e t this

end wp

section wpA
variable {Q : β → σ → Prop} {E : ε → σ → Prop} {s : σ}

@[simp] theorem wpA_pure {b : β} : (Act.pure b : Act σ ε β).wpA Q E s ↔ Q b s := by
  simp only [wpA, run_pure]
  exact ⟨fun ⟨_, ho, hp⟩ => ho ▸ hp, fun h => ⟨_, rfl, h⟩⟩

@[simp] theorem wpA_get {k : σ → Act σ ε β} : (Act.get k).wpA Q E s ↔ (k s).wpA Q E s := by
  simp only [wpA, run_get]

@[simp] theorem wpA_set {k : Act σ ε β} {s' : σ} :
    (Act.set s' k).wpA Q E s ↔ k.wpA Q E s' := by
  simp only [wpA, run_set]

@[simp] theorem wpA_fail {e : ε} : (Act.fail e : Act σ ε β).wpA Q E s ↔ E e s := by
  simp only [wpA, run_fail]
  exact ⟨fun ⟨_, ho, hp⟩ => ho ▸ hp, fun h => ⟨_, rfl, h⟩⟩

@[simp] theorem wpA_choose {xs : List τ} {k : τ → Act σ ε β} :
    (Act.choose xs k).wpA Q E s ↔ ∃ x, x ∈ xs ∧ (k x).wpA Q E s := by
  simp only [wpA, run_choose]
  constructor
  · rintro ⟨o, ⟨x, hx, ho⟩, hp⟩; exact ⟨x, hx, o, ho, hp⟩
  · rintro ⟨x, hx, o, ho, hp⟩; exact ⟨o, ⟨x, hx, ho⟩, hp⟩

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
  by_cases h : c
  · simp only [assume, h, ↓reduceIte, wpA_choose, List.mem_singleton, wpA_pure, true_and]
    exact ⟨fun ⟨_, _, hq⟩ => hq, fun hq => ⟨(), rfl, hq⟩⟩
  · simp only [assume, h, ↓reduceIte, wpA_choose, List.not_mem_nil, false_and, exists_false,
      iff_self]

/-- Demonic and angelic preconditions are dual. -/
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

/-! ## The bridge to two-state relations -/

/-- The transition relation of an action: some run from `s` ends well in `s'`. -/
def toTransition (x : Act σ ε α) (s s' : σ) : Prop := ∃ a, x.Run s (.ok a s')

/-- Some run from `s` fails. -/
def Errs (x : Act σ ε α) (s : σ) : Prop := ∃ e s', x.Run s (.err e s')

/-- `toTransition` is Veil's definition: an angelic triple from `s` to `s'` in which errors
count as failure (`[AngelFail| triple (· = s₀) act (fun _ s => s = s₁)]`). -/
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

/-- Enabledness is an angelic precondition. -/
theorem enabled_iff_wpA {x : Act σ ε α} {s : σ} :
    (∃ s', x.toTransition s s') ↔ x.wpA (fun _ _ => True) (fun _ _ => False) s := by
  constructor
  · rintro ⟨s', a, h⟩; exact ⟨.ok a s', h, trivial⟩
  · rintro ⟨o, h, hp⟩
    cases o with
    | ok a t => exact ⟨t, a, h⟩
    | err e t => exact False.elim hp

end Act

end Composed
