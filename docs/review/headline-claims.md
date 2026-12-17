# Reading packet: the statements behind vrai's headline claims

**Purpose.** Lean checks that each proof proves its statement. Nothing checks that the
statement says what the README claims. This packet collects, for each headline claim, the
definitions and theorem statements it rests on and the abstract specs it is about, so that a
person can read them against the claim. The sign-offs are recorded in
[`REVIEW.md`](../../REVIEW.md).

**What a sign-off means.** "I read these declarations, and under the stated trust base they say
what the claim says." It is not a check of the proofs (the kernel does that), and it does not
cover `TypedTLA.eval` or the rest of the typed translator, which stay trusted definitions.

**How to read.** One section per claim: the claim as stated, a gloss, the excerpts, then
questions to answer while reading. The questions point at places where I think the statement
may be weaker or narrower than the claim; each is something to confirm or refute, not a
finding. Items marked *optional* support the core excerpts and can be skipped on a first pass.

**Size.** Core: about 330 lines of Lean and 150 lines of `.spock`, docstrings included.
Optional excerpts add about 340 lines, plus the complete C8 protocol below. Theorems are shown up to `:=`; the proof is not part of the review.

**Excerpts are generated.** Each block below is the exact text of the named declaration,
filled in by `just review-render` from
[`items.toml`](items.toml). `just review-check` fails when a block no longer matches the code,
or when a declaration under a signed-off claim has changed since the commit it was signed at.

**Commits.** No TLC, Apalache, fuzztla or generic checker is involved.

| Source | Commit | Note |
|---|---|---|
| vrai-lang/vrai `origin/main` | `b6941261834f606c7b8f46737684cdbeb38e430a` | C1 to C7, local tracking ref at this refresh |
| joshvera/conformance-testbed `main` | `890601b` | C8, corrected store and model |
| joshvera/conformance-testbed `main` | `4fe6f53` | C10 |
| joshvera/conformance-testbed `main` | `21f8d8c` | C9, historical pin in main's history |

The table names the evidence revisions. Individual source links can point to an
earlier commit when the excerpt still matches. The historical testbed pins
below are the sources for the excerpts.

**Not in this packet.** The effect discipline (opacity, linearity, commit rule): the Rust check
users run is a first pass "nothing relies on" (`docs/discipline.md`), and the proved checker
(`formal/Discipline`) deserves its own packet. `TypedTLA.eval` and the expression half of
the translator (`Tr/Expr.lean`): trusted, too large for this pass.

---

## C1. Safety verdicts: ok, invariant violation, deadlock

**Claim.** Lean proves safety or its failure for selected models (see `README.md`).
Constrained safety requires at least one initial state that satisfies all state constraints.

**Gloss.** `ElabSafe fe m` says: the front end `fe` (C4) accepts model `m`, the result has no
constraints, step properties or terminal predicate, and it is `Safe`. `Safe` says: the
assumptions hold, `init` does not err and yields at least one state, and every reachable state
(from `init`, by `next` or stutter) steps without error, has every invariant evaluate to
`true`, and has a successor when deadlock is checked. `ElabUnsafe` requires an accepted
plain model with `¬ Safe M`.
`ElabSafeC` covers constraints, step properties and a terminal predicate. `GlobalC` requires
an admitted initial state (`∃ s, M.InitC s`). Excluded initial states must still satisfy
the invariants.
`rep_sound` establishes safety from a representation. See `checkTreeC_sound` for
the constrained check.

<!-- item: model -->
[`formal/Pipeline/Pipeline/Model.lean:43-64`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Model.lean#L43-L64)

```lean
structure Model where
  assumes : List Expr := []
  init : Action
  next : Action
  invs : List Expr
  deadlock : Bool := true
  /-- The fairness conditions. `Safe` does not speak about them; `Refines` does. -/
  fairness : List Fair := []
  /-- The evaluation mode: the integer mode (`math`, or `checked64` as spock's engine) and
  the depth of recursive functions. The default is `TypedTLA.eval`'s (`Model.ev_default`). -/
  cfg : Cfg := {}
  /-- State constraints, over `self` (spock's `constraints`). `Safe` does not speak about
  them, nor about the three fields below; `SafeC` (`Pipeline/Constrained.lean`) does. -/
  constraints : List Expr := []
  /-- Step constraints, over `self` and `next` (spock's `step_constraints`). -/
  stepConstraints : List Expr := []
  /-- Step properties, over `self` and `next` (spock's `step_properties`). -/
  stepProps : List Expr := []
  /-- When set, a state without successors is a failure only where this is not `true`
  (spock's `terminal`). -/
  terminal : Option Expr := none
  deriving DecidableEq
```
<!-- /item -->

<!-- item: model.Init -->
[`formal/Pipeline/Pipeline/Model.lean:90-90`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Model.lean#L90-L90)

```lean
def Init (M : Model) (s : Val) : Prop := s ∈ (M.evA (fun _ => none) M.init).1
```
<!-- /item -->

<!-- item: model.Next -->
[`formal/Pipeline/Pipeline/Model.lean:95-95`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Model.lean#L95-L95)

```lean
def Next (M : Model) (s s' : Val) : Prop := s' ∈ (M.evA (env s) M.next).1
```
<!-- /item -->

<!-- item: model.Holds -->
[`formal/Pipeline/Pipeline/Model.lean:97-98`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Model.lean#L97-L98)

```lean
/-- Every invariant evaluates to `true` at `s`. -/
def Holds (M : Model) (s : Val) : Prop := ∀ φ ∈ M.invs, M.ev (env s) φ = .ok (.bool true)
```
<!-- /item -->

<!-- item: model.NotDead -->
[`formal/Pipeline/Pipeline/Model.lean:100-101`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Model.lean#L100-L101)

```lean
/-- `s` has a successor, when the model checks deadlock. -/
def NotDead (M : Model) (s : Val) : Prop := M.deadlock = true → (M.evA (env s) M.next).1 ≠ []
```
<!-- /item -->

<!-- item: model.Global -->
[`formal/Pipeline/Pipeline/Model.lean:103-106`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Model.lean#L103-L106)

```lean
/-- The facts about a model that no state carries. -/
def Global (M : Model) : Prop :=
  (∀ φ ∈ M.assumes, M.ev (fun _ => none) φ = .ok (.bool true)) ∧
  (M.evA (fun _ => none) M.init).2 = false ∧ ∃ s, M.Init s
```
<!-- /item -->

<!-- item: model.Local -->
[`formal/Pipeline/Pipeline/Model.lean:108-110`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Model.lean#L108-L110)

```lean
/-- What holds at a reachable state. -/
def Local (M : Model) (s : Val) : Prop :=
  (M.evA (env s) M.next).2 = false ∧ M.Holds s ∧ M.NotDead s
```
<!-- /item -->

<!-- item: model.Safe -->
[`formal/Pipeline/Pipeline/Model.lean:114-118`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Model.lean#L114-L118)

```lean
/-- **The verdict "holds"**: the assumptions hold, `init` does not err and has a state, and
every reachable state steps without error, satisfies every invariant, and (when checked) has
a successor. -/
def Safe (M : Model) : Prop :=
  M.Global ∧ ∀ s, Reachable M.Init M.Next s → M.Local s
```
<!-- /item -->

<!-- item: tt.reachable -->
[`formal/TypedTLA/TypedTLA/Inductive.lean:931-934`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/TypedTLA/TypedTLA/Inductive.lean#L931-L934)

```lean
/-- Reachability in a transition system with stuttering (`R ∪ Id`). -/
inductive Reachable {S : Type} (I : S → Prop) (R : S → S → Prop) : S → Prop where
  | init {s} : I s → Reachable I R s
  | step {s s'} : Reachable I R s → (R s s' ∨ s' = s) → Reachable I R s'
```
<!-- /item -->

<!-- item: OfElab -->
[`formal/Pipeline/Pipeline/Surface/Verify.lean:39-41`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Surface/Verify.lean#L39-L41)

```lean
/-- The front end accepts model `name`, and `P` holds of the model it gives. -/
def OfElab (fe : Frontend) (name : String) (P : Model → Prop) : Prop :=
  ∃ r, fe.meaning name = .ok r ∧ P r.model
```
<!-- /item -->

<!-- item: ElabSafe -->
[`formal/Pipeline/Pipeline/Surface/Verify.lean:43-46`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Surface/Verify.lean#L43-L46)

```lean
/-- **A spock model without constraints, step properties or a terminal predicate is safe**:
its elaboration is `Model.plain` and `Safe`. -/
abbrev ElabSafe (fe : Frontend) (name : String) : Prop :=
  OfElab fe name fun M => M.plain = true ∧ Safe M
```
<!-- /item -->

<!-- item: ElabUnsafe -->
[`formal/Pipeline/Pipeline/Surface/Verify.lean:52-55`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Surface/Verify.lean#L52-L55)

```lean
/-- **A spock model without constraints, step properties or a terminal predicate is not
safe**: a violation, an error or a deadlock is reachable. -/
abbrev ElabUnsafe (fe : Frontend) (name : String) : Prop :=
  OfElab fe name fun M => M.plain = true ∧ ¬ Safe M
```
<!-- /item -->

<!-- item: ElabSafeC -->
[`formal/Pipeline/Pipeline/Surface/Verify.lean:48-50`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Surface/Verify.lean#L48-L50)

```lean
/-- **A spock model is safe**, under its constraints, with its step properties and its
terminal predicate: `SafeC` of its elaboration. -/
abbrev ElabSafeC (fe : Frontend) (name : String) : Prop := OfElab fe name SafeC
```
<!-- /item -->

<!-- item: Rep -->
[`formal/Pipeline/Pipeline/Rep.lean:21-28`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Rep.lean#L21-L28)

```lean
structure Rep (M : Model) (X : Type) where
  R : Val → X → Prop
  T : X → Prop
  checks : X → Prop
  global : M.Global
  init : ∀ s, M.Init s → ∃ x, R s x ∧ T x
  local_ : ∀ s x, R s x → T x → checks x → M.Local s
  step : ∀ s x s', R s x → T x → checks x → M.Next s s' → ∃ x', R s' x' ∧ T x'
```
<!-- /item -->

<!-- item: rep_sound -->
[`formal/Pipeline/Pipeline/Rep.lean:42-43`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Rep.lean#L42-L43)

```lean
theorem rep_sound {M : Model} {X : Type} (r : Rep M X) (hc : ∀ x, r.T x → r.checks x) :
    Safe M :=
```
<!-- /item -->

<!-- item: refuteB_sound -->
[`formal/Pipeline/Pipeline/Replay.lean:216-216`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Replay.lean#L216-L216)

```lean
theorem refuteB_sound {M : Model} {fuel : Nat} (h : refuteB M fuel = true) : ¬ Safe M :=
```
<!-- /item -->

*Optional:* `Safe` restated in `TypedTLA.eval` alone, the action semantics, and the constrained
verdict.

<!-- item: safe_default -->
[`formal/Pipeline/Pipeline/Model.lean:120-130`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Model.lean#L120-L130)

```lean
/-- **`Safe` at the default mode, in `TypedTLA.eval` and `evalAction` alone.** -/
theorem safe_default {M : Model} (h : M.cfg = {}) :
    Safe M ↔
      (∀ φ ∈ M.assumes, eval (fun _ => none) φ = .ok (.bool true)) ∧
      (evalAction (fun _ => none) M.init).2 = false ∧
      (∃ s, s ∈ (evalAction (fun _ => none) M.init).1) ∧
      ∀ s, Reachable (fun s => s ∈ (evalAction (fun _ => none) M.init).1)
          (fun s s' => s' ∈ (evalAction (Model.env s) M.next).1) s →
        (evalAction (Model.env s) M.next).2 = false ∧
        (∀ φ ∈ M.invs, eval (Model.env s) φ = .ok (.bool true)) ∧
        (M.deadlock = true → (evalAction (Model.env s) M.next).1 ≠ []) :=
```
<!-- /item -->

<!-- item: tt.evalAction -->
[`formal/TypedTLA/TypedTLA/Actions.lean:93-123`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/TypedTLA/TypedTLA/Actions.lean#L93-L123)

```lean
/-- Operational action evaluation `evalAction ρ a = (candidates, hasErr)`. -/
def evalAction (ρ : ValEnv) : Action → List Val × Bool
  | .ret e =>
      match eval ρ e with
      | .ok v => ([v], false)
      | .err => ([], true)
  | .letAct x e a =>
      match eval ρ e with
      | .ok v => evalAction (ρ.extend x v) a
      | .err => ([], true)
  | .req cond a =>
      match eval ρ cond with
      | .ok (.bool true) => evalAction ρ a
      | .ok (.bool false) => ([], false)
      | _ => ([], true)
  | .any [] => ([], false)
  | .any (a :: rest) =>
      let r₁ := evalAction ρ a
      let r₂ := evalAction ρ (.any rest)
      (r₁.1 ++ r₂.1, r₁.2 || r₂.2)
  | .oneOf x dom a =>
      match eval ρ dom with
      | .ok (.set xs) => evalOneOfList (fun v => evalAction (ρ.extend x v) a) (sortVals xs)
      | _ => ([], true)
where
  evalOneOfList (f : Val → List Val × Bool) : List Val → List Val × Bool
    | [] => ([], false)
    | v :: vs =>
        let r₁ := f v
        let r₂ := evalOneOfList f vs
        (r₁.1 ++ r₂.1, r₁.2 || r₂.2)
```
<!-- /item -->

<!-- item: InitC -->
[`formal/Pipeline/Pipeline/Constrained.lean:87-88`](https://github.com/vrai-lang/vrai/blob/7d9cead/formal/Pipeline/Pipeline/Constrained.lean#L87-L88)

```lean
/-- An initial state of the model: one `init` gives that holds the state constraints. -/
def InitC (M : Model) (s : Val) : Prop := M.Init s ∧ M.stateIn s = some true
```
<!-- /item -->

<!-- item: InitOk -->
[`formal/Pipeline/Pipeline/Constrained.lean:97-100`](https://github.com/vrai-lang/vrai/blob/7d9cead/formal/Pipeline/Pipeline/Constrained.lean#L97-L100)

```lean
/-- What is checked of a state `init` gives: its constraints do not err, and if they exclude
it, it holds the invariants. -/
def InitOk (M : Model) (s : Val) : Prop :=
  M.stateIn s ≠ none ∧ (M.stateIn s = some false → M.Holds s)
```
<!-- /item -->

<!-- item: GlobalC -->
[`formal/Pipeline/Pipeline/Constrained.lean:115-116`](https://github.com/vrai-lang/vrai/blob/7d9cead/formal/Pipeline/Pipeline/Constrained.lean#L115-L116)

```lean
def GlobalC (M : Model) : Prop :=
  M.Global ∧ (∃ s, M.InitC s) ∧ ∀ s, M.Init s → M.InitOk s
```
<!-- /item -->

<!-- item: SafeC -->
[`formal/Pipeline/Pipeline/Constrained.lean:124-133`](https://github.com/vrai-lang/vrai/blob/7d9cead/formal/Pipeline/Pipeline/Constrained.lean#L124-L133)

```lean
/-- **The verdict "holds" of a model with constraints, step properties and a terminal
predicate.** The assumptions hold and `init` gives at least one state inside the constraints
without error. Excluded initial states hold the invariants. At every state reachable
by `InitC` and `NextC`, the step does not err, the invariants
hold, a state without successors is terminal (when deadlock is checked), and of every
successor `next` gives, in the model or not: the constraints do not err, the invariants hold
of it if it is excluded (and, being reachable, if it is not), and the step properties hold of
the step if it changes the state. -/
def SafeC (M : Model) : Prop :=
  M.GlobalC ∧ ∀ s, Reachable M.InitC M.NextC s → M.LocalC s
```
<!-- /item -->

<!-- item: LocalC -->
[`formal/Pipeline/Pipeline/Constrained.lean:117-119`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Constrained.lean#L117-L119)

```lean
/-- What holds at a state of the model. -/
def LocalC (M : Model) (s : Val) : Prop :=
  (M.evA (env s) M.next).2 = false ∧ M.Holds s ∧ M.Quiet s ∧ ∀ s', M.Next s s' → M.StepOk s s'
```
<!-- /item -->

<!-- item: Quiet -->
[`formal/Pipeline/Pipeline/Constrained.lean:109-113`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Constrained.lean#L109-L113)

```lean
/-- When the model checks deadlock, a state without successors holds the terminal
predicate. Without one, the state has a successor (`NotDead`). -/
def Quiet (M : Model) (s : Val) : Prop :=
  M.deadlock = true → (M.evA (env s) M.next).1 = [] →
    ∃ t, M.terminal = some t ∧ M.ev (env s) t = .ok (.bool true)
```
<!-- /item -->

**Check.**

1. Does `GlobalC` rule out both an empty raw `init` and one whose states all fail the
   constraints? Does `InitOk` still require the invariants on every excluded candidate?
   `pipeline verdict` distinguishes `empty_init` from assumption-only `no_states`
   ([#170](https://github.com/vrai-lang/vrai/issues/170)).
2. `Holds` needs every invariant to evaluate to `.ok (.bool true)`: an evaluation error is a
   failure, not a pass. Same question for `next` erring (`Local`'s first conjunct).
3. `NotDead` applies only when `deadlock = true`. A model with `deadlock = false` that stops is
   `Safe`. Each C8 entry inherits the setting `deadlock = false`.
4. `trModel` (C4) puts the declared types first in `invs`, as "(declared types)". So "every
   invariant" includes the type ranges. Is that spock's semantics (RFD0001)?
5. `refuteB_sound` gives `¬ Safe M`. That is also true when an assumption fails or `init` is
   empty, so a "violation" theorem does not name the invariant that failed. Is that enough for
   the claim "violations ... become Lean theorems"?
6. `Safe` is about the unreduced state space: `symmetry` is ignored by the translator (C4). A
   theorem never depends on spock's symmetry, POR, COI or SROA. The claim does not say so.
7. `rep_sound`: do the fields of `Rep` (init covered, local facts at checked elements, steps
   covered) suffice for `Safe` without further hypotheses? This is the one place a weak
   statement would make every per-model verdict meaningless.
8. Which models have a theorem, and which have only a CI comparison?

**Scope on main.** [#238](https://github.com/vrai-lang/vrai/pull/238) carries
the admitted initial state into the IR and distinguishes stateful
`empty_init` (exit 1) from assumption-only `no_states`. The broader
[released-binary objective](https://github.com/vrai-lang/vrai/issues/273)
still needs evidence from the input file through the reported verdict,
with each requested property, fairness condition and counterexample
accounted for. The selected-model theorems above leave that work open.

---

## C2. Liveness under weak fairness of `next`

**Claim.** Lean proves liveness under fairness for selected properties (see `README.md`).

**Gloss.** `ElabStab file m p` says: the model is plain and `Safe`, and its property `p`, which
must be literally `eventually(always(q))`, holds on every behaviour that starts in `init`, takes
`next` steps or stutters, and is weakly fair to `next`. `ElabNotStab`
requires a plain model and refutes `Stab`. It need not establish safety.

<!-- item: tt.NextOrStutter -->
[`formal/TypedTLA/TypedTLA/Temporal.lean:32-34`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/TypedTLA/TypedTLA/Temporal.lean#L32-L34)

```lean
/-- Every step is either a transition in `R` or a stuttering step (`s_{i+1} = s_i`). -/
def NextOrStutter {S : Type} (R : S → S → Prop) (σ : Behavior S) : Prop :=
  ∀ i, R (σ i) (σ (i + 1)) ∨ σ (i + 1) = σ i
```
<!-- /item -->

<!-- item: tt.NonStutterStep -->
[`formal/TypedTLA/TypedTLA/Temporal.lean:36-38`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/TypedTLA/TypedTLA/Temporal.lean#L36-L38)

```lean
/-- Non-stuttering action step: `R s s' ∧ s' ≠ s`. -/
def NonStutterStep {S : Type} (A : S → S → Prop) (s s' : S) : Prop :=
  A s s' ∧ s' ≠ s
```
<!-- /item -->

<!-- item: tt.Enabled -->
[`formal/TypedTLA/TypedTLA/Temporal.lean:40-42`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/TypedTLA/TypedTLA/Temporal.lean#L40-L42)

```lean
/-- An action `A` is enabled in state `s` iff some distinct `A`-successor exists. -/
def Enabled {S : Type} (A : S → S → Prop) (s : S) : Prop :=
  ∃ s', NonStutterStep A s s'
```
<!-- /item -->

<!-- item: tt.WeakFair -->
[`formal/TypedTLA/TypedTLA/Temporal.lean:85-88`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/TypedTLA/TypedTLA/Temporal.lean#L85-L88)

```lean
/-- Weak fairness `WF(A)`: `□◇(¬Enabled(A)) ∨ □◇⟨A⟩`. -/
def WeakFair {S : Type} (A : S → S → Prop) (σ : Behavior S) : Prop :=
  (∀ k, ∃ m, m ≥ k ∧ ¬ Enabled A (σ m)) ∨
  (∀ k, ∃ m, m ≥ k ∧ NonStutterStep A (σ m) (σ (m + 1)))
```
<!-- /item -->

<!-- item: Stab -->
[`formal/Pipeline/Pipeline/Live.lean:362-365`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Live.lean#L362-L365)

```lean
/-- **`◇□P` under `WF(next)`**: every fair behaviour of `M` has a suffix on which `P` is `true`. -/
def Stab (M : Model) (P : Expr) : Prop :=
  ∀ σ : Behavior Val, M.Init (σ 0) → NextOrStutter M.Next σ → WeakFair M.Next σ →
    ∃ k, ∀ m, k ≤ m → M.ev (Model.env (σ m)) P = .ok (.bool true)
```
<!-- /item -->

<!-- item: LeadsTo -->
[`formal/Pipeline/Pipeline/Live.lean:367-372`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Live.lean#L367-L372)

```lean
/-- **`P ~> Q` under `WF(next)`**: on every fair behaviour of `M`, a point where `P` is `true`
is followed (or met) by one where `Q` is `true`. -/
def LeadsTo (M : Model) (P Q : Expr) : Prop :=
  ∀ σ : Behavior Val, M.Init (σ 0) → NextOrStutter M.Next σ → WeakFair M.Next σ →
    ∀ k, M.ev (Model.env (σ k)) P = .ok (.bool true) →
      ∃ m, m ≥ k ∧ M.ev (Model.env (σ m)) Q = .ok (.bool true)
```
<!-- /item -->

<!-- item: OfElabStab -->
[`formal/Pipeline/Pipeline/Surface/Verify.lean:73-76`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Surface/Verify.lean#L73-L76)

```lean
/-- The front end accepts model `name`, whose fairness is `weakly_fair(next)` and whose
property `prop` is `eventually(always(p))`, and `Q` holds of the model and `p`. -/
def OfElabStab (fe : Frontend) (name prop : String) (Q : Model → TExpr → Prop) : Prop :=
  ∃ r P, fe.meaning name = .ok r ∧ r.stabs.lookup prop = some P ∧ Q r.model P
```
<!-- /item -->

<!-- item: ElabStab -->
[`formal/Pipeline/Pipeline/Surface/Verify.lean:78-81`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Surface/Verify.lean#L78-L81)

```lean
/-- **A spock model's property `prop`, an `eventually(always(p))`, holds under its fairness
`weakly_fair(next)`**, and the model is safe. -/
def ElabStab (fe : Frontend) (name prop : String) : Prop :=
  OfElabStab fe name prop fun M P => M.plain = true ∧ Safe M ∧ Stab M P
```
<!-- /item -->

<!-- item: ElabNotStab -->
[`formal/Pipeline/Pipeline/Surface/Verify.lean:83-87`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Surface/Verify.lean#L83-L87)

```lean
/-- **A spock model's property `prop`, an `eventually(always(p))`, is violated under its
fairness `weakly_fair(next)`**, a model without constraints, step properties or a terminal
predicate. -/
def ElabNotStab (fe : Frontend) (name prop : String) : Prop :=
  OfElabStab fe name prop fun M P => M.plain = true ∧ ¬ Stab M P
```
<!-- /item -->

**Check.**

1. This stability result requires exactly `[weakly_fair(next)]`. Compare the separate
   `ElabLeadsToFC` statement and C4's `ElabProps`. When can one property hold while
   the aggregate check fails?
2. `WeakFair` counts only state-changing steps (`NonStutterStep`), and `Enabled` means a
   state-changing step exists. That matches TLA's `WF_vars(Next)` with `vars` all of the state.
   Confirm.
3. `Stab` evaluates `q` with `M.ev` and requires `.ok (.bool true)` from some point on. An
   erring `q` counts as false.

---

## C3. Refinement under fairness, and not vacuous

**Claim.** "Proved in Lean ... refinement." The Dec 8 review found that a refinement could pass
vacuously when a fairness action no behaviour can satisfy leaves the model with no fair
behaviour. `ClosedRefines` is the fix.

**Gloss.** `ElabRefines fe m k` says: the front end `fe` accepts refinement `k` of model `m`,
model and spec are plain, and `ClosedRefines` holds: the model is `Safe`, its fairness is
machine closed, and every fair behaviour of the model, read through the mapping, is a fair
behaviour of the spec (the mapping must evaluate at every state). `ClosedRefines.nonvacuous`
derives a fair behaviour of the model and its image.

<!-- item: tt.StrongFair -->
[`formal/TypedTLA/TypedTLA/Temporal.lean:90-93`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/TypedTLA/TypedTLA/Temporal.lean#L90-L93)

```lean
/-- Strong fairness `SF(A)`: `◇□(¬Enabled(A)) ∨ □◇⟨A⟩`. -/
def StrongFair {S : Type} (A : S → S → Prop) (σ : Behavior S) : Prop :=
  (∃ k, ∀ m, m ≥ k → ¬ Enabled A (σ m)) ∨
  (∀ k, ∃ m, m ≥ k ∧ NonStutterStep A (σ m) (σ (m + 1)))
```
<!-- /item -->

<!-- item: FairOn -->
[`formal/Pipeline/Pipeline/Fair.lean:37-40`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Fair.lean#L37-L40)

```lean
/-- A fairness condition on an action: weak or strong. -/
structure FairOn (S : Type) where
  strong : Bool
  act : S → S → Prop
```
<!-- /item -->

<!-- item: FairOn.Holds -->
[`formal/Pipeline/Pipeline/Fair.lean:42-44`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Fair.lean#L42-L44)

```lean
/-- The condition holds on a behaviour: `SF(act)` or `WF(act)`. -/
def FairOn.Holds {S : Type} (a : FairOn S) (σ : Behavior S) : Prop :=
  if a.strong = true then StrongFair a.act σ else WeakFair a.act σ
```
<!-- /item -->

<!-- item: FairBehavior -->
[`formal/Pipeline/Pipeline/Closure.lean:29-32`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Closure.lean#L29-L32)

```lean
/-- `Init`, then `Next` steps or stutters, with every fairness condition. -/
def FairBehavior {S : Type} (I : S → Prop) (N : S → S → Prop) (fair : List (FairOn S))
    (σ : Behavior S) : Prop :=
  I (σ 0) ∧ NextOrStutter N σ ∧ ∀ a ∈ fair, a.Holds σ
```
<!-- /item -->

<!-- item: Fair.on -->
[`formal/Pipeline/Pipeline/MachineClosure.lean:33-34`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/MachineClosure.lean#L33-L34)

```lean
/-- A model's fairness condition, on its states. -/
def Fair.on (a : Fair) (M : Model) : FairOn Val := ⟨a.strong, M.Act a.act⟩
```
<!-- /item -->

<!-- item: Model.Fairness -->
[`formal/Pipeline/Pipeline/MachineClosure.lean:36-36`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/MachineClosure.lean#L36-L36)

```lean
def Model.Fairness (M : Model) : List (FairOn Val) := M.fairness.map (·.on M)
```
<!-- /item -->

<!-- item: Model.FairBehavior -->
[`formal/Pipeline/Pipeline/MachineClosure.lean:38-40`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/MachineClosure.lean#L38-L40)

```lean
/-- The fair behaviours of a model. -/
def Model.FairBehavior (M : Model) (σ : Behavior Val) : Prop :=
  Pipeline.FairBehavior M.Init M.Next M.Fairness σ
```
<!-- /item -->

<!-- item: MachineClosed -->
[`formal/Pipeline/Pipeline/MachineClosure.lean:42-47`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/MachineClosure.lean#L42-L47)

```lean
/-- **Machine closure**: every finite prefix of a behaviour of `M` (`Init`, then `Next` steps
or stutters) extends to a fair behaviour of `M`. So the fairness conditions constrain no
finite behaviour, and `Refines` is not vacuous. -/
def MachineClosed (M : Model) : Prop :=
  ∀ σ0 : Behavior Val, M.Init (σ0 0) → NextOrStutter M.Next σ0 → ∀ n,
    ∃ σ, (∀ k, k ≤ n → σ k = σ0 k) ∧ M.FairBehavior σ
```
<!-- /item -->

<!-- item: Refines -->
[`formal/Pipeline/Pipeline/Refine.lean:37-41`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Refine.lean#L37-L41)

```lean
/-- **The verdict "refines"**: on every fair behaviour of `M`, the mapping `f` evaluates at
every state, and the behaviour of its values is a fair behaviour of `A`. -/
def Refines (M A : Model) (f : Expr) : Prop :=
  ∀ σ, M.FairBehavior σ →
    ∃ τ : Behavior Val, (∀ k, M.ev (Model.env (σ k)) f = .ok (τ k)) ∧ A.FairBehavior τ
```
<!-- /item -->

<!-- item: ClosedRefines -->
[`formal/Pipeline/Pipeline/Refine.lean:50-53`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Refine.lean#L50-L53)

```lean
/-- **What a passing refinement check proves**: the model is safe, its fairness is machine
closed, and it refines the spec under the mapping. -/
def ClosedRefines (M A : Model) (f : Expr) : Prop :=
  Safe M ∧ MachineClosed M ∧ Refines M A f
```
<!-- /item -->

<!-- item: ClosedRefines.nonvacuous -->
[`formal/Pipeline/Pipeline/Refine.lean:55-59`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Refine.lean#L55-L59)

```lean
/-- **A proved refinement is not vacuous**: the model has a fair behaviour, and its image is a
fair behaviour of the spec. -/
theorem ClosedRefines.nonvacuous {M A : Model} {f : Expr} (h : ClosedRefines M A f) :
    ∃ σ, M.FairBehavior σ ∧
      ∃ τ : Behavior Val, (∀ k, M.ev (Model.env (σ k)) f = .ok (τ k)) ∧ A.FairBehavior τ :=
```
<!-- /item -->

<!-- item: checkRefine_sound -->
[`formal/Pipeline/Pipeline/Refine.lean:698-699`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Refine.lean#L698-L699)

```lean
theorem checkRefine_sound {M A : Model} {f : Expr} {t : VTree} {h : Hints Val Val}
    (hc : checkRefine M A f t h = true) : ClosedRefines M A f :=
```
<!-- /item -->

<!-- item: OfElabRefine -->
[`formal/Pipeline/Pipeline/Surface/Verify.lean:126-130`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Surface/Verify.lean#L126-L130)

```lean
/-- `P` holds of what the front end gives for refinement `k` of a spock model: the model, the
spec and the mapping, with the files the model's file uses in `deps`. -/
def OfElabRefine (fe : Frontend) (name : String) (k : Nat)
    (P : Model → Model → TExpr → Prop) : Prop :=
  ∃ r, fe.refined name k = .ok r ∧ P r.model r.spec r.map
```
<!-- /item -->

<!-- item: ElabRefines -->
[`formal/Pipeline/Pipeline/Surface/Verify.lean:132-139`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Surface/Verify.lean#L132-L139)

```lean
/-- **Refinement `k` of a spock model holds**, the model is safe and its fairness is machine
closed: `ClosedRefines` of what the front end gives, a model and a spec without constraints,
step properties or a terminal predicate; and the spec's `next` errs at no image of a
reachable state (`ImagesOk`, so a step that matches one branch while another errs is
rejected). -/
def ElabRefines (fe : Frontend) (name : String) (k : Nat := 0) : Prop :=
  OfElabRefine fe name k fun M A f =>
    M.plain = true ∧ A.plain = true ∧ ClosedRefines M A f ∧ ImagesOk M A f
```
<!-- /item -->

<!-- item: ElabNotRefines -->
[`formal/Pipeline/Pipeline/Surface/Verify.lean:329-333`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Surface/Verify.lean#L329-L333)

```lean
/-- **Refinement `k` of a spock model is violated**: `¬ Refines` of what the front end gives, a
model and a spec without constraints, step properties or a terminal predicate. -/
def ElabNotRefines (fe : Frontend) (name : String) (k : Nat := 0) :
    Prop :=
  OfElabRefine fe name k fun M A f => M.plain = true ∧ A.plain = true ∧ ¬ Refines M A f
```
<!-- /item -->

*Optional:* the sufficient condition `checkRefine` tries first.

<!-- item: SubAction -->
[`formal/Pipeline/Pipeline/Closure.lean:34-38`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Closure.lean#L34-L38)

```lean
/-- **The sub-action condition** on the states `P`: wherever a fairness action is enabled, one
of its state-changing steps is a step of `N`. It holds when every fairness action is a
sub-action of `N`. -/
def SubAction {S : Type} (N : S → S → Prop) (fair : List (FairOn S)) (P : S → Prop) : Prop :=
  ∀ s, P s → ∀ a ∈ fair, Enabled a.act s → ∃ s', NonStutterStep a.act s s' ∧ N s s'
```
<!-- /item -->

**Check.**

1. `MachineClosed` quantifies over every finite prefix of a behaviour (not only reachable
   states) and asks for a fair extension. Is that the standard definition you want?
2. `Refines` asks for the image of each fair behaviour of `M` to be a fair behaviour of `A`,
   which includes `A.Init (τ 0)`. Is a per-behaviour image, with no hiding beyond the mapping
   expression, the refinement you mean?
3. `trRefine` (C4) refuses a model or spec whose fairness `trFair` cannot read, and one with
   constraints. Confirm that no refinement theorem can be about a model with fairness dropped.
4. The fix lives in Lean only: `spock check ci/vacuous/phantom.spock` still reports `stuck: ok`
   on Dec 10. The claim should say whether "refinement" means the Lean verdict or spock's.

---

## C4. What a `.spock` file means

**Claim.** "Trusted: ... the typed translator (`formal/Surface`'s `check` and
`Pipeline/Surface/Tr`) as the definition of what a `.spock` file means. Each model it gives is
well typed by construction."
(`README.md`) Every theorem above is relative to it.

**Gloss.** `Frontend.tr` reads the source graph exported by Rust. For the ordinary model,
`accept` runs `Front.run` (checking and name resolution), translates the resulting state
with `trFull`, and checks handle discipline. `accept_iff` requires all three. Checking alone
does not establish acceptance. `accept_typed` gives the accepted model's typing derivation.
`tr_meaning_of_accept` links that model to the front end used for safety and temporal checks.

**Open proof obligations.** C4 leaves two [F0019 commitments](../F0019-surface-semantics.md#translation-proof-commitments)
open. [Translation completeness](https://github.com/joshvera/vrai/issues/248) asks whether every
valid source model in scope translates. [Semantic preservation](https://github.com/joshvera/vrai/issues/249)
asks whether translation preserves source behaviour through the typed model and IR. Changing
`x < 10` to `x <= 10` would still type-check but would enable an extra step at `x = 10`.

**Temporal coverage.** A safety verdict can stand even when `propsOf` records an
unsupported temporal property. Ordinary `trFull` passes `trModel st` to `trFullFrom`.
That model uses `trModelWith` with `fairOf`. The experimental view reader is separate.
Failure to translate any fairness condition rejects the whole model. `ElabProps` requires
complete temporal coverage, machine closure and safety. A property can still hold when a sibling is
unsupported or an invariant fails. For example, `queens_pluscal.four` terminates even
though its `no_solutions` invariant fails. An individual success still requires modelled
fairness, the initial conditions, coverage of reachable states, machine closure and no
state or step constraints. A failed proof attempt supplies no counterexample.
These guarantees concern the reported Lean meaning. The comparison with the Rust executable is empirical.

<!-- item: Frontend.tr -->
[`formal/Pipeline/Pipeline/Surface/Tr/Reading.lean:55-90`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Surface/Tr/Reading.lean#L55-L90)

```lean
/-- **The typed translator as a front end**, over the exporter's source graph of the entry
file: `check` records each model (`Front.run`) and the translator gives it, refused where
spock's handle discipline is (`disciplineOf`). -/
def Frontend.tr (g : _root_.Surface.Graph) : Frontend where
  models := graphModels g
  -- Syntactic, as the model's `handler` entries: a model `check` refuses still has one.
  binds m := match g.files.head? with
    | some entry => match SurfaceErase.file entry.ast >>= fun f => Pipeline.Surface.entriesOf f.items Pipeline.Surface.defaultFuel m with
      | .ok es => es.any fun
        | .handler .. => true
        | _ => false
      | .error _ => false
    | none => false
  meaning m := (·.meaning) <$> accept g m
  fxMeaning m := do
    let (st, file) ← front g m
    return (← trFx st (← file) m).meaning
  refined m k := do
    let (st, file) ← front g m
    disciplineOf st file m
    let t ← trRefine st k
    return { model := t.model.M, spec := t.spec, map := t.map.e }
  fxRefined m k := do
    let (st, file) ← front g m
    let t ← trRefineFx st (← file) m k
    return { model := t.fx.F, spec := t.spec, map := t.map.e, carrier := t.fx.carrier
             fields := t.fx.fields }
  reading fx m := trReading fx g m
  symModel m := do
    let (st, file) ← front g m
    disciplineOf st file m
    trModelSym st
  symRefined m k := do
    let (st, file) ← front g m
    disciplineOf st file m
    trRefineSym st k
```
<!-- /item -->

<!-- item: accept -->
[`formal/Pipeline/Pipeline/Surface/Tr/Accept.lean:22-30`](https://github.com/vrai-lang/vrai/blob/7f63b757/formal/Pipeline/Pipeline/Surface/Tr/Accept.lean#L22-L30)

```lean
/-- **The Lean front end's acceptance of model `m` of a source graph**: `check`, the typed
translation, and spock's handle discipline on the steps. -/
def accept (g : _root_.Surface.Graph) (m : String) : E TFull := do
  let some entry := g.files.head? | throw "no entry file"
  let st ← Front.run g m
  let t ← trFull st
  -- Erased only for a model with effects: the erased tree is what `Handles` reads.
  disciplineOf st (SurfaceErase.file entry.ast) m
  return t
```
<!-- /item -->

<!-- item: accept_iff -->
[`formal/Pipeline/Pipeline/Surface/Tr/Accept.lean:32-37`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Surface/Tr/Accept.lean#L32-L37)

```lean
/-- **Part (B), by definition**: a model is accepted exactly when its entry file exists, `check`
accepts it, the typed translation succeeds on `check`'s state, and the handle discipline holds.
The translation is never refused after acceptance, because it is part of acceptance. -/
theorem accept_iff {g : _root_.Surface.Graph} {m : String} {t : TFull} :
    accept g m = .ok t ↔ ∃ entry st, g.files.head? = some entry ∧ Front.run g m = .ok st ∧
      trFull st = .ok t ∧ disciplineOf st (SurfaceErase.file entry.ast) m = .ok () :=
```
<!-- /item -->

<!-- item: accept_typed -->
[`formal/Pipeline/Pipeline/Surface/Tr/Accept.lean:52-54`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Surface/Tr/Accept.lean#L52-L54)

```lean
/-- **Part (A) on the accepted model**: every model the front end accepts is well typed. -/
theorem accept_typed {g : _root_.Surface.Graph} {m : String} {t : TFull}
    (_ : accept g m = .ok t) : t.model.M.Typed t.model.S :=
```
<!-- /item -->

<!-- item: tr_meaning_of_accept -->
[`formal/Pipeline/Pipeline/Surface/Tr/Reading.lean:92-95`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Surface/Tr/Reading.lean#L92-L95)

```lean
/-- The ordinary model returned by `Frontend.meaning` is the accepted model with
its property errors and ignored settings. Effect and refinement readings are separate. -/
theorem tr_meaning_of_accept {g : _root_.Surface.Graph} {m : String} {t : TFull}
    (h : accept g m = .ok t) : (Frontend.tr g).meaning m = .ok t.meaning :=
```
<!-- /item -->

<!-- item: trFull -->
[`formal/Pipeline/Pipeline/Surface/Tr/Full.lean:201-202`](https://github.com/vrai-lang/vrai/blob/d3f7195f/formal/Pipeline/Pipeline/Surface/Tr/Full.lean#L201-L202)

```lean
def trFull (st : _root_.Surface.Check.St) : E TFull :=
  trFullFrom st (trModel st)
```
<!-- /item -->

<!-- item: trFullFrom -->
[`formal/Pipeline/Pipeline/Surface/Tr/Full.lean:150-199`](https://github.com/vrai-lang/vrai/blob/d3f7195f/formal/Pipeline/Pipeline/Surface/Tr/Full.lean#L150-L199)

```lean
/-- Attach the same requests to either translation. Both routes require
the entire fairness setting to translate before processing properties. -/
def trFullFrom (st : _root_.Surface.Check.St) (translated : E TModel) : E TFull := do
  let t ← translated
  let S := t.S
  let refs (k : String) : List SExpr := ((setting st k).map listOf).getD []
  let names (k : String) : E (List String) := (refs k).mapM (refName st)
  if stateless st then
    return { model := t, assumptionsOnly := true, state := "", invNames := [], stabs := [], props := [], propErrs := []
             ignored := if (setting st "expect").isSome then ["expect"] else [], leads := []
             constraintNames := [], stepConstraintNames := [], stepPropNames := []
             terminalName := none }
  let behavior ← behaviorOf st
  let (_, main, _) := behavior.init
  let (c, _) ← stateOf st
  let typeOk ← typeOkOf st c S main
  let invNames := (typeOk.map fun _ => typesName).toList ++ (← names "invariants")
  let propRefs := refs "properties"
  -- `eventually(always(p))` under exactly `[weakly_fair(next)]`
  let wfNext := match setting st "fairness" with
    | some (.mk (.seq [a]) _) => match callArgs "weakly_fair" a with
      | some [.mk (.path p) _] =>
        match st.resAt.get? (behavior.unit, p.span.lo, p.span.hi) with
        | some (.fn key) => key == behavior.next.2.2
        | _ => false
      | _ => false
    | _ => false
  let stabs := if !wfNext then [] else propRefs.filterMap fun ref => do
    let body ← propBody st ref
    let [e] ← callArgs "eventually" body | none
    let [p] ← callArgs "always" e | none
    let φ ← (statePred st S p).toOption
    return ((← (refName st ref).toOption), φ)
  let (props, propErrs) := propsOf st S
  let plain := (refs "constraints").isEmpty && (refs "step_constraints").isEmpty &&
    (refs "step_properties").isEmpty && (setting st "terminal").isNone
  let stabs := if plain then stabs else []
  let leads := propRefs.filterMap fun ref => do
    let body ← propBody st ref
    let [p, q] ← callArgs "leads_to" body | none
    let φ ← (statePred st S p).toOption
    let ψ ← (statePred st S q).toOption
    return ((← (refName st ref).toOption), φ, ψ)
  let inductiveInv := ((refs "inductive").mapM (statePred st S)).toOption.map (typeOk.toList ++ ·)
  return { model := t, state := behavior.state, invNames, stabs, props, propErrs, ignored := ignoredOf st true propErrs, leads
           inductiveInv, rankings := trRankings st S
           constraintNames := ← names "constraints"
           stepConstraintNames := ← names "step_constraints"
           stepPropNames := ← names "step_properties"
           terminalName := ← (setting st "terminal").mapM (refName st) }
```
<!-- /item -->

<!-- item: trModelWith -->
[`formal/Pipeline/Pipeline/Surface/Tr/Model.lean:400-454`](https://github.com/vrai-lang/vrai/blob/7f63b757/formal/Pipeline/Pipeline/Surface/Tr/Model.lean#L400-L454)

```lean
/-- Assemble the checked components using the selected fairness translator.
The projected-obligation diagnostic additionally reads views at each action. -/
def trModelWith (st : _root_.Surface.Check.St)
    (readFair : (S : Ty) → Nat → E (List (TFair .empty (Pipeline.Model.selfTy S) S))) :
    E TModel := do
  let refs (k : String) : List SExpr := ((setting st k).map listOf).getD []
  if stateless st then
    -- `check` refused any other setting of a model without `init` and `next`.
    let assumes ← (refs "assumptions").mapM (assumption st)
    let deadlock ← deadlockOf st
    return ⟨{ assumes := assumes.map (·.e), init := .any [], next := .any [], invs := []
              deadlock, cfg := elabCfg }, .bool, {
      init := (Ta.any (Φ := .empty) (Γ := fun _ => none) (τ := .bool) []).ok
      next := (Ta.any (Φ := .empty) (Γ := Pipeline.Model.selfTy .bool) (τ := .bool) []).ok
      invs := by intro φ h; cases h
      fairness := by intro f h; cases h
      constraints := by intro φ h; cases h
      stepConstraints := by intro φ h; cases h
      stepProps := by intro φ h; cases h
      terminal := by intro φ h; cases h
      assumes := mem_map_e _ }⟩
  let (c, S) ← stateOf st
  let behavior ← behaviorOf st
  let (_, main, _) := behavior.init
  let assumes ← (refs "assumptions").mapM (assumption st)
  let init ← stepActOf st S behavior.init (fun _ => none) false
  let next ← stepActOf st S behavior.next (Pipeline.Model.selfTy S) true
  let typeOk ← typeOkOf st c S main
  let invs ← (refs "invariants").mapM (statePred st S)
  let fair ← readFair S behavior.unit
  let constraints ← (refs "constraints").mapM (statePred st S)
  let stepConstraints ← (refs "step_constraints").mapM (stepPred st S)
  let stepProps ← (refs "step_properties").mapM (stepPred st S)
  let terminal ← (setting st "terminal").mapM (statePred st S)
  let deadlock ← deadlockOf st
  let M : Pipeline.Model :=
    { assumes := assumes.map (·.e), init := init.a, next := next.a, deadlock
      invs := (typeOk.toList ++ invs).map (·.e)
      fairness := fair.map fun f => ⟨f.strong, f.act.a⟩, cfg := elabCfg
      constraints := constraints.map (·.e), stepConstraints := stepConstraints.map (·.e)
      stepProps := stepProps.map (·.e), terminal := terminal.map (·.e) }
  return ⟨M, S, {
    init := init.ok, next := next.ok
    invs := mem_map_e _
    fairness := by
      intro f h
      obtain ⟨g, _, rfl⟩ := List.mem_map.1 h
      exact g.act.ok
    constraints := mem_map_e _, stepConstraints := mem_map_e _, stepProps := mem_map_e _
    terminal := by
      intro φ h
      cases terminal with
      | none => cases h
      | some t => cases h; exact t.ok
    assumes := mem_map_e _ }⟩
```
<!-- /item -->

<!-- item: trModel -->
[`formal/Pipeline/Pipeline/Surface/Tr/Model.lean:456-458`](https://github.com/vrai-lang/vrai/blob/7f63b757/formal/Pipeline/Pipeline/Surface/Tr/Model.lean#L456-L458)

```lean
/-- **The model `check` accepted, translated, with its typing.** -/
def trModel (st : _root_.Surface.Check.St) : E TModel :=
  trModelWith st (fairOf st)
```
<!-- /item -->

<!-- item: trModel_typed -->
[`formal/Pipeline/Pipeline/Surface/Tr/Model.lean:464-468`](https://github.com/vrai-lang/vrai/blob/7f63b757/formal/Pipeline/Pipeline/Surface/Tr/Model.lean#L464-L468)

```lean
/-- **Every model the translator gives is well typed** (F0019 S4e, part (A)): its `init`,
`next`, invariants, fairness, constraints and assumptions have the types `Model.Typed`
asks, under the state type `t.S`. The derivations are built with the terms. -/
theorem trModel_typed {st : _root_.Surface.Check.St} {t : TModel} (_ : trModel st = .ok t) :
    t.M.Typed t.S :=
```
<!-- /item -->

<!-- item: ignoredKeys -->
[`formal/Pipeline/Pipeline/Surface/Tr/Full.lean:117-124`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Surface/Tr/Full.lean#L117-L124)

```lean
/-- Settings no verdict speaks about: liveness, refinement, symmetry (which does not change what
is reachable up to renaming), the expected outcome, and what only `spock prove` reads (the
inductive invariant and the rankings, F0017); and after them the roles of actions in a trace (`hidden`, `inputs`, `environment`), a
trace's log mapping (`log`) and the view states are stored by (`view`). None changes the
model's transition system; `check` has checked each. -/
def ignoredKeys : List String :=
  ["properties", "fairness", "symmetry", "expect", "inductive", "rankings",
   "hidden", "inputs", "environment", "log", "view"]
```
<!-- /item -->

<!-- item: trRefine -->
[`formal/Pipeline/Pipeline/Surface/Tr/Refine.lean:66-78`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Surface/Tr/Refine.lean#L66-L78)

```lean
/-- **Refinement `k` of the model, with its typing.** -/
def trRefine (st : _root_.Surface.Check.St) (k : Nat) : E TRefined := do
  let full ← trFull st
  if full.ignored.contains "fairness" then throw "translator: the model's fairness is not modelled"
  let some r := st.refined[k]? | throw s!"translator: no refinement {k}"
  let ⟨S', spec, specOk⟩ ← trSpec st r
  let (f, u, key) ← fnByKey st r.map
  if f.selfParam.isNone || !f.params.isEmpty then
    throw s!"translator: {f.name.text}: not a function of the state"
  let cx : Cx := { st, unit := u, key, fn := f.name.text, self := some "self", stack := [f.name.text] }
  let .mk stmts tail _ := f.body
  let map ← trBlockAt 1000 .empty (Pipeline.Model.selfTy full.model.S) cx S' stmts tail
  return { model := full.model, S', spec, specOk, map }
```
<!-- /item -->

<!-- item: ElabProps -->
[`formal/Pipeline/Pipeline/Surface/Verify.lean:515-521`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Surface/Verify.lean#L515-L521)

```lean
/-- **All requested temporal properties hold** on every fair behaviour. The front end
reports no untranslated property or ignored fairness. The model is safe (`SafeC`), has
no state or step constraints, and its fairness is machine closed. -/
def ElabProps (fe : Frontend) (name : String) : Prop :=
  ∃ r, fe.meaning name = .ok r ∧ r.propErrs = [] ∧ "properties" ∉ r.ignored ∧
    "fairness" ∉ r.ignored ∧ r.model.constraints = [] ∧ r.model.stepConstraints = [] ∧
    SafeC r.model ∧ MachineClosed r.model ∧ ∀ p ∈ r.props, p.2.Holds r.model
```
<!-- /item -->

<!-- item: checkElabProps_sound -->
[`formal/Pipeline/Pipeline/Surface/Verify.lean:570-571`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Surface/Verify.lean#L570-L571)

```lean
theorem checkElabProps_sound {fe : Frontend} {name : String}
    (h : checkElabProps fe name = true) : ElabProps fe name :=
```
<!-- /item -->

*Optional.* Follow property and fairness coverage through the translator and checker.

<!-- item: propsOf -->
[`formal/Pipeline/Pipeline/Surface/Tr/Full.lean:126-134`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Surface/Tr/Full.lean#L126-L134)

```lean
/-- The model's temporal properties the translator models, and the names of the others with
its reasons. -/
def propsOf (st : _root_.Surface.Check.St) (S : Ty) :
    List (String × TT S (fun _ => none)) × List (String × String) :=
  (((setting st "properties").map listOf).getD []).foldl (fun (ok, errs) ref =>
    match trProp st S ref with
    | .ok p => (ok ++ [p], errs)
    | .error e => (ok, errs ++ [(pathLast ref, e)]))
    ([], [])
```
<!-- /item -->

<!-- item: fairOf -->
[`formal/Pipeline/Pipeline/Surface/Tr/Model.lean:365-373`](https://github.com/vrai-lang/vrai/blob/7f63b757/formal/Pipeline/Pipeline/Surface/Tr/Model.lean#L365-L373)

```lean
/-- Only absence supplies a default. A present list must translate in full. -/
def fairOf (st : _root_.Surface.Check.St) (S : TypedTLA.Ty) (unit : Nat) :
    E (List (TFair .empty (Pipeline.Model.selfTy S) S)) :=
  match setting st "fairness" with
  | none => .ok []
  | some e =>
    let cx : Cx := { st, unit, fn := "fair", self := some "self" }
    (trFair S 1000 _ cx e).mapError fun reason =>
      s!"translator: the model's fairness is not modelled ({reason})"
```
<!-- /item -->

<!-- item: propsBlocker -->
[`formal/Pipeline/Pipeline/Surface/Verify.lean:523-534`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Surface/Verify.lean#L523-L534)

```lean
/-- Shared prerequisites for reporting even one property. Only the aggregate also
requires local safety and all sibling properties. A failed closure check does not
refute machine closure. -/
def propsBlocker (r : Meaning) (t : VTree) : Option String :=
  let M := r.model
  let L := t.toList
  if r.ignored.contains "fairness" then some "fairness not modelled"
  else if !M.constraints.isEmpty || !M.stepConstraints.isEmpty then some "constraints not supported"
  else if !checkGlobalC M t then some "initial conditions not shown"
  else if !coversB M t then some "reachable states not covered"
  else if subOn M t || closedB M L (indexIn TypedTLA.Val.cmp (indexTree L) L.length) then none
  else some "machine closure not shown"
```
<!-- /item -->

<!-- item: propsOn -->
[`formal/Pipeline/Pipeline/Surface/Verify.lean:536-540`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Surface/Verify.lean#L536-L540)

```lean
/-- Check all properties of the accepted model on the states from any search. -/
def propsOn (r : Meaning) (S : List TypedTLA.Val) : Bool :=
  let t : VTree := Tree.ofList S
  r.propErrs.isEmpty && !r.ignored.contains "properties" && (propsBlocker r t).isNone &&
    t.all (checkAtC r.model t) && r.props.all fun p => checkPropIn r.model t (S.length + 1) p.2
```
<!-- /item -->

<!-- item: checkElabProps -->
[`formal/Pipeline/Pipeline/Surface/Verify.lean:562-568`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Surface/Verify.lean#L562-L568)

```lean
/-- `ElabProps`, for the compiler. -/
def checkElabProps (fe : Frontend) (name : String) : Bool :=
  match fe.meaning name with
  | .ok r => match searchSorted r.model with
    | .ok S => propsOn r S
    | .error _ => false
  | .error _ => false
```
<!-- /item -->

<!-- item: ignoredOf -->
[`formal/Pipeline/Pipeline/Surface/Tr/Full.lean:136-148`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Surface/Tr/Full.lean#L136-L148)

```lean
/-- The settings no verdict speaks about: the fairness where it is
not modelled, the properties where one of them or the fairness is not. -/
def ignoredOf (st : _root_.Surface.Check.St) (fairOk : Bool) (propErrs : List (String × String)) :
    List String :=
  ((entriesOf st).filterMap fun
    | .set k _ _ =>
      let key := k.text
      if key == "fairness" then (if fairOk then none else some key)
      else if key == "properties" then (if propErrs.isEmpty && fairOk then none else some key)
      else if ignoredKeys.contains key then some key
      else none
    | .refines .. => some "refines"
    | _ => none).eraseDups
```
<!-- /item -->

<!-- item: trFair -->
[`formal/Pipeline/Pipeline/Surface/Tr/Model.lean:183-184`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Surface/Tr/Model.lean#L183-L184)

```lean
def trFair (S : Ty) (fuel : Nat) (Γ : TyEnv) (cx : Cx) (e : SExpr) : E (List (TFair .empty Γ S)) :=
  trFairIn (Steps.act S) fuel Γ cx e
```
<!-- /item -->

<!-- item: entriesOf -->
[`formal/Pipeline/Pipeline/Surface/Tr/Model.lean:202-205`](https://github.com/vrai-lang/vrai/blob/7f63b757/formal/Pipeline/Pipeline/Surface/Tr/Model.lean#L202-L205)

```lean
/-- Metadata readers can still inspect the source on a lookup error. Translation of
behavior requires successful expansion in `behaviorOf`. -/
def entriesOf (st : _root_.Surface.Check.St) : List _root_.Surface.ModelEntry :=
  ((entriesIn st).toOption.map Prod.fst).getD st.model.entries
```
<!-- /item -->

**Check.**

1. Trace a `changes:` fairness view and a failing action through `fairOf` and `trModelWith`.
   Can either yield an accepted model? Compare absence and a valid empty expansion.
2. Compare `mixed` and `unclosed` in `formal/Pipeline/scripts/temporal.spock`. What can
   `pipeline props` show for each property, and what more does `ElabProps` require?
3. `require c` becomes `.req c`: false disables the step, an error is an error. Matches spock?
4. A `match` step takes, per constructor, the first arm whose pattern fits it. Matches spock?
5. `trModel_typed` makes the model well typed, but not right: the translator could still give
   a well-typed term that means something other than spock's reading. That is tested, not
   proved: the pointwise diff against spock's IR (`ci/elabdiff.py diff`, every corpus model)
   and the lowering check (C5). An earlier front end's wrong verdict (`len` on range-typed
   sets, `range_len.spock`) was found by that diff on Dec 10, not by reading. Is "typed by
   construction, validated by sampled diffs" acceptable as the base for C1 to C3?

**Corpus evidence.** The [translation baseline](../../research/translation-gaps/README.md)
([#271](https://github.com/vrai-lang/vrai/pull/271)) counts 264 accepted models from
153 entries, with IR for each. Of 151 requested temporal properties, 41
could not be translated, across 33 models. Acceptance therefore leaves
some requests without a Lean meaning. The baseline also records the two
lowering checks separately (C5). The proof obligations in #248 and #249
remain open.

---

## C5. spock's lowering agrees with the typed translator (F0020, PR 67)

**Claim.** F0020: for each accepted pair, safety of the exported IR in Lean's IR semantics
implies safety of the typed translator's model.

**Gloss.** `checkLowering c E` lifts spock's IR program `c` into Typed TLA and compares it with
`E` structurally. `checkLowering_sound`: if the check passes and the IR program is safe in the
IR's semantics (`IRSafe`, a Lean model of what spock's engine decides), then `E` is `SafeC`.

<!-- item: checkLowering -->
[`formal/Pipeline/Pipeline/Lowering/Check.lean:49-55`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Lowering/Check.lean#L49-L55)

```lean
/-- **The check**: the lifted program is equivalent to `E`. -/
def checkLowering (c : SpockIR.Ctx) (E : Model) : Bool :=
  match mkCx c with
  | some C => match liftModel C liftFuel with
    | some L => modelEq L E
    | none => false
  | none => false
```
<!-- /item -->

<!-- item: checkLowering_sound -->
[`formal/Pipeline/Pipeline/Lowering/Check.lean:57-61`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Lowering/Check.lean#L57-L61)

```lean
/-- **End to end (F0020, L6)**: when the check passes and the IR program holds in the IR's
semantics, `E` holds: its verdict `SafeC`, which is `Safe` when `E` is plain
(`safeC_iff_safe`). -/
theorem checkLowering_sound {c : SpockIR.Ctx} {E : Model} (h : checkLowering c E = true)
    (hS : IRSafe c) : SafeC E :=
```
<!-- /item -->

<!-- item: IRHolds -->
[`formal/Pipeline/Pipeline/Lowering/Verdict.lean:104-106`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Lowering/Verdict.lean#L104-L106)

```lean
/-- What spock checks of every state it meets: its declared types and the invariants. -/
def IRHolds (x : IVal) : Prop :=
  InTy c (stateTy c.prog) x ∧ ∀ f ∈ c.prog.model.invariants, c.predicate f x = .ok true
```
<!-- /item -->

<!-- item: IRReach -->
[`formal/Pipeline/Pipeline/Lowering/Verdict.lean:108-113`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Lowering/Verdict.lean#L108-L113)

```lean
/-- The states of the IR program: from `init`, by `successors`, through the constraints. -/
inductive IRReach : IVal → Prop
  | init {l : List IVal} {x : IVal} : c.initStates = .ok l → x ∈ l → c.stateIn x = .ok true →
      IRReach x
  | step {x y : IVal} {l : List IVal} : IRReach x → c.successors x = .ok l → y ∈ l →
      c.inModel x y = .ok true → IRReach y
```
<!-- /item -->

<!-- item: IRLocal -->
[`formal/Pipeline/Pipeline/Lowering/Verdict.lean:115-121`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/Lowering/Verdict.lean#L115-L121)

```lean
/-- What spock checks at a state `x` of the model with successors `l`. -/
structure IRLocal (x : IVal) (l : List IVal) : Prop where
  holds : IRHolds c x
  quiet : c.prog.model.deadlock = true → l = [] →
    ∃ g, c.prog.model.terminal = some g ∧ c.predicate g x = .ok true
  steps : ∀ y ∈ l, (∃ b, c.inModel x y = .ok b) ∧ (c.inModel x y = .ok false → IRHolds c y) ∧
    (y ≠ x → ∀ g ∈ c.prog.ownStepProps, c.stepPredicate g x y = .ok true)
```
<!-- /item -->

<!-- item: IRSafe -->
[`formal/Pipeline/Pipeline/Lowering/Verdict.lean:123-132`](https://github.com/vrai-lang/vrai/blob/7d9cead/formal/Pipeline/Pipeline/Lowering/Verdict.lean#L123-L132)

```lean
/-- **The IR program's safety verdict**, in the IR's semantics, as spock's engine decides it
(RFD0001). The assumptions hold and `init` gives at least one state inside the constraints
without error. Excluded candidates are checked. At every state of the model the step does
not err and the state is within its declared types and holds the invariants. When deadlock
is checked, a state without successors is terminal. Every successor is checked as `IRLocal` says. -/
structure IRSafe : Prop where
  assumes : ∀ f ∈ c.prog.model.assumptions, closedPred c f = .ok true
  init : ∃ l, c.initStates = .ok l ∧ (∃ x ∈ l, c.stateIn x = .ok true) ∧
    ∀ x ∈ l, (∃ b, c.stateIn x = .ok b) ∧ (c.stateIn x = .ok false → IRHolds c x)
  local_ : ∀ x, IRReach c x → ∃ l, c.successors x = .ok l ∧ IRLocal c x l
```
<!-- /item -->

**Check.**

1. Direction: IR safe implies the translator's model safe. Nothing says an IR violation implies
   a violation of the translator's model. Do any references to C5 imply the converse?
2. `IRSafe` is a Lean statement about `SpockIR.Ctx` (`successors`, `predicate`), not a run of
   the Rust engine. The link from `spock check` printing `ok` to `IRSafe c` is the walk diff,
   which samples. Is this stated wherever C5 is cited?
3. `IRLocal.steps` checks only `ownStepProps`, so a refinement's step properties are outside
   it. Is that excluded in F0020's text?
4. The [baseline](../../research/translation-gaps/README.md) counts 188 passing proved
   checks and 76 unproved pairs. Of those 76, 45 match under the experimental
   normalizer. What would justify transfer for a pair that only the normalizer
   accepts? The proved check still needs a separate `IRSafe` result.

---

## C6. Effect verdicts transfer to conforming handlers

**Claim.** "Swapping the network does not change what the rest of the model means."
(`README.md`) In Lean: a safe effect model keeps its invariants under every handler that
conforms to its own.

**Gloss.** `FxSafe F`: syntactic well-formedness, `Safe` of the model with its handler
substituted in, and the commit rule at reachable states. `FxSafe.transfers`: for any handler
`h` that `Conforms` (every good outcome of `h` is matched by the model's handler, through `R`),
every invariant holds at every state of every behaviour under `h`. `FxRefines.transfers`: every
finite prefix of such a behaviour maps to a prefix of a fair behaviour of the spec.

<!-- item: FxSafe -->
[`formal/Pipeline/Pipeline/FxVerify.lean:25-30`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/FxVerify.lean#L25-L30)

```lean
/-- **A model with effects is safe**: its handler-substituted model is, the link's syntactic
hypotheses hold, and no reachable state breaks the commit rule. -/
structure FxSafe (F : FxModel) : Prop where
  wf : F.wfB = true
  safe : Safe F.subst
  committed : F.Committed
```
<!-- /item -->

<!-- item: FxRefines -->
[`formal/Pipeline/Pipeline/FxVerify.lean:32-36`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/FxVerify.lean#L32-L36)

```lean
/-- **A model with effects refines `A` through `f`**, a mapping of the workload's state. -/
structure FxRefines (F : FxModel) (A : Model) (f : Expr) : Prop where
  wf : F.wfB = true
  refines : ClosedRefines F.subst A (fxMap f)
  committed : F.Committed
```
<!-- /item -->

<!-- item: FxModel.Committed -->
[`formal/Pipeline/Pipeline/FxCommit.lean:276-280`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/FxCommit.lean#L276-L280)

```lean
/-- **The commit rule at the reachable states**: from no reachable world does a run of
`next` under the model's handler perform an operation and then have no way to finish. -/
def Committed (F : FxModel) : Prop :=
  ∀ d c, Reachable F.subst.Init F.subst.Next (.pair d c) →
    ¬ Strands F.cfg (hdOf F.cfg F.ops) F.next (Model.env d) (d, c)
```
<!-- /item -->

<!-- item: FxModel.Behavior -->
[`formal/Pipeline/Pipeline/FxModel.lean:137-142`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/FxModel.lean#L137-L142)

```lean
/-- The behaviours of the model with its interface bound to `h`, from the handler state
`t₀`: a step of `init` from the world `(pre, t₀)`, then steps of `next` or stutters. -/
def Behavior (F : FxModel) {τ : Type} (h : Handler FxOp τ Unit) (t₀ : τ)
    (b : TypedTLA.Behavior (Val × τ)) : Prop :=
  F.emodel.step h .init (pre, t₀) (b 0) ∧
    ∀ k, F.emodel.step h .next (b k) (b (k + 1)) ∨ b (k + 1) = b k
```
<!-- /item -->

<!-- item: HSim -->
[`formal/Composed/Composed/Effects.lean:411-417`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Composed/Composed/Effects.lean#L411-L417)

```lean
/-- `h₁` (say, a driver's) simulates `h₂` (the model's) through `R`, on good outcomes. Lines end
well, so a driver's failures (harness errors) are not matched here: they end no line. A failed
operation may still change the driver's state; what a harness that goes on after it owes is
`FSim` in `EffectAttempt.lean`. -/
def HSim (R : σ₁ → σ₂ → Prop) (h₁ : Handler E σ₁ ε) (h₂ : Handler E σ₂ ε) : Prop :=
  ∀ (β : Type) (c : E β) s₁ s₂ (b : β) s₁', R s₁ s₂ → (h₁ β c).Run s₁ (.ok b s₁') →
    ∃ s₂', (h₂ β c).Run s₂ (.ok b s₂') ∧ R s₁' s₂'
```
<!-- /item -->

<!-- item: FxModel.Conforms -->
[`formal/Pipeline/Pipeline/FxModel.lean:428-433`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/FxModel.lean#L428-L433)

```lean
/-- A handler that conforms to the model's: the model's handler simulates it on good
outcomes, through `R`, from the handler state `t₀`. -/
structure Conforms (F : FxModel) {τ : Type} (R : τ → Val → Prop) (h : Handler FxOp τ Unit)
    (t₀ : τ) : Prop where
  sim : Prog.HSim R h (hdOf F.cfg F.ops)
  init : R t₀ pre
```
<!-- /item -->

<!-- item: FxModel.conforms_self -->
[`formal/Pipeline/Pipeline/FxModel.lean:435-436`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/FxModel.lean#L435-L436)

```lean
/-- The model's handler conforms to itself. -/
theorem conforms_self (F : FxModel) : F.Conforms Eq (hdOf F.cfg F.ops) pre :=
```
<!-- /item -->

<!-- item: FxSafe.transfers -->
[`formal/Pipeline/Pipeline/FxVerify.lean:93-100`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/FxVerify.lean#L93-L100)

```lean
/-- **What a safety verdict gives for another handler.** For every handler `h`, over any
state type, that conforms to the model's (`F.Conforms`: the model's handler simulates it on
good outcomes), every invariant of the workload holds at every state of every behaviour of
the model with its interface bound to `h`. -/
theorem FxSafe.transfers {F : FxModel} (hF : FxSafe F) {τ : Type} {R : τ → Val → Prop}
    {h : Handler FxOp τ Unit} {t₀ : τ} (hc : F.Conforms R h t₀)
    {b : TypedTLA.Behavior (Val × τ)} (hb : F.Behavior h t₀ b) :
    ∀ k, ∀ φ ∈ F.invs, evalM F.cfg .empty (Model.env (b k).1) φ = .ok (.bool true) :=
```
<!-- /item -->

<!-- item: FxSafe.nonvacuous -->
[`formal/Pipeline/Pipeline/FxVerify.lean:103-106`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/FxVerify.lean#L103-L106)

```lean
/-- The verdict is about something: the model has a behaviour under its own handler, and
that handler conforms. -/
theorem FxSafe.nonvacuous {F : FxModel} (hF : FxSafe F) :
    F.Conforms Eq (hdOf F.cfg F.ops) pre ∧ ∃ b, F.Behavior (hdOf F.cfg F.ops) pre b :=
```
<!-- /item -->

<!-- item: FxRefines.transfers -->
[`formal/Pipeline/Pipeline/FxVerify.lean:112-119`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Pipeline/Pipeline/FxVerify.lean#L112-L119)

```lean
/-- **What a refinement verdict gives for another handler**: its safety part. Every finite
prefix of a behaviour under a conforming handler maps to a prefix of a fair behaviour of the
spec. -/
theorem FxRefines.transfers {F : FxModel} {A : Model} {f : Expr} (hF : FxRefines F A f)
    {τ : Type} {R : τ → Val → Prop} {h : Handler FxOp τ Unit} {t₀ : τ} (hc : F.Conforms R h t₀)
    {b : TypedTLA.Behavior (Val × τ)} (hb : F.Behavior h t₀ b) (n : Nat) :
    ∃ α : TypedTLA.Behavior Val, A.FairBehavior α ∧
      ∀ k, k ≤ n → evalM F.cfg .empty (Model.env (b k).1) f = .ok (α k) :=
```
<!-- /item -->

**Check.**

1. `HSim` constrains good outcomes only. A handler that always fails conforms, and its
   behaviours never leave the initial state. The theorem holds for it trivially. Is that
   acceptable, or should `Conforms` require progress?
2. The only conforming handler the repo exhibits is the model's own (`conforms_self`). No corpus
   handler (`fifo`, `lossy`) is proved to conform to another (`bag`). Does the README's token
   ring example suggest otherwise?
3. `FxRefines.transfers` is about finite prefixes, with `α` chosen per `n`: liveness does not
   transfer. The README does not say so.
4. A real driver is Rust, not a `Composed.Handler`, so the theorem reaches a driver only through
   a Lean model of it.

---

## C7. No false rejection when the Lean validator answers

**Claim.** Under the simulation hypotheses below, a completed Lean verdict includes
a state related to the driver's final state. This covers failed attempts that preserve
the model state. It gives no guarantee about Rust's stream or drive protocol.

**Gloss.** A `Line` is one logged action: its label, its operations on the wire, and an optional
observation. `verdict` returns the model states that explain the lines, or `none` when it runs
out of fuel; `verdict_exact` says the answer is exact. `verdict_skips`: if a Lean handler `h₁`
for the driver simulates the model's handler, the actions simulate, the views agree, and every
failed attempt the harness goes on after maps to no change of the model, then whenever the
validator answers it lists a state related to the driver's. That is "no false alarm"; the
"an accepted log means something" direction is `verdict_exact`.

<!-- item: Matcher -->
[`formal/Composed/Composed/EffectReplay.lean:41-45`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Composed/Composed/EffectReplay.lean#L41-L45)

```lean
/-- How events are written to the wire. -/
structure Matcher (E : Type → Type) (W : Type) where
  enc : Event E → W
  /-- The wire keeps every event apart, so a wire log determines the events behind it. -/
  enc_inj : ∀ ev ev', enc ev = enc ev' → ev = ev'
```
<!-- /item -->

<!-- item: Line -->
[`formal/Composed/Composed/EffectReplay.lean:282-290`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Composed/Composed/EffectReplay.lean#L282-L290)

```lean
/-- One line of a wire log: the action, its operations as written to the wire, and optionally
what was observed of the state after. A line always ends well: an operation that can fail
returns its failure as a result (an `Except` in its result type), which the action handles, so
every accepted line is a step of the model (`wStep_lStep`). A run that ends in an error `ε`
(a model assertion, a handler fault) is never a line. -/
structure Line (Lab W Ob : Type) where
  lab : Lab
  ops : List W
  obs : Option Ob := none
```
<!-- /item -->

<!-- item: WStep -->
[`formal/Composed/Composed/EffectReplay.lean:304-309`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Composed/Composed/EffectReplay.lean#L304-L309)

```lean
/-- What a line means: action `ln.lab` ran from `s`, performed operations whose encoding is
`ln.ops`, ended well in `s'`, and `s'` looks as `ln.obs` says. -/
def WStep (h : Handler E σ ε) (M : Matcher E W) (acts : Lab → Prog E σ ε α) (view : σ → Ob)
    (s : σ) (ln : Line Lab W Ob) (s' : σ) : Prop :=
  ∃ tr a, ln.ops = tr.map M.enc ∧ RunL h (acts ln.lab) s tr (.ok a s') ∧
    ln.accepts view s' = true
```
<!-- /item -->

<!-- item: verdict -->
[`formal/Composed/Composed/EffectReplay.lean:583-588`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Composed/Composed/EffectReplay.lean#L583-L588)

```lean
/-- The validator's answer: `none` if a search gave up (more fuel may help), else the end
states, exactly (`verdict_exact`). -/
def verdict (n : Nat) (h : Handler E σ ε) (M : Matcher E W) (acts : Lab → Prog E σ ε α)
    (view : σ → Ob) (front : List σ) (lines : List (Line Lab W Ob)) : Option (List σ) :=
  if exhaustive n h M acts view front lines then some (checkLines n h M acts view front lines)
  else none
```
<!-- /item -->

<!-- item: verdict_exact -->
[`formal/Composed/Composed/EffectReplay.lean:590-592`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Composed/Composed/EffectReplay.lean#L590-L592)

```lean
theorem verdict_exact {front : List σ} {lines : List (Line Lab W Ob)} {ends : List σ}
    (hv : verdict n h M acts view front lines = some ends) (s' : σ) :
    s' ∈ ends ↔ ∃ s ∈ front, Steps (WStep h M acts view) s lines s' :=
```
<!-- /item -->

<!-- item: GapSim -->
[`formal/Composed/Composed/EffectHidden.lean:185-187`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Composed/Composed/EffectHidden.lean#L185-L187)

```lean
/-- Every gap on the left is matched by a gap on the right, from related states. -/
def GapSim (R : S₁ → S₂ → Prop) (G₁ : S₁ → S₁ → Prop) (G₂ : S₂ → S₂ → Prop) : Prop :=
  ∀ s₁ s₁' s₂, R s₁ s₂ → G₁ s₁ s₁' → ∃ s₂', G₂ s₂ s₂' ∧ R s₁' s₂'
```
<!-- /item -->

<!-- item: SkipAt -->
[`formal/Composed/Composed/EffectAttempt.lean:85-90`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Composed/Composed/EffectAttempt.lean#L85-L90)

```lean
/-- A failed attempt at `lab` that the harness goes on after: the run failed, after the
operations `tr` returned, with an error the harness goes on after (`rc.keep tr e`), and the
harness goes on from `s'`. Nothing is written. -/
def SkipAt (rc : Recover E σ ε) (h : Handler E σ ε) (acts : Lab → Prog E σ ε α) (s : σ)
    (lab : Lab) (s' : σ) : Prop :=
  ∃ tr e t, RunL h (acts lab) s tr (.err e t) ∧ rc.keep tr e = true ∧ s' = rc.back s t
```
<!-- /item -->

<!-- item: Skip -->
[`formal/Composed/Composed/EffectAttempt.lean:92-94`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Composed/Composed/EffectAttempt.lean#L92-L94)

```lean
/-- **A failed attempt, as a hidden step of the driver.** -/
def Skip (rc : Recover E σ ε) (h : Handler E σ ε) (acts : Lab → Prog E σ ε α) (s s' : σ) : Prop :=
  ∃ lab, SkipAt rc h acts s lab s'
```
<!-- /item -->

<!-- item: verdict_skips -->
[`formal/Composed/Composed/EffectAttemptDriver.lean:65-71`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Composed/Composed/EffectAttemptDriver.lean#L65-L71)

```lean
/-- **Atomic failures, lines with failed attempts between them.** The plain verdict does not
reject the lines. -/
theorem verdict_skips (hF : GapSim R (Skip rc h₁ acts₁) Eq) (hR : R s₁ s₂)
    {lines : List (Line Lab W Ob)}
    (hs : HSteps (Reach (Skip rc h₁ acts₁)) (WStep h₁ M acts₁ view₁) s₁ lines s₁') {n : Nat}
    {ends : List σ₂} (hver : verdict n h₂ M acts₂ view₂ [s₂] lines = some ends) :
    ∃ s₂' ∈ ends, R s₁' s₂' :=
```
<!-- /item -->

<!-- item: verdict_accepts_of_skips -->
[`formal/Composed/Composed/EffectAttemptDriver.lean:75-79`](https://github.com/vrai-lang/vrai/blob/a0b40c5/formal/Composed/Composed/EffectAttemptDriver.lean#L75-L79)

```lean
/-- **`verdict_accepts` is the case of no failed attempt**: a harness that goes on after no
failure has no failed attempt to match, and a behaviour of lines is its execution. -/
theorem verdict_accepts_of_skips {lines : List (Line Lab W Ob)} (hR : R s₁ s₂)
    (hs : Steps (WStep h₁ M acts₁ view₁) s₁ lines s₁') {n : Nat} {ends : List σ₂}
    (hver : verdict n h₂ M acts₂ view₂ [s₂] lines = some ends) : ∃ s₂' ∈ ends, R s₁' s₂' :=
```
<!-- /item -->

**Check.**

1. The conclusion is conditional on `verdict ... = some ends`: a validator that runs out of
   fuel is not covered. `EffectAnswer.lean` proves it answers for models without loops. Fine
   for the claim?
2. The hypotheses (`HSim`, `PSim` for every action, equal views, `GapSim ... Eq`) are about a
   Lean handler standing for the driver. Nothing connects them to the Rust driver.
3. `spock trace` is a separate Rust implementation. I found no CI job that runs this Lean
   `verdict` on real logs. If that is right, C7 is a theorem about a design, not about the
   validator users run.

**Rust evidence.** Experimental M1 captures the took-only prefix of a
mapped drive failure and seals it after host receipt validation and a
batch comparison ([#233](https://github.com/vrai-lang/vrai/pull/233)).
Omitted `saw` and `[]` both mean zero hook observations
([#243](https://github.com/vrai-lang/vrai/pull/243)).
The [M2 matrix](../research/agent-loop/replay-m2-matrix.md)
([#253](https://github.com/vrai-lang/vrai/pull/253)) sets the offline evidence
boundary. M2 v1 requires an independently supplied original package ID.
A missing or mismatched ID calls for exit 150. The offline reader remains
pending on main. The [capture and replay findings](findings.md#capture-and-offline-replay)
give examples of what the experiments detect and what they leave open.

---

## C8. redb model crash safety under reordering without early eviction or on a strict disk

**Claim.** At testbed `890601b`, the three bounded models below refine
`store::main` via `State::as_store`. On power loss during a write, recovery
serves either the previous durable pair or the pair retained in the down
state. [PR #218](https://github.com/vrai-lang/vrai/pull/218) limits C8 to
these configurations.

| Entry model | Inherits through | Disk | VMAX / NV | EVICT | IR-bound Lean chunks |
|---|---|---|---|---|---|
| `cert_noevict` | `walk → cert` | Reorder | 3 / 3 | false | 16/16 passed |
| `cert5` | `walk → cert → cert_noevict → cert4` | Reorder | 5 / 2 | false | 16/16 passed |
| `cert_strict` | `walk → cert` | Strict | 3 / 3 | true, ignored | 16/16 passed |

All three inherit `State::init` and `State::next` from `walk`, and
`deadlock = false` and the single refinement from `cert`. There is no
fairness or progress claim. VMAX bounds version IDs. NV counts values
per key including absence and is passed to the store. `cert4` sets NV
to 2 and `cert5` overrides its version bound. Reorder can retain a subset
of unsynced writes in order. Strict drops them on power loss.

**What recovery serves.** While up, the in-memory primary names the
durable version even if a newer pair is visible. While down, `as_store`
and `reopen` both select `prim(served(img, base))`. Recovery finalizes the
header, falling back to the other slot if a one-phase primary lacks pages.
The page check follows repair versions through `base`. A successful open
copies the selected version's pair from `hist` into the visible fields.
A new repair version copies that same pair. Thus `hist[d]` describes
what this model would serve, even when the bound prevents another open.

**What a crash retains.** A cut commit records its arguments in `a,b`.
A cut check keeps the visible pair. The abstract crash can choose any
pair, but must show that same pair while down if it chooses to persist
it. The refinement observes states. It does not establish that a client
actually issued a particular request or authenticate the retained pair
against an independent input log.

**Evidence.** The [recorded replays](redb-reproduction.md#corrected-runs)
used compiled Lean on exported IR, with all 16 indices checked separately
for each model. They assume the exporter and give no guarantee about a
redb binary. Spock reported refinement failures for both
[negative controls](redb-reproduction.md#counterexamples). The torn write
left durable (0,1) with both previous and retained pairs (0,0). Removing
the page guard let a check sync a header without its data pages and
recovery fall back past the durable version.

**Excluded.** Eviction-enabled Reorder (`cert`) is an inheritance source
only. An [empty abort](redb-reproduction.md#why-vmax-does-not-bound-cert)
can repeatedly append `Evict(-1)` without advancing the version. Search
stopped on budget at 678,505 states. There was no certificate. The source
comment about nothing being enabled at the bound overlooks audit and,
while up, abort.

**Historical comparison only.** The [old store at 4fe6f53](https://github.com/joshvera/conformance-testbed/blob/4fe6f535acebe1cfb04239606b2497d62ad8f519/specs/redb/store.spock)
could explain the torn pair by choosing an unrelated interrupted write.
None of its declarations supply evidence for this claim.

<!-- item: redb.store -->
[`specs/redb/store.spock:1-76`](https://github.com/joshvera/conformance-testbed/blob/890601b2a231481ed7331ac272c8feaec3bfbf9e/specs/redb/store.spock#L1-L76) (testbed)

```rust
// The store redb's commit protocol implements (specs/redb/redb.spock refines it): two keys,
// written together by commits that are atomic, and a power loss that keeps the last durable
// state, or the state an interrupted commit or check was making durable, and nothing else.
// `dur` is what the next open serves. While the power is off, `(a, b)` is the write the
// power loss interrupted, so the state says which write a crash may make durable.

// How many values a key takes, absent (0) included.
const NV: Int;

// A key's value: 0 is absent.
type V = 0..NV;

struct State {
    a: Int,
    b: Int,
    up: Bool,
    dur: (Int, Int),
}

impl State {
    action init() -> State {
        State { a: 0, b: 0, up: true, dur: (0, 0) }
    }

    // A commit that returns: a durable one is what an open serves from now on.
    action commit(self, a: V, b: V, durable: Bool) -> State {
        require self.up;
        State { a: a, b: b, up: true, dur: if durable { (a, b) } else { self.dur } }
    }

    // check_integrity makes what the database shows durable.
    action check(self) -> State {
        require self.up;
        State { ..self, dur: (self.a, self.b) }
    }

    // The power goes while the database makes `(a, b)` durable: a commit of `(a, b)`, or a
    // check, which makes what the database shows durable (`(a, b)` is `(self.a, self.b)`).
    // The write in flight is what the store shows until the next open, which serves it or
    // the durable state before. So a power loss never serves a value no write carried, and
    // never drops a durable commit: `specs/redb/breaks/torn.spock` does both and must fail.
    action crash(self, a: V, b: V) -> State {
        require self.up;
        any keep: Bool {
            State { a: a, b: b, up: false, dur: if keep { (a, b) } else { self.dur } }
        }
    }

    // The power goes while nothing is made durable.
    action halt(self) -> State {
        require self.up;
        State { ..self, up: false }
    }

    // An open serves the durable state.
    action open(self) -> State {
        require !self.up;
        let (a, b) = self.dur;
        State { ..self, a: a, b: b, up: true }
    }

    action next(self) -> State {
        any {
            any a: V { any b: V { any durable: Bool { self.commit(a, b, durable) } } },
            self.check(),
            any a: V { any b: V { self.crash(a, b) } },
            self.halt(),
            self.open(),
        }
    }
}

spec main {
    init = State::init;
    next = State::next;
}
```
<!-- /item -->

<!-- item: redb.as_store -->
[`specs/redb/redb.spock:492-497`](https://github.com/joshvera/conformance-testbed/blob/890601b2a231481ed7331ac272c8feaec3bfbf9e/specs/redb/redb.spock#L492-L497) (testbed)

```rust
    // The store this is: what it shows, and what an open would serve (the primary while up;
    // what recovery serves from the image while down).
    fn as_store(self) -> store::State {
        let d = if self.up { prim(self.hdr) } else { prim(served(self.img, self.base)) };
        store::State { a: self.a, b: self.b, up: self.up, dur: self.hist[d] }
    }
```
<!-- /item -->

<!-- item: redb.cert_noevict -->
[`specs/redb/redb.spock:548-553`](https://github.com/joshvera/conformance-testbed/blob/890601b2a231481ed7331ac272c8feaec3bfbf9e/specs/redb/redb.spock#L548-L553) (testbed)

```rust
// Longer runs with fewer values: four and five versions, a key absent or holding one value.
// Without evictions (redb's default cache in these walks writes nothing back early).
model cert_noevict {
    ..cert;
    const EVICT = false;
}
```
<!-- /item -->

<!-- item: redb.cert5 -->
[`specs/redb/redb.spock:561-564`](https://github.com/joshvera/conformance-testbed/blob/890601b2a231481ed7331ac272c8feaec3bfbf9e/specs/redb/redb.spock#L561-L564) (testbed)

```rust
model cert5 {
    ..cert4;
    const VMAX = 5;
}
```
<!-- /item -->

<!-- item: redb.cert_strict -->
[`specs/redb/redb.spock:543-546`](https://github.com/joshvera/conformance-testbed/blob/890601b2a231481ed7331ac272c8feaec3bfbf9e/specs/redb/redb.spock#L543-L546) (testbed)

```rust
model cert_strict {
    ..cert;
    type Disk = Strict;
}
```
<!-- /item -->

<details>
<summary>Complete protocol, including disk handlers, crash paths and inherited settings</summary>

<!-- item: redb.protocol -->
[`specs/redb/redb.spock:1-564`](https://github.com/joshvera/conformance-testbed/blob/890601b2a231481ed7331ac272c8feaec3bfbf9e/specs/redb/redb.spock#L1-L564) (testbed)

```rust
// redb (cberner/redb) as a key-value store over a disk that is an effect (Vrai, F0014).
//
// The model is a two-key store whose commits go through redb's commit protocol at the
// `StorageBackend` boundary: every call the database makes there is one operation `io` of
// the interface `Disk`, and the disk's crash behaviour is the handler. A commit writes the
// header (two commit slots, the primary bit, the two-phase and recovery flags), the data
// pages, and syncs; a crash keeps the synced image plus any subset of the writes since the
// last sync; reopening reads that image and runs redb's recovery (finalize the header,
// rebuild the allocator unless the primary is the creation, a two-phase repair commit,
// mark the file in use). See crates/drivers/redb for the driver and spikes/redb-ops for how
// the protocol was read off redb 5f36b26.
//
// Versions. Every commit gets a version id (`n`), durable or not, and so does the repair
// commit an open makes; `hist` is each version's data. A header slot names a version. The
// driver maps redb's transaction ids to versions in the order they first appear.
//
// What a power loss takes is an argument: `at` is the index, in the action's own list of
// `io` operations, of the first one the disk does not perform; `at` past the end is no crash.
// Every operation from `at` on is called with `fail` and reports `Off(img)`, `img` the image that survived (the driver
// says which writes it kept; the handler checks that some subset of the unsynced writes,
// applied in order, gives it).

use store { const NV = NV; }

// Versions a model may name: a step that would name a newer one is not taken (a bound for
// checking; the walks' is out of reach).
const VMAX: Int;

// How many values a key takes, absent (0) included.
const NV: Int;
// Whether redb's cache may write pages back early (evict them): before and between a
// transaction's file extensions, including an aborted transaction's (`W::Evict`).
const EVICT: Bool;

// A key's value: 0 is absent.
type V = 0..NV;
// Where a power loss cuts an action's operations (past the last one: no crash).
type At = 0..16;

struct Hdr {
    primary: Int,
    s0: Int,
    s1: Int,
    two_phase: Bool,
    recovery: Bool,
}

// One call at the StorageBackend boundary: `set_len` up or down, a header write (offset 0),
// a run of data-page writes for a version, a run of data pages of a version written before
// the action's first header write (pages redb's cache wrote back early; -1 for an aborted
// transaction's), `sync_data`.
type W = | Grow | Trim | Header(Hdr) | Pages(Int) | Evict(Int) | Sync;

// What a disk holds: the last header written and the versions whose pages are all there.
struct Img {
    hdr: Hdr,
    pages: Set<Int>,
}

type Power = | On | Off(Img);

interface Disk {
    action new() -> Disk;
    action io(self, w: W, fail: Bool) -> (Disk, Power);
    // The reads of an action (redb's `read` calls, from the end of the last action to the end
    // of this one): whether every one returned what the disk holds, the bytes last written
    // there since the image a power loss left.
    action reads(self) -> (Disk, Bool);
}

fn init_hdr() -> Hdr {
    Hdr { primary: 0, s0: 0, s1: 0, two_phase: true, recovery: true }
}

fn apply(img: Img, w: W) -> Img {
    match w {
        W::Header(h) => Img { ..img, hdr: h },
        W::Pages(c) => Img { ..img, pages: img.pages | {c} },
        W::Grow => img,
        W::Trim => img,
        W::Evict(c) => img,
        W::Sync => img,
    }
}

fn apply_all(img: Img, ws: Seq<W>) -> Img {
    if ws.len() == 0 { img } else { apply_all(apply(img, ws.head()), ws.tail()) }
}

// Every image a power loss can leave: the synced image plus some subset of the writes since,
// in order. Pages of a version the cache wrote back early may be all its tree needs (whether
// they are is redb's checksums' to say), so one kept makes the version whole or not.
fn survivors(img: Img, ws: Seq<W>) -> Set<Img> {
    if ws.len() == 0 {
        {img}
    } else {
        let early = match ws.head() {
            W::Evict(c) => if c >= 0 { survivors(Img { ..img, pages: img.pages | {c} }, ws.tail()) } else { ({}) },
            _ => ({}),
        };
        survivors(img, ws.tail()) | survivors(apply(img, ws.head()), ws.tail()) | early
    }
}

// A disk whose writes since the last sync survive a power loss in any subset (the page cache
// writes back in any order).
struct Reorder {
    durable: Img,
    pending: Seq<W>,
    dead: Bool,
}

impl Reorder {
    action new() -> Reorder {
        Reorder { durable: Img { hdr: init_hdr(), pages: {0} }, pending: [], dead: false }
    }

    action reads(self) -> (Reorder, Bool) {
        (self, true)
    }

    action io(self, w: W, fail: Bool) -> (Reorder, Power) {
        if fail && self.dead {
            (self, Power::Off(self.durable))
        } else if fail {
            any img in survivors(self.durable, self.pending) {
                (Reorder { durable: img, pending: [], dead: true }, Power::Off(img))
            }
        } else {
            match w {
                W::Sync => (Reorder { durable: apply_all(self.durable, self.pending), pending: [], dead: false }, Power::On),
                W::Header(h) => (Reorder { ..self, pending: self.pending.push(w), dead: false }, Power::On),
                W::Pages(c) => (Reorder { ..self, pending: self.pending.push(w), dead: false }, Power::On),
                W::Grow => (Reorder { ..self, dead: false }, Power::On),
                W::Evict(c) => (Reorder { ..self, pending: self.pending.push(w), dead: false }, Power::On),
                W::Trim => (Reorder { ..self, dead: false }, Power::On),
            }
        }
    }
}

// A disk that loses everything since the last sync (writes reach it only at a sync).
struct Strict {
    durable: Img,
    pending: Seq<W>,
    dead: Bool,
}

impl Strict {
    action new() -> Strict {
        Strict { durable: Img { hdr: init_hdr(), pages: {0} }, pending: [], dead: false }
    }

    action reads(self) -> (Strict, Bool) {
        (self, true)
    }

    action io(self, w: W, fail: Bool) -> (Strict, Power) {
        if fail {
            (Strict { durable: self.durable, pending: [], dead: true }, Power::Off(self.durable))
        } else {
            match w {
                W::Sync => (Strict { durable: apply_all(self.durable, self.pending), pending: [], dead: false }, Power::On),
                W::Header(h) => (Strict { ..self, pending: self.pending.push(w), dead: false }, Power::On),
                W::Pages(c) => (Strict { ..self, pending: self.pending.push(w), dead: false }, Power::On),
                W::Grow => (Strict { ..self, dead: false }, Power::On),
                W::Evict(c) => (Strict { ..self, dead: false }, Power::On),
                W::Trim => (Strict { ..self, dead: false }, Power::On),
            }
        }
    }
}

fn slot(h: Hdr, i: Int) -> Int {
    if i == 0 { h.s0 } else { h.s1 }
}

fn with_slot(h: Hdr, i: Int, c: Int) -> Hdr {
    if i == 0 { Hdr { ..h, s0: c } } else { Hdr { ..h, s1: c } }
}

fn prim(h: Hdr) -> Int {
    slot(h, h.primary)
}

fn sec(h: Hdr) -> Int {
    slot(h, 1 - h.primary)
}

fn opt(b: Bool, w: W) -> Seq<W> {
    if b { [w] } else { [] }
}

// A transaction body's operations: `g` file extensions (each synced before anything is
// written), and before each and after the last, if bit k of `m` is set, a run `w` of data
// pages that redb's cache wrote back early (evicted). `m` ranges over 0..evictions(g).
fn body(g: Int, m: Int, w: W) -> Seq<W> {
    let e = opt(m % 2 == 1, w);
    if g == 0 {
        e
    } else if g == 1 {
        e ++ [W::Grow, W::Sync] ++ opt((m / 2) % 2 == 1, w)
    } else {
        e ++ [W::Grow, W::Sync] ++ opt((m / 2) % 2 == 1, w) ++ [W::Grow, W::Sync] ++ opt((m / 4) % 2 == 1, w)
    }
}

fn evictions(g: Int) -> Int {
    if !EVICT { 1 } else if g == 0 { 2 } else if g == 1 { 4 } else { 8 }
}

fn swap(h: Hdr) -> Hdr {
    Hdr { ..h, primary: 1 - h.primary }
}

// The header an open finalizes: a one-phase primary loses to a newer secondary (a crash after
// the first header write of a commit; the slots are ordered by version).
fn sel(h: Hdr) -> Hdr {
    if !h.two_phase && sec(h) > prim(h) { swap(h) } else { h }
}

// Whether version `v`'s pages are all on the disk: an open's repair commit writes no pages, its
// roots are those of the version it repaired (`base`).
fn has(pages: Set<Int>, base: Map<Int, Int>, v: Int) -> Bool {
    if v in pages { true } else if base.contains_key(v) { has(pages, base, base[v]) } else { false }
}

// The header an open serves from: the finalized one, unless its one-phase primary's pages did
// not all reach the disk (the root checksum fails), then the other slot.
fn served(img: Img, base: Map<Int, Int>) -> Hdr {
    let h = sel(img.hdr);
    if h.two_phase || has(img.pages, base, prim(h)) { h } else { swap(h) }
}

// Nothing was ever committed: both slots are creation's.
fn never(h: Hdr) -> Bool {
    h.s0 == 0 && h.s1 == 0
}

// The operations of an open of `img` that serves header `h`, `r` the repair commit's version: finalize the header
// (if the image needs recovery), then, unless nothing was ever committed, clear the recovery
// flag after rebuilding the allocator, a two-phase repair commit, and set the flag again.
fn open_ops(img: Img, h: Hdr, r: Int) -> Seq<W> {
    let fin = if img.hdr.recovery { [W::Header(sel(img.hdr)), W::Sync] } else { [] };
    if never(h) {
        fin ++ [W::Header(Hdr { ..h, recovery: true }), W::Sync]
    } else {
        let hc = Hdr { ..h, recovery: false };
        let hr1 = with_slot(hc, 1 - hc.primary, r);
        let hr2 = Hdr { ..hr1, primary: 1 - hr1.primary, two_phase: true };
        fin ++ [W::Header(hc), W::Sync, W::Header(hr1), W::Sync, W::Header(hr2), W::Sync,
                W::Header(Hdr { ..hr2, recovery: true }), W::Sync]
    }
}

// The in-memory header after a successful open that serves header `h`.
fn open_hdr(h: Hdr, r: Int) -> Hdr {
    if never(h) {
        Hdr { ..h, recovery: true }
    } else {
        let hr1 = with_slot(h, 1 - h.primary, r);
        Hdr { ..hr1, primary: 1 - hr1.primary, two_phase: true, recovery: true }
    }
}

struct State {
    // What the database shows (observed while it is up).
    a: Int,
    b: Int,
    up: Bool,
    // Version -> (a, b).
    hist: Map<Int, (Int, Int)>,
    n: Int,
    // redb's in-memory header.
    hdr: Hdr,
    // The latest non-durable commit not yet made durable, or -1.
    pend: Int,
    // The image a power loss left.
    img: Img,
    // The version each repair commit an open made was made from (it has that version's
    // roots; the next open from the same version, finding it the secondary still, makes the
    // same commit again).
    base: Map<Int, Int>,
    disk: Disk,
}

impl State {
    action init() -> State {
        let d = Disk::new();
        State {
            a: 0, b: 0, up: true, hist: {0 -> (0, 0)}, n: 0, hdr: init_hdr(), pend: -1,
            img: Img { hdr: init_hdr(), pages: {0} }, base: {}, disk: d,
        }
    }

    // Does the operations `ws` in order, the one at index `at` (if any) and every later one
    // after the power is lost, then the action's reads. The power after the last operation
    // says whether it was lost.
    action run(self, ws: Seq<W>, at: Int) -> (State, Power) {
        let (s, pw) = self.writes(ws, at);
        // The handlers say every read is fresh; a trace that says otherwise has no behavior.
        let (d, fresh) = s.disk.reads();
        (State { ..s, disk: d }, pw)
    }

    action writes(self, ws: Seq<W>, at: Int) -> (State, Power) {
        if ws.len() == 0 {
            (self, Power::On)
        } else {
            let (d0, p0) = self.disk.io(ws[0], at <= 0);
            if ws.len() == 1 {
                (State { ..self, disk: d0 }, p0)
            } else {
                let (d1, p1) = d0.io(ws[1], at <= 1);
                if ws.len() == 2 {
                    (State { ..self, disk: d1 }, p1)
                } else {
                    let (d2, p2) = d1.io(ws[2], at <= 2);
                    if ws.len() == 3 {
                        (State { ..self, disk: d2 }, p2)
                    } else {
                        let (d3, p3) = d2.io(ws[3], at <= 3);
                        if ws.len() == 4 {
                            (State { ..self, disk: d3 }, p3)
                        } else {
                            let (d4, p4) = d3.io(ws[4], at <= 4);
                            if ws.len() == 5 {
                                (State { ..self, disk: d4 }, p4)
                            } else {
                                let (d5, p5) = d4.io(ws[5], at <= 5);
                                if ws.len() == 6 {
                                    (State { ..self, disk: d5 }, p5)
                                } else {
                                    let (d6, p6) = d5.io(ws[6], at <= 6);
                                    if ws.len() == 7 {
                                        (State { ..self, disk: d6 }, p6)
                                    } else {
                                        let (d7, p7) = d6.io(ws[7], at <= 7);
                                        if ws.len() == 8 {
                                            (State { ..self, disk: d7 }, p7)
                                        } else {
                                            let (d8, p8) = d7.io(ws[8], at <= 8);
                                            if ws.len() == 9 {
                                                (State { ..self, disk: d8 }, p8)
                                            } else {
                                                let (d9, p9) = d8.io(ws[9], at <= 9);
                                                if ws.len() == 10 {
                                                    (State { ..self, disk: d9 }, p9)
                                                } else {
                                                    let (d10, p10) = d9.io(ws[10], at <= 10);
                                                    if ws.len() == 11 {
                                                        (State { ..self, disk: d10 }, p10)
                                                    } else {
                                                        let (d11, p11) = d10.io(ws[11], at <= 11);
                                                        if ws.len() == 12 {
                                                            (State { ..self, disk: d11 }, p11)
                                                        } else {
                                                            let (d12, p12) = d11.io(ws[12], at <= 12);
                                                            (State { ..self, disk: d12 }, p12)
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    // A write transaction that sets both keys (0 deletes) and commits, durably or not, in one
    // or two phases. What else redb does is the handler's to choose and the log's to say: the
    // body's file extensions and evicted pages (`g`, `m`), and a trim of free space at the
    // end of the file.
    action commit(self, a: V, b: V, durable: Bool, two_phase: Bool, at: At) -> State {
        require self.up && self.n < VMAX;
        let c = self.n + 1;
        let p = self.hdr.primary;
        let h1 = with_slot(self.hdr, 1 - p, c);
        let h2 = Hdr { ..h1, primary: 1 - p, two_phase: two_phase };
        any g in 0..3 {
            any m in 0..evictions(g) {
                any shrink: Bool {
                    let ws = if !durable {
                        body(g, m, W::Evict(c))
                    } else if two_phase {
                        body(g, m, W::Evict(c)) ++ [W::Header(h1), W::Pages(c), W::Sync, W::Header(h2), W::Sync] ++ opt(shrink, W::Trim)
                    } else {
                        body(g, m, W::Evict(c)) ++ [W::Header(h2), W::Pages(c), W::Sync] ++ opt(shrink, W::Trim)
                    };
                    let (s, pw) = self.run(ws, at);
                    match pw {
                        // A durable commit that freed pages leaves a non-durable epilogue
                        // commit of the same data (`epi`), which a check makes durable.
                        Power::On => any epi: Bool {
                            State {
                                ..s, a: a, b: b, hist: s.hist.update(c, (a, b)), n: c,
                                hdr: if durable { h2 } else { h1 },
                                pend: if durable && !epi { -1 } else { c },
                            }
                        },
                        // While down, `(a, b)` is the write the power cut (store::crash).
                        Power::Off(img) => State { ..s, a: a, b: b, up: false, img: img, hist: s.hist.update(c, (a, b)), n: c },
                    }
                }
            }
        }
    }

    // A write transaction that sets both keys and aborts: what it grew is given back. Pages
    // the cache evicted belong to no version.
    action abort(self, a: V, b: V, at: At) -> State {
        require self.up;
        any g in 0..3 {
            any m in 0..evictions(g) {
            any t: Bool {
                let (s, pw) = self.run(body(g, m, W::Evict(0 - 1)) ++ opt(t, W::Trim), at);
                match pw {
                    Power::On => s,
                    Power::Off(img) => State { ..s, up: false, img: img },
                }
            }
            }
        }
    }

    // Database::check_integrity: a non-durable commit still pending is made durable by a
    // one-phase commit of the live data, a new version; otherwise the header is written clear
    // of the recovery flag and set again.
    action check(self, at: At) -> State {
        require self.up && self.n < VMAX;
        let p = self.hdr.primary;
        let c = self.n + 1;
        let h = Hdr { ..with_slot(self.hdr, 1 - p, c), primary: 1 - p, two_phase: false };
        any g in 0..3 {
            any m in 0..(if self.pend >= 0 { evictions(g) } else { 1 }) {
            any pages: Bool {
                // A pending commit's data pages are written, unless its data is the durable
                // version's (an epilogue), whose pages are on the disk already. Without this
                // the header names a version with no pages and an open falls back past it
                // (breaks/check-skips-pages.patch).
                require pages || self.pend < 0 || self.hist[self.pend] == self.hist[prim(self.hdr)];
                any shrink: Bool {
                    let ws = if self.pend >= 0 {
                        body(g, m, W::Evict(c)) ++ [W::Header(h)] ++ opt(pages, W::Pages(c)) ++ [W::Sync] ++ opt(shrink, W::Trim)
                    } else {
                        [W::Sync, W::Header(Hdr { ..self.hdr, recovery: false }), W::Sync, W::Header(self.hdr), W::Sync]
                    };
                    let (s, pw) = self.run(ws, at);
                    let hist = if self.pend >= 0 { s.hist.update(c, (self.a, self.b)) } else { s.hist };
                    let n = if self.pend >= 0 { c } else { s.n };
                    match pw {
                        Power::On => if self.pend >= 0 { State { ..s, hist: hist, n: n, hdr: h, pend: -1 } } else { s },
                        Power::Off(img) => State { ..s, up: false, img: img, hist: hist, n: n },
                    }
                }
            }
            }
        }
    }

    // Opens the image the power loss left (Database::create on the same backend).
    action reopen(self, at: At) -> State {
        require !self.up && self.n < VMAX;
        let img = self.img;
        let h = served(img, self.base);
        let rec = prim(h);
        // Nothing was ever committed: no repair commit.
        let fresh = never(h);
        // The repair commit from `rec` is the same commit as an earlier open's from `rec` (same
        // roots, same transaction id), when that one is still the secondary: no new version.
        let again = self.base.contains_key(sec(h)) && self.base[sec(h)] == rec;
        let new = !fresh && !again;
        let r = if fresh { self.n } else if again { sec(h) } else { self.n + 1 };
        let (ra, rb) = self.hist[rec];
        let hist = if new { self.hist.update(r, (ra, rb)) } else { self.hist };
        let base = if new { self.base.update(r, rec) } else { self.base };
        let n = if new { r } else { self.n };
        let (s, pw) = self.run(open_ops(img, h, r), at);
        match pw {
            Power::On => State {
                ..s, up: true, a: ra, b: rb, hist: hist, n: n, base: base, hdr: open_hdr(h, r), pend: -1,
            },
            Power::Off(img2) => State { ..s, img: img2, hist: hist, n: n, base: base },
        }
    }

    // The store this is: what it shows, and what an open would serve (the primary while up;
    // what recovery serves from the image while down).
    fn as_store(self) -> store::State {
        let d = if self.up { prim(self.hdr) } else { prim(served(self.img, self.base)) };
        store::State { a: self.a, b: self.b, up: self.up, dur: self.hist[d] }
    }

    // The reads redb made since the last step's own, checked on their own (after a step redb
    // refused or panicked in, whose line the trace cannot have): nothing else changes.
    action audit(self) -> State {
        let (d, fresh) = self.disk.reads();
        State { ..self, disk: d }
    }

    action next(self) -> State {
        any {
            self.audit(),
            any a: V { any b: V { any durable: Bool { any two_phase: Bool { any at: At {
                self.commit(a, b, durable, two_phase, at)
            } } } } },
            any a: V { any b: V { any at: At { self.abort(a, b, at) } } },
            any at: At { self.check(at) },
            any at: At { self.reopen(at) },
        }
    }
}

model walk {
    type Disk = Reorder;
    const VMAX = 1000000000;
    const NV = 3;
    const EVICT = true;
    init = State::init;
    next = State::next;
}

model strict {
    ..walk;
    type Disk = Strict;
}

// Bounded to `VMAX` versions, the store refines `store::main`: commits are atomic, and a power
// loss leaves the last durable state or the one being made durable (Reorder and Strict alike).
model cert {
    ..walk;
    const VMAX = 3;
    // At the bound, nothing is enabled.
    deadlock = false;
    refines = [store::main via State::as_store];
}

model cert_strict {
    ..cert;
    type Disk = Strict;
}

// Longer runs with fewer values: four and five versions, a key absent or holding one value.
// Without evictions (redb's default cache in these walks writes nothing back early).
model cert_noevict {
    ..cert;
    const EVICT = false;
}

model cert4 {
    ..cert_noevict;
    const VMAX = 4;
    const NV = 2;
}

model cert5 {
    ..cert4;
    const VMAX = 5;
}
```
<!-- /item -->

</details>

**Check.**

1. Which down-state field rules out the historical torn pair? Could the
   abstract state alone distinguish a halt from a crash writing the visible pair?
2. Why does the repair mapping preserve the pair that an open serves?
3. Why can a strict run inherit early eviction without growing the same
   pending queue as Reorder? Where does `cert5` get its value bound?

**For Josh.** [#259](https://github.com/vrai-lang/vrai/issues/259) awaits
human review. The [property inventory](../F0023-property-ledger.md#shortcuts)
records the three requests as omitted from the current differential.

---

## C9. raft-rs: the committed-log spec

**Claim.** `raftrs.spock`'s `cert3` (3 nodes, restarts reloading Storage) refines the committed
log of `raftrs_commit.spock`; `cert3_small`'s certificate passes the Lean checker.
This evidence is pinned to testbed `21f8d8c`, now in main's history. Later
changes to the model are outside the pinned result.

<!-- item: raftrs.commit -->
[`specs/raftrs/raftrs_commit.spock:1-33`](https://github.com/joshvera/conformance-testbed/blob/21f8d8c/specs/raftrs/raftrs_commit.spock#L1-L33) (testbed)

```rust
// The committed log of raft-rs, abstractly (F0014 case study): the terms of the entries
// committed so far. A step commits one more entry or two, of any term up to MAX_TERM; nothing
// is ever uncommitted. raftrs.spock's `cert3` refines it, with every node's MemStorage a
// Storage handler and restarts reloading it.
const MAX_TERM: Int;

struct State {
    c: Seq<Int>,
}

impl State {
    action init() -> State {
        State { c: [] }
    }

    action commit(self) -> State {
        any t in 0..=MAX_TERM {
            any {
                State { c: self.c.push(t) },
                any u in t..=MAX_TERM { State { c: self.c.push(t).push(u) } },
            }
        }
    }

    action next(self) -> State {
        self.commit()
    }
}

spec main {
    init = State::init;
    next = State::next;
}
```
<!-- /item -->

<!-- item: raftrs.as_commit -->
[`specs/raftrs/raftrs.spock:2486-2492`](https://github.com/joshvera/conformance-testbed/blob/21f8d8c/specs/raftrs/raftrs.spock#L2486-L2492) (testbed)

```rust
    // Committed entries agree (where both logs still hold them).
    // The terms of the longest committed prefix (cert3's refinement mapping).
    fn as_commit(self) -> raftrs_commit::State {
        let c = { self.node[a].commit for a: Node }.max();
        let a = choose a: Node { self.node[a].commit == c };
        raftrs_commit::State { c: [self.node[a].log[i].term for i in 0..c] }
    }
```
<!-- /item -->

<!-- item: raftrs.cert3 -->
[`specs/raftrs/raftrs.spock:2706-2721`](https://github.com/joshvera/conformance-testbed/blob/21f8d8c/specs/raftrs/raftrs.spock#L2706-L2721) (testbed)

```rust
// A certified model (F0014 case study): three nodes with restarts, each restart loading the
// node's Storage, refine the committed log of raftrs_commit.spock. The step is guarded by
// `bounded` and MAX_NET rather than by constraints, which certificates refuse: 770,206
// states (4,034,040 with PRE_VOTE on). spock checks the refinement; the Lean checker can't
// read it yet (no sequence comprehensions), and emitting the certificate needs more than
// 15 GB at this size.
model cert3 {
    ..small;
    const MAX_TERM = 1;
    const MAX_LOG = 1;
    const PRE_VOTE = false;
    const ELECTION = 2;
    const HEARTBEAT = 1;
    next = State::next_cert;
    refines = [raftrs_commit::main via State::as_commit];
}
```
<!-- /item -->

<!-- item: raftrs.cert3_small -->
[`specs/raftrs/raftrs.spock:2723-2728`](https://github.com/joshvera/conformance-testbed/blob/21f8d8c/specs/raftrs/raftrs.spock#L2723-L2728) (testbed)

```rust
// cert3 with logs bounded at no entries before a step (so at most one, the new leader's empty
// entry or a proposal): 16,002 states, whose certificate (64 MB) the Lean checker passes.
model cert3_small {
    ..cert3;
    const MAX_LOG = 0;
}
```
<!-- /item -->

**Check.**

1. The spec says the committed log only grows by appends. Terms are free across steps (a later
   commit may carry a lower term), within the one bound `MAX_TERM`. Is "append only" the
   property you want this case study to carry?
2. `as_commit` maps the log of one node with the largest commit index (`choose`). The
   refinement alone does not say nodes agree on committed entries; that is the separate
   invariant `committed_agree` on the concrete model. Should the abstract spec carry it?
3. The Lean-checked instance, `cert3_small`, has logs of at most one entry before a step. Is the
   claim worded to that size? The certificate route was later removed from vrai (F0018 M12):
   which checker would run it today?

---

## C10. Paxos: the consensus spec the refinement chain ends in (optional)

**Claim.** `paxos.spock` refines `voting.spock`, which refines `consensus.spock`, a port of
Lamport's `Consensus.tla`.

<!-- item: paxos.consensus -->
[`specs/paxos/consensus.spock:1-78`](https://github.com/joshvera/conformance-testbed/blob/4fe6f53/specs/paxos/consensus.spock#L1-L78) (testbed)

```rust
// Consensus at its most abstract: at most one value is ever chosen. A port of the
// Consensus.tla of tlaplus/Examples specifications/Paxos, PaxosHowToWinATuringAward and
// byzpaxos, which are the same specification, with their models. TypeOK is the declared
// types.

type Value;

// ValueNonempty: there is a value.
fn value_nonempty() -> Bool {
    !{ v for v: Value }.is_empty()
}

struct State {
    chosen: Set<Value>,
}

impl State {
    action init() -> State {
        State { chosen: {} }
    }

    // Paxos/MCConsensus's ISpec starts in every state where the invariant holds, so TLC
    // checks that it is inductive.
    action init_inv() -> State {
        any chosen in { v for v: Value }.subsets() {
            let s = State { chosen };
            require s.inv();
            s
        }
    }

    action next(self) -> State {
        require self.chosen.is_empty();
        any v: Value { State { chosen: {v} } }
    }

    fn inv(self) -> Bool {
        self.chosen.len() <= 1
    }

    fn success() -> Temporal {
        eventually(|s: State| !s.chosen.is_empty())
    }
}

// Spec, which voting.spock and vote_proof.spock refine.
spec main {
    init = State::init;
    next = State::next;
}

model inductive {
    type Value = {a, b, c};
    init = State::init_inv;
    next = State::next;
    assumptions = [value_nonempty];
    invariants = [State::inv];
    deadlock = false;
}

model three_values {
    type Value = {a, b, c};
    spec = main;
    assumptions = [value_nonempty];
    invariants = [State::inv];
    deadlock = false;
}

model live {
    type Value = {v1, v2, v3};
    init = State::init;
    next = State::next;
    assumptions = [value_nonempty];
    invariants = [State::inv];
    properties = [State::success];
    fairness = [weakly_fair(State::next)];
    deadlock = false;
}
```
<!-- /item -->

**Check.**

1. `next` chooses once and is then disabled; `inv` is at most one chosen value. Faithful to
   `Consensus.tla`?
2. `spec main` has no fairness, so refinement to it carries no liveness; `success` is checked
   only in the `live` model.
