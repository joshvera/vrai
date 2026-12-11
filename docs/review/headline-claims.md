# Reading packet: the statements behind vrai's headline claims

**Purpose.** Lean checks that each proof proves its statement. Nothing checks that the
statement says what the README claims. This packet collects, for each headline claim, the
definitions and theorem statements it rests on and the abstract specs it is about, so that a
person can read them against the claim. The sign-offs are recorded in
[`REVIEW.md`](../../REVIEW.md).

**What a sign-off means.** "I read these declarations, and under the stated trust base they say
what the claim says." It is not a check of the proofs (the kernel does that), and it does not
cover `TypedTLA.eval` or the rest of `elabModel`, which stay trusted definitions.

**How to read.** One section per claim: the claim as stated, a gloss, the excerpts, then
questions to answer while reading. The questions point at places where I think the statement
may be weaker or narrower than the claim; each is something to confirm or refute, not a
finding. Items marked *optional* support the core excerpts and can be skipped on a first pass.

**Size.** Core: about 330 lines of Lean and 150 lines of `.spock`, docstrings included.
Optional: about 340 more. Theorems are shown up to `:=`; the proof is not part of the review.

**Excerpts are generated.** Each block below is the exact text of the named declaration,
filled in by `python3 tools/review/review.py render` from
[`items.toml`](items.toml). `review.py check` fails when a block no longer matches the code,
or when a declaration under a signed-off claim has changed since the commit it was signed at.

**Commits.** No TLC, Apalache, fuzztla or generic checker is involved.

| Source | Commit | Note |
|---|---|---|
| joshvera/vrai `main` | `3921fb5` | C1 to C4, C6, C7 |
| joshvera/vrai PR 67 | `9a8f65c` | C5, open when this was written |
| joshvera/conformance-testbed `main` | `4fe6f53` | C8, C10 |
| joshvera/conformance-testbed `claude/project-thread-b12j1d` | `21f8d8c` | C9, not merged |

**Not in this packet.** The effect discipline (opacity, linearity, commit rule): the Rust check
users run is a first pass "nothing relies on" (`docs/discipline.md`), and the proved checker
(`formal/Discipline`) deserves its own packet. `TypedTLA.eval` and the expression half of
`elabModel` (`elabE`, about 440 lines): trusted, too large for this pass.

---

## C1. Safety verdicts: ok, invariant violation, deadlock

**Claim.** "Proved in Lean, with no `sorry`, for each model CI runs: safety, ..., and
violations, computed in Lean from the model's elaborated meaning." (`README.md`)

**Gloss.** `ElabSafe file m` says: `elabModel` accepts model `m` of the file, the result has no
constraints, step properties or terminal predicate, and it is `Safe`. `Safe` says: the
assumptions hold, `init` does not err and yields at least one state, and every reachable state
(from `init`, by `next` or stutter) steps without error, has every invariant evaluate to
`true`, and has a successor when deadlock is checked. `ElabUnsafe` is the negation, and
`ElabSafeC` is the same with constraints, step properties and a terminal predicate. `rep_sound`
is the one soundness theorem every search instantiates.

<!-- item: model -->
[`formal/Pipeline/Pipeline/Model.lean:42-62`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/Model.lean#L42-L62)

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
```
<!-- /item -->

<!-- item: model.Init -->
[`formal/Pipeline/Pipeline/Model.lean:88-88`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/Model.lean#L88-L88)

```lean
def Init (M : Model) (s : Val) : Prop := s ∈ (M.evA (fun _ => none) M.init).1
```
<!-- /item -->

<!-- item: model.Next -->
[`formal/Pipeline/Pipeline/Model.lean:93-93`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/Model.lean#L93-L93)

```lean
def Next (M : Model) (s s' : Val) : Prop := s' ∈ (M.evA (env s) M.next).1
```
<!-- /item -->

<!-- item: model.Holds -->
[`formal/Pipeline/Pipeline/Model.lean:95-96`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/Model.lean#L95-L96)

```lean
/-- Every invariant evaluates to `true` at `s`. -/
def Holds (M : Model) (s : Val) : Prop := ∀ φ ∈ M.invs, M.ev (env s) φ = .ok (.bool true)
```
<!-- /item -->

<!-- item: model.NotDead -->
[`formal/Pipeline/Pipeline/Model.lean:98-99`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/Model.lean#L98-L99)

```lean
/-- `s` has a successor, when the model checks deadlock. -/
def NotDead (M : Model) (s : Val) : Prop := M.deadlock = true → (M.evA (env s) M.next).1 ≠ []
```
<!-- /item -->

<!-- item: model.Global -->
[`formal/Pipeline/Pipeline/Model.lean:101-104`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/Model.lean#L101-L104)

```lean
/-- The facts about a model that no state carries. -/
def Global (M : Model) : Prop :=
  (∀ φ ∈ M.assumes, M.ev (fun _ => none) φ = .ok (.bool true)) ∧
  (M.evA (fun _ => none) M.init).2 = false ∧ ∃ s, M.Init s
```
<!-- /item -->

<!-- item: model.Local -->
[`formal/Pipeline/Pipeline/Model.lean:106-108`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/Model.lean#L106-L108)

```lean
/-- What holds at a reachable state. -/
def Local (M : Model) (s : Val) : Prop :=
  (M.evA (env s) M.next).2 = false ∧ M.Holds s ∧ M.NotDead s
```
<!-- /item -->

<!-- item: model.Safe -->
[`formal/Pipeline/Pipeline/Model.lean:112-116`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/Model.lean#L112-L116)

```lean
/-- **The verdict "holds"**: the assumptions hold, `init` does not err and has a state, and
every reachable state steps without error, satisfies every invariant, and (when checked) has
a successor. -/
def Safe (M : Model) : Prop :=
  M.Global ∧ ∀ s, Reachable M.Init M.Next s → M.Local s
```
<!-- /item -->

<!-- item: tt.reachable -->
[`formal/TypedTLA/TypedTLA/Inductive.lean:896-899`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/TypedTLA/TypedTLA/Inductive.lean#L896-L899)

```lean
/-- Reachability in a transition system with stuttering (`R ∪ Id`). -/
inductive Reachable {S : Type} (I : S → Prop) (R : S → S → Prop) : S → Prop where
  | init {s} : I s → Reachable I R s
  | step {s s'} : Reachable I R s → (R s s' ∨ s' = s) → Reachable I R s'
```
<!-- /item -->

<!-- item: OfElab -->
[`formal/Pipeline/Pipeline/Surface/Verify.lean:37-39`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/Surface/Verify.lean#L37-L39)

```lean
/-- `elabModel` accepts model `name` of `file`, and `P` holds of what it gives. -/
def OfElab (file : File) (name : String) (P : Model → Prop) : Prop :=
  ∃ M, elabModel file name = .ok M ∧ P M
```
<!-- /item -->

<!-- item: ElabSafe -->
[`formal/Pipeline/Pipeline/Surface/Verify.lean:41-44`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/Surface/Verify.lean#L41-L44)

```lean
/-- **A spock model without constraints, step properties or a terminal predicate is safe**:
its elaboration is `Model.plain` and `Safe`. -/
abbrev ElabSafe (file : File) (name : String) : Prop :=
  OfElab file name fun M => M.plain = true ∧ Safe M
```
<!-- /item -->

<!-- item: ElabUnsafe -->
[`formal/Pipeline/Pipeline/Surface/Verify.lean:50-53`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/Surface/Verify.lean#L50-L53)

```lean
/-- **A spock model without constraints, step properties or a terminal predicate is not
safe**: a violation, an error or a deadlock is reachable. -/
abbrev ElabUnsafe (file : File) (name : String) : Prop :=
  OfElab file name fun M => M.plain = true ∧ ¬ Safe M
```
<!-- /item -->

<!-- item: ElabSafeC -->
[`formal/Pipeline/Pipeline/Surface/Verify.lean:46-48`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/Surface/Verify.lean#L46-L48)

```lean
/-- **A spock model is safe**, under its constraints, with its step properties and its
terminal predicate: `SafeC` of its elaboration. -/
abbrev ElabSafeC (file : File) (name : String) : Prop := OfElab file name SafeC
```
<!-- /item -->

<!-- item: Rep -->
[`formal/Pipeline/Pipeline/Rep.lean:21-28`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/Rep.lean#L21-L28)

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
[`formal/Pipeline/Pipeline/Rep.lean:42-43`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/Rep.lean#L42-L43)

```lean
theorem rep_sound {M : Model} {X : Type} (r : Rep M X) (hc : ∀ x, r.T x → r.checks x) :
    Safe M :=
```
<!-- /item -->

<!-- item: refuteB_sound -->
[`formal/Pipeline/Pipeline/Replay.lean:216-216`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/Replay.lean#L216-L216)

```lean
theorem refuteB_sound {M : Model} {fuel : Nat} (h : refuteB M fuel = true) : ¬ Safe M :=
```
<!-- /item -->

*Optional:* `Safe` restated in `TypedTLA.eval` alone, the action semantics, and the constrained
verdict.

<!-- item: safe_default -->
[`formal/Pipeline/Pipeline/Model.lean:118-128`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/Model.lean#L118-L128)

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
[`formal/TypedTLA/TypedTLA/Actions.lean:50-80`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/TypedTLA/TypedTLA/Actions.lean#L50-L80)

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

<!-- item: SafeC -->
[`formal/Pipeline/Pipeline/Constrained.lean:123-132`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/Constrained.lean#L123-L132)

```lean
/-- **The verdict "holds" of a model with constraints, step properties and a terminal
predicate.** The assumptions hold; `init` does not err and gives a state; every state it gives
is in the model or holds the invariants. At every state reachable from the initial states of
the model by steps of the model (`InitC`, `NextC`): the step does not err, the invariants
hold, a state without successors is terminal (when deadlock is checked), and of every
successor `next` gives, in the model or not: the constraints do not err, the invariants hold
of it if it is excluded (and, being reachable, if it is not), and the step properties hold of
the step if it changes the state. -/
def SafeC (M : Model) : Prop :=
  M.GlobalC ∧ ∀ s, Reachable M.InitC M.NextC s → M.LocalC s
```
<!-- /item -->

<!-- item: LocalC -->
[`formal/Pipeline/Pipeline/Constrained.lean:117-119`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/Constrained.lean#L117-L119)

```lean
/-- What holds at a state of the model. -/
def LocalC (M : Model) (s : Val) : Prop :=
  (M.evA (env s) M.next).2 = false ∧ M.Holds s ∧ M.Quiet s ∧ ∀ s', M.Next s s' → M.StepOk s s'
```
<!-- /item -->

<!-- item: Quiet -->
[`formal/Pipeline/Pipeline/Constrained.lean:109-113`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/Constrained.lean#L109-L113)

```lean
/-- When the model checks deadlock, a state without successors holds the terminal
predicate. Without one, the state has a successor (`NotDead`). -/
def Quiet (M : Model) (s : Val) : Prop :=
  M.deadlock = true → (M.evA (env s) M.next).1 = [] →
    ∃ t, M.terminal = some t ∧ M.ev (env s) t = .ok (.bool true)
```
<!-- /item -->

**Check.**

1. `Global` requires an initial state, so `Safe` of a model whose `init` yields nothing is
   false. Is that the reading you want, and is it what spock does?
2. `Holds` needs every invariant to evaluate to `.ok (.bool true)`: an evaluation error is a
   failure, not a pass. Same question for `next` erring (`Local`'s first conjunct).
3. `NotDead` applies only when `deadlock = true`. A model with `deadlock = false` that stops is
   `Safe`. C8's redb `cert` model sets `deadlock = false`.
4. `elabEntries` (C4) puts the declared types first in `invs`, as "(declared types)". So "every
   invariant" includes the type ranges. Is that spock's semantics (RFD0001)?
5. `refuteB_sound` gives `¬ Safe M`. That is also true when an assumption fails or `init` is
   empty, so a "violation" theorem does not name the invariant that failed. Is that enough for
   the claim "violations ... become Lean theorems"?
6. `Safe` is about the unreduced state space: `symmetry` is ignored by `elabModel` (C4). A
   theorem never depends on spock's symmetry, POR, COI or SROA. The claim does not say so.
7. `rep_sound`: do the fields of `Rep` (init covered, local facts at checked elements, steps
   covered) suffice for `Safe` without further hypotheses? This is the one place a weak
   statement would make every per-model verdict meaningless.
8. The claim is per model "CI runs". About 59 (file, model) pairs out of about 255 corpus models
   had a theorem on Dec 10. Does "for each model CI runs" read as more than that?

---

## C2. Liveness under weak fairness of `next`

**Claim.** "Proved in Lean ... liveness under fairness." (`README.md`)

**Gloss.** `ElabStab file m p` says: the model is plain and `Safe`, and its property `p`, which
must be literally `eventually(always(q))`, holds on every behaviour that starts in `init`, takes
`next` steps or stutters, and is weakly fair to `next`. `ElabNotStab` is the negation. `LeadsTo`
is defined but no file-level verdict uses it.

<!-- item: tt.NextOrStutter -->
[`formal/TypedTLA/TypedTLA/Temporal.lean:32-34`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/TypedTLA/TypedTLA/Temporal.lean#L32-L34)

```lean
/-- Every step is either a transition in `R` or a stuttering step (`s_{i+1} = s_i`). -/
def NextOrStutter {S : Type} (R : S → S → Prop) (σ : Behavior S) : Prop :=
  ∀ i, R (σ i) (σ (i + 1)) ∨ σ (i + 1) = σ i
```
<!-- /item -->

<!-- item: tt.NonStutterStep -->
[`formal/TypedTLA/TypedTLA/Temporal.lean:36-38`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/TypedTLA/TypedTLA/Temporal.lean#L36-L38)

```lean
/-- Non-stuttering action step: `R s s' ∧ s' ≠ s`. -/
def NonStutterStep {S : Type} (A : S → S → Prop) (s s' : S) : Prop :=
  A s s' ∧ s' ≠ s
```
<!-- /item -->

<!-- item: tt.Enabled -->
[`formal/TypedTLA/TypedTLA/Temporal.lean:40-42`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/TypedTLA/TypedTLA/Temporal.lean#L40-L42)

```lean
/-- An action `A` is enabled in state `s` iff some distinct `A`-successor exists. -/
def Enabled {S : Type} (A : S → S → Prop) (s : S) : Prop :=
  ∃ s', NonStutterStep A s s'
```
<!-- /item -->

<!-- item: tt.WeakFair -->
[`formal/TypedTLA/TypedTLA/Temporal.lean:85-88`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/TypedTLA/TypedTLA/Temporal.lean#L85-L88)

```lean
/-- Weak fairness `WF(A)`: `□◇(¬Enabled(A)) ∨ □◇⟨A⟩`. -/
def WeakFair {S : Type} (A : S → S → Prop) (σ : Behavior S) : Prop :=
  (∀ k, ∃ m, m ≥ k ∧ ¬ Enabled A (σ m)) ∨
  (∀ k, ∃ m, m ≥ k ∧ NonStutterStep A (σ m) (σ (m + 1)))
```
<!-- /item -->

<!-- item: Stab -->
[`formal/Pipeline/Pipeline/Live.lean:362-365`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/Live.lean#L362-L365)

```lean
/-- **`◇□P` under `WF(next)`**: every fair behaviour of `M` has a suffix on which `P` is `true`. -/
def Stab (M : Model) (P : Expr) : Prop :=
  ∀ σ : Behavior Val, M.Init (σ 0) → NextOrStutter M.Next σ → WeakFair M.Next σ →
    ∃ k, ∀ m, k ≤ m → M.ev (Model.env (σ m)) P = .ok (.bool true)
```
<!-- /item -->

<!-- item: LeadsTo -->
[`formal/Pipeline/Pipeline/Live.lean:367-372`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/Live.lean#L367-L372)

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
[`formal/Pipeline/Pipeline/Surface/Verify.lean:61-64`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/Surface/Verify.lean#L61-L64)

```lean
/-- `elabFull` accepts model `name` of `file`, whose fairness is `weakly_fair(next)` and whose
property `prop` is `eventually(always(p))`, and `Q` holds of the model and `p`. -/
def OfElabStab (file : File) (name prop : String) (Q : Model → TExpr → Prop) : Prop :=
  ∃ r P, elabFull file name = .ok r ∧ r.stabs.lookup prop = some P ∧ Q r.model P
```
<!-- /item -->

<!-- item: ElabStab -->
[`formal/Pipeline/Pipeline/Surface/Verify.lean:66-69`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/Surface/Verify.lean#L66-L69)

```lean
/-- **A spock model's property `prop`, an `eventually(always(p))`, holds under its fairness
`weakly_fair(next)`**, and the model is safe. -/
def ElabStab (file : File) (name prop : String) : Prop :=
  OfElabStab file name prop fun M P => M.plain = true ∧ Safe M ∧ Stab M P
```
<!-- /item -->

<!-- item: ElabNotStab -->
[`formal/Pipeline/Pipeline/Surface/Verify.lean:71-75`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/Surface/Verify.lean#L71-L75)

```lean
/-- **A spock model's property `prop`, an `eventually(always(p))`, is violated under its
fairness `weakly_fair(next)`**, a model without constraints, step properties or a terminal
predicate. -/
def ElabNotStab (file : File) (name prop : String) : Prop :=
  OfElabStab file name prop fun M P => M.plain = true ∧ ¬ Stab M P
```
<!-- /item -->

**Check.**

1. The file-level liveness verdict covers one shape: fairness exactly `[weakly_fair(next)]` and
   a property whose whole body is `eventually(always(q))` (see `elabParts`, C4). Other
   properties and other fairness are dropped and listed in `ignored`, and no theorem says so.
   Is "liveness under fairness" in the README accurate for this scope?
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

**Gloss.** `ElabRefines file deps m k` says: `elabRefine` accepts refinement `k` of model `m`,
model and spec are plain, and `ClosedRefines` holds: the model is `Safe`, its fairness is
machine closed, and every fair behaviour of the model, read through the mapping, is a fair
behaviour of the spec (the mapping must evaluate at every state). `ClosedRefines.nonvacuous`
derives a fair behaviour of the model and its image.

<!-- item: tt.StrongFair -->
[`formal/TypedTLA/TypedTLA/Temporal.lean:90-93`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/TypedTLA/TypedTLA/Temporal.lean#L90-L93)

```lean
/-- Strong fairness `SF(A)`: `◇□(¬Enabled(A)) ∨ □◇⟨A⟩`. -/
def StrongFair {S : Type} (A : S → S → Prop) (σ : Behavior S) : Prop :=
  (∃ k, ∀ m, m ≥ k → ¬ Enabled A (σ m)) ∨
  (∀ k, ∃ m, m ≥ k ∧ NonStutterStep A (σ m) (σ (m + 1)))
```
<!-- /item -->

<!-- item: FairOn -->
[`formal/Pipeline/Pipeline/Fair.lean:37-40`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/Fair.lean#L37-L40)

```lean
/-- A fairness condition on an action: weak or strong. -/
structure FairOn (S : Type) where
  strong : Bool
  act : S → S → Prop
```
<!-- /item -->

<!-- item: FairOn.Holds -->
[`formal/Pipeline/Pipeline/Fair.lean:42-44`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/Fair.lean#L42-L44)

```lean
/-- The condition holds on a behaviour: `SF(act)` or `WF(act)`. -/
def FairOn.Holds {S : Type} (a : FairOn S) (σ : Behavior S) : Prop :=
  if a.strong = true then StrongFair a.act σ else WeakFair a.act σ
```
<!-- /item -->

<!-- item: FairBehavior -->
[`formal/Pipeline/Pipeline/Closure.lean:29-32`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/Closure.lean#L29-L32)

```lean
/-- `Init`, then `Next` steps or stutters, with every fairness condition. -/
def FairBehavior {S : Type} (I : S → Prop) (N : S → S → Prop) (fair : List (FairOn S))
    (σ : Behavior S) : Prop :=
  I (σ 0) ∧ NextOrStutter N σ ∧ ∀ a ∈ fair, a.Holds σ
```
<!-- /item -->

<!-- item: Fair.on -->
[`formal/Pipeline/Pipeline/MachineClosure.lean:33-34`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/MachineClosure.lean#L33-L34)

```lean
/-- A model's fairness condition, on its states. -/
def Fair.on (a : Fair) (M : Model) : FairOn Val := ⟨a.strong, M.Act a.act⟩
```
<!-- /item -->

<!-- item: Model.Fairness -->
[`formal/Pipeline/Pipeline/MachineClosure.lean:36-36`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/MachineClosure.lean#L36-L36)

```lean
def Model.Fairness (M : Model) : List (FairOn Val) := M.fairness.map (·.on M)
```
<!-- /item -->

<!-- item: Model.FairBehavior -->
[`formal/Pipeline/Pipeline/MachineClosure.lean:38-40`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/MachineClosure.lean#L38-L40)

```lean
/-- The fair behaviours of a model. -/
def Model.FairBehavior (M : Model) (σ : Behavior Val) : Prop :=
  Pipeline.FairBehavior M.Init M.Next M.Fairness σ
```
<!-- /item -->

<!-- item: MachineClosed -->
[`formal/Pipeline/Pipeline/MachineClosure.lean:42-47`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/MachineClosure.lean#L42-L47)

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
[`formal/Pipeline/Pipeline/Refine.lean:37-41`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/Refine.lean#L37-L41)

```lean
/-- **The verdict "refines"**: on every fair behaviour of `M`, the mapping `f` evaluates at
every state, and the behaviour of its values is a fair behaviour of `A`. -/
def Refines (M A : Model) (f : Expr) : Prop :=
  ∀ σ, M.FairBehavior σ →
    ∃ τ : Behavior Val, (∀ k, M.ev (Model.env (σ k)) f = .ok (τ k)) ∧ A.FairBehavior τ
```
<!-- /item -->

<!-- item: ClosedRefines -->
[`formal/Pipeline/Pipeline/Refine.lean:50-53`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/Refine.lean#L50-L53)

```lean
/-- **What a passing refinement check proves**: the model is safe, its fairness is machine
closed, and it refines the spec under the mapping. -/
def ClosedRefines (M A : Model) (f : Expr) : Prop :=
  Safe M ∧ MachineClosed M ∧ Refines M A f
```
<!-- /item -->

<!-- item: ClosedRefines.nonvacuous -->
[`formal/Pipeline/Pipeline/Refine.lean:55-59`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/Refine.lean#L55-L59)

```lean
/-- **A proved refinement is not vacuous**: the model has a fair behaviour, and its image is a
fair behaviour of the spec. -/
theorem ClosedRefines.nonvacuous {M A : Model} {f : Expr} (h : ClosedRefines M A f) :
    ∃ σ, M.FairBehavior σ ∧
      ∃ τ : Behavior Val, (∀ k, M.ev (Model.env (σ k)) f = .ok (τ k)) ∧ A.FairBehavior τ :=
```
<!-- /item -->

<!-- item: checkRefine_sound -->
[`formal/Pipeline/Pipeline/Refine.lean:698-699`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/Refine.lean#L698-L699)

```lean
theorem checkRefine_sound {M A : Model} {f : Expr} {t : VTree} {h : Hints Val Val}
    (hc : checkRefine M A f t h = true) : ClosedRefines M A f :=
```
<!-- /item -->

<!-- item: OfElabRefine -->
[`formal/Pipeline/Pipeline/Surface/Verify.lean:114-118`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/Surface/Verify.lean#L114-L118)

```lean
/-- `P` holds of what `elabRefine` gives for refinement `k` of a spock model: the model, the
spec and the mapping, with the files the model's file uses in `deps`. -/
def OfElabRefine (file : File) (deps : List (String × File)) (name : String) (k : Nat)
    (P : Model → Model → TExpr → Prop) : Prop :=
  ∃ r, elabRefine file deps name k = .ok r ∧ P r.model r.spec r.map
```
<!-- /item -->

<!-- item: ElabRefines -->
[`formal/Pipeline/Pipeline/Surface/Verify.lean:120-127`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/Surface/Verify.lean#L120-L127)

```lean
/-- **Refinement `k` of a spock model holds**, the model is safe and its fairness is machine
closed: `ClosedRefines` of what `elabRefine` gives, a model and a spec without constraints,
step properties or a terminal predicate; and the spec's `next` errs at no image of a
reachable state (`ImagesOk`, so a step that matches one branch while another errs is
rejected). -/
def ElabRefines (file : File) (deps : List (String × File)) (name : String) (k : Nat := 0) : Prop :=
  OfElabRefine file deps name k fun M A f =>
    M.plain = true ∧ A.plain = true ∧ ClosedRefines M A f ∧ ImagesOk M A f
```
<!-- /item -->

<!-- item: ElabNotRefines -->
[`formal/Pipeline/Pipeline/Surface/Verify.lean:317-321`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/Surface/Verify.lean#L317-L321)

```lean
/-- **Refinement `k` of a spock model is violated**: `¬ Refines` of what `elabRefine` gives, a
model and a spec without constraints, step properties or a terminal predicate. -/
def ElabNotRefines (file : File) (deps : List (String × File)) (name : String) (k : Nat := 0) :
    Prop :=
  OfElabRefine file deps name k fun M A f => M.plain = true ∧ A.plain = true ∧ ¬ Refines M A f
```
<!-- /item -->

*Optional:* the sufficient condition `checkRefine` tries first.

<!-- item: SubAction -->
[`formal/Pipeline/Pipeline/Closure.lean:34-38`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/Closure.lean#L34-L38)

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
3. `elabRefine` (C4) refuses a model or spec whose fairness `elabFair` cannot read, and one with
   constraints. Confirm that no refinement theorem can be about a model with fairness dropped.
4. The fix lives in Lean only: `spock check ci/vacuous/phantom.spock` still reports `stuck: ok`
   on Dec 10. The claim should say whether "refinement" means the Lean verdict or spock's.

---

## C4. What a `.spock` file means

**Claim.** "Trusted: ... `elabModel` as the definition of what a `.spock` file means."
(`README.md`) Every theorem above is relative to it.

**Gloss.** `elabModel` reads a model's settings, refuses unknown ones, drops `properties`,
`fairness`, `symmetry` and `expect` for the safety verdict, inlines `init` and `next` into a
Typed TLA action, adds the declared types as an invariant, and evaluates in `checked64`
integer mode. The core excerpts are the top level. The optional ones show how `require`, `any`,
`let` and fairness become Typed TLA.

<!-- item: elabModel -->
[`formal/Pipeline/Pipeline/Surface/Elab.lean:2047-2049`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/Surface/Elab.lean#L2047-L2049)

```lean
/-- **The meaning of the safety part of model `name` of a `.spock` file.** -/
def elabModel (file : File) (name : String) (fuel : Nat := defaultFuel) : E Model :=
  (·.model) <$> elabFull file name fuel
```
<!-- /item -->

<!-- item: elabFull -->
[`formal/Pipeline/Pipeline/Surface/Elab.lean:2043-2045`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/Surface/Elab.lean#L2043-L2045)

```lean
def elabFull (file : File) (name : String) (fuel : Nat := defaultFuel)
    (deps : List (String × File) := []) : E Elabd := do
  elabEntries file.items (← entriesOf file.items fuel name) deps fuel
```
<!-- /item -->

<!-- item: elabEntries -->
[`formal/Pipeline/Pipeline/Surface/Elab.lean:1905-1925`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/Surface/Elab.lean#L1905-L1925)

```lean
/-- A model from a file's items and a model's (or a spec's) entries: a handler's actions are
inlined where they are called. -/
def elabEntries (items : List Item) (entries : List ModelEntry) (deps : List (String × File) := [])
    (fuel : Nat := defaultFuel) (bases : List (List String × Nat) := []) : E Elabd := do
  let c ← elabParts items entries deps fuel false bases
  let typeOk ← if c.stateless then pure none else
    tyOk { sig := c.sig, fn := "type_ok" } fuel (.struct c.state) (.var "self")
  let fairness ← (c.fair.getD []).mapM fun (strong, a) => do
    return (⟨strong, ← plainOf "a fairness action" a⟩ : Fair)
  return {
    model := { assumes := c.assumes, init := ← plainOf "init" c.init
               next := ← plainOf "next" c.next, deadlock := c.deadlock
               invs := typeOk.toList ++ c.invs, fairness, cfg := elabCfg
               constraints := c.constraints, stepConstraints := c.stepConstraints
               stepProps := c.stepProps, terminal := c.terminal }
    state := c.state, sig := c.sig, stabs := c.stabs, ignored := c.ignored, leads := c.leads
    props := c.props, propErrs := c.propErrs
    inductiveInv := c.inductiveInv.map fun (l : List TExpr) => typeOk.toList ++ l
    constraintNames := c.constraintNames, stepConstraintNames := c.stepConstraintNames
    stepPropNames := c.stepPropNames, terminalName := c.terminalName
    invNames := (typeOk.map fun _ => typesName).toList ++ c.invNames }
```
<!-- /item -->

<!-- item: modelKeys -->
[`formal/Pipeline/Pipeline/Surface/Elab.lean:1630-1632`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/Surface/Elab.lean#L1630-L1632)

```lean
def modelKeys : List String :=
  ["init", "next", "invariants", "assumptions", "deadlock", "constraints", "step_constraints",
   "step_properties", "terminal"]
```
<!-- /item -->

<!-- item: ignoredKeys -->
[`formal/Pipeline/Pipeline/Surface/Elab.lean:1624-1628`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/Surface/Elab.lean#L1624-L1628)

```lean
/-- Settings `elab` drops: liveness, refinement, symmetry (which does not change what is
reachable up to renaming), the expected outcome, and what only `spock prove` reads: the
inductive invariant and the rankings (F0017), which do not change the model's meaning. -/
def ignoredKeys : List String :=
  ["properties", "fairness", "symmetry", "expect", "inductive", "rankings"]
```
<!-- /item -->

<!-- item: elabRefine -->
[`formal/Pipeline/Pipeline/Surface/Elab.lean:2086-2123`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/Surface/Elab.lean#L2086-L2123)

```lean
/-- **The meaning of refinement `k` of model `name`**: `refines = [.., m::spec via State::f, ..]`.
`deps` are the files the model's file uses, by module name. A fairness setting that `elab`
does not model, on either side, is an error here, not ignored.

The model may have constraints, step properties or a terminal predicate; the spec may not.
`ElabRefines` and the checkers of `Surface/Verify.lean` are about a `Model.plain` model and
say so; `ElabRefinesC` is refinement of the constrained system (`ConstrainedRefines`).

With `blockSize > 0` it reads the model's `symmetry`: type `i` of the setting gets the atoms
from `(i + 1) * blockSize` on, in the model and in the spec, so that a renaming of one type's
atoms is a permutation of one block, and `Refined.sym` lists the blocks. The reachable states
are the same up to that numbering. With `blockSize = 0` the setting is not read. -/
def elabRefine (file : File) (deps : List (String × File)) (name : String) (k : Nat := 0)
    (fuel : Nat := defaultFuel) (blockSize : Nat := 0) : E Refined := do
  let entries ← entriesOf file.items fuel name
  let (bases, sym) ← symBlocks entries blockSize
  let c ← elabEntries file.items entries deps fuel bases
  if c.ignored.contains "fairness" then throw "the model's fairness is not modelled"
  let refs := (entries.reverse.findSome? fun
    | .refines rs => some rs
    | _ => none).getD []
  let some r := refs[k]? | throw s!"{name} has no refinement {k}"
  let [m, specName] := r.spec | throw s!"the spec {"::".intercalate r.spec} is not m::spec"
  let some used := deps.lookup m | throw s!"the file {m} is not given"
  let some specEntries := used.items.findSome? fun
      | .spec n es => if n = specName then some es else none
      | _ => none
    | throw s!"{m} has no spec {specName}"
  let a ← elabEntries used.items ((← givenEntries c.sig m) ++ specEntries) deps fuel bases
  if a.ignored.contains "fairness" then throw "the spec's fairness is not modelled"
  if !a.model.plain then throw "refinement to a spec with constraints or step properties"
  let (owner, f) ← implFn c.sig "refines" (.path r.map)
  if !f.selfParam || !f.params.isEmpty then throw s!"{f.name}: not a function of the state"
  let cx : Cx := { sig := c.sig, fn := f.name, selfTy := some owner,
                   self := some (.var "self", .struct owner), stack := [f.name] }
  let .mk stmts tail := f.body
  return { model := c.model, spec := a.model, map := (← elabBlockE fuel cx .any stmts tail).1
           sym }
```
<!-- /item -->

*Optional:* the settings, fairness, and statements of an action.

<!-- item: elabParts -->
[`formal/Pipeline/Pipeline/Surface/Elab.lean:1777-1903`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/Surface/Elab.lean#L1777-L1903)

```lean
/-- The parts of a model, from a file's items and a model's (or a spec's) entries. -/
def elabParts (items : List Item) (entries : List ModelEntry) (deps : List (String × File))
    (fuel : Nat) (fx : Bool) (bases : List (List String × Nat) := []) : E Parts := do
  let setting (k : String) : Option Expr := entries.reverse.findSome? fun
    | .set key v => if key = k then some v else none
    | _ => none
  for e in entries do
    match e with
    | .set key _ =>
      unless modelKeys.contains key || ignoredKeys.contains key do
        throw s!"the model setting {key}"
    | _ => pure ()
  let sig := Sig.ofEntries items (modsOf items deps) entries bases fx
  -- assumptions: closed predicates
  let assumes ← (← refsOf "assumptions" (setting "assumptions")).mapM fun ref => do
    let f ← match ref with
      | .path [f] => match sig.fn none f with
        | some fn => pure fn
        | none => throw s!"assumptions: no function {f}"
      | r => (·.2) <$> implFn sig "assumptions" r
    if f.selfParam || !f.params.isEmpty then throw s!"the assumption {f.name} takes parameters"
    let .mk stmts tail := f.body
    return (← elabBlockE fuel { sig, fn := f.name, stack := [f.name] } .bool stmts tail).1
  let deadlock ← match setting "deadlock" with
    | none => pure true
    | some (.bool b) => pure b
    | some _ => throw "deadlock: not a Boolean"
  -- A model without `init` and `next` has no states: spock checks its assumptions only, and
  -- refuses a setting that would check nothing. Its verdict is `Assumed`, not `Safe`.
  if (setting "init").isNone && (setting "next").isNone &&
      entries.all (fun
        | .set key _ => key == "assumptions" || key == "deadlock" || key == "expect"
        | .refines _ => false
        | _ => true) then
    return { sig, state := "", init := .any [], next := .any [], assumes, invs := []
             invNames := [], deadlock, stabs := [], fair := some [], stateless := true
             ignored := if (setting "expect").isSome then ["expect"] else [] }
  -- init
  let some initRef := setting "init" | throw "the model has no init"
  let (state, initFn) ← implFn sig "init" initRef
  if initFn.selfParam || !initFn.params.isEmpty then throw "init takes parameters"
  let st : Ty := .struct state
  let .mk stmts tail := initFn.body
  let initCx : Cx := { sig, fn := initFn.name, selfTy := some state, stack := [initFn.name] }
  let init ← elabBlockA fuel initCx { ty := st } stmts tail
  -- next
  let some nextRef := setting "next" | throw "the model has no next"
  let (owner, nextFn) ← implFn sig "next" nextRef
  if owner != state then throw "next is not an action of the state"
  if !nextFn.selfParam || !nextFn.params.isEmpty then throw "next takes parameters"
  let .mk stmts tail := nextFn.body
  let nextCx : Cx :=
    { initCx with fn := nextFn.name, self := some (.var "self", st), stack := [nextFn.name] }
  let next ← elabBlockA fuel nextCx { ty := st } stmts tail
  -- invariants
  let invRefs ← refsOf "invariants" (setting "invariants")
  let invs ← invRefs.mapM (elabPred sig fuel)
  let invNames ← invRefs.mapM fun r => do return (← implFn sig "invariants" r).2.name
  -- the inductive invariant (F0017): read, not part of the model's meaning
  let inductiveInv := (do (← refsOf "inductive" (setting "inductive")).mapM (elabPred sig fuel)
    : E (List TExpr)).toOption
  -- liveness: `eventually(always(p))` under weak fairness of `next`
  let wfNext := match setting "fairness", nextRef with
    | some (.seq [.call (.path ["weakly_fair"]) [.mk none (.path a)]]), .path b => a == b
    | _, _ => false
  let propRefs ← refsOf "properties" (setting "properties")
  let stabs := if !wfNext then [] else propRefs.filterMap fun ref =>
    match implFn sig "properties" ref with
    | .ok (_, f) => match f.body with
      | .mk [] (.call (.path ["eventually"]) [.mk none (.call (.path ["always"]) [.mk none p])]) =>
        match elabPred sig fuel p with
        | .ok φ => some (f.name, φ)
        | .error _ => none
      | _ => none
    | .error _ => none
  -- temporal properties (`Pipeline/Props.lean`), each on its own: one that is not modelled
  -- leaves the others
  let (props, propErrs) := propRefs.foldl (fun (ok, errs) ref =>
    let name := match ref with
      | .path p => p.getLastD "?"
      | _ => "?"
    match elabProp sig fuel state ref with
    | .ok p => (ok ++ [p], errs)
    | .error e => (ok, errs ++ [(name, e)])) (([] : List (String × Temp)), ([] : List (String × String)))
  -- constraints, step properties and the terminal predicate (`Pipeline/Constrained.lean`)
  let constraints ← (← refsOf "constraints" (setting "constraints")).mapM (elabPred sig fuel)
  let stepConstraints ←
    (← refsOf "step_constraints" (setting "step_constraints")).mapM (elabStepPred sig fuel)
  let stepProps ←
    (← refsOf "step_properties" (setting "step_properties")).mapM (elabStepPred sig fuel)
  let terminal ← (setting "terminal").mapM (elabPred sig fuel)
  let names (key : String) : E (List String) := do
    (← refsOf key (setting key)).mapM fun r => (·.2.name) <$> implFn sig key r
  let plain := constraints.isEmpty && stepConstraints.isEmpty && stepProps.isEmpty &&
    terminal.isNone
  -- `Stab` is about the model without constraints: none is stated of a model that has them.
  let stabs := if plain then stabs else []
  -- fairness: per action, weak or strong; dropped (and listed in `ignored`) where not modelled
  let fair : Option (List (Bool × FAct)) := match setting "fairness" with
    | none => some []
    | some e => (elabFair fuel { nextCx with fn := "fair", stack := [] } st e).toOption
  -- liveness: `leads_to(p, q)` of two predicates of the state, under the model's fairness
  let leads := if fair.isNone then [] else propRefs.filterMap fun ref =>
    match implFn sig "properties" ref with
    | .ok (_, f) => match f.body with
      | .mk [] (.call (.path ["leads_to"]) [.mk none p, .mk none q]) =>
        match elabPred sig fuel p, elabPred sig fuel q with
        | .ok φ, .ok ψ => some (f.name, φ, ψ)
        | _, _ => none
      | _ => none
    | .error _ => none
  let ignored := (entries.filterMap fun
    | .set key _ =>
      if key == "fairness" then (if fair.isSome then none else some key)
      else if key == "properties" then (if propErrs.isEmpty && fair.isSome then none else some key)
      else if ignoredKeys.contains key then some key
      else none
    | .refines _ => some "refines"
    | _ => none).eraseDups
  return { sig, state, init, next, assumes, invs, invNames, deadlock, stabs, fair, ignored, leads
           props, propErrs
           inductiveInv, constraints, stepConstraints, stepProps, terminal
           constraintNames := ← names "constraints"
           stepConstraintNames := ← names "step_constraints"
           stepPropNames := ← names "step_properties"
           terminalName := ← (setting "terminal").mapM fun r =>
             (·.2.name) <$> implFn sig "terminal" r }
```
<!-- /item -->

<!-- item: elabFair -->
[`formal/Pipeline/Pipeline/Surface/Elab.lean:1488-1527`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/Surface/Elab.lean#L1488-L1527)

```lean
/-- A fairness setting: a list of `weakly_fair(a)` and `strongly_fair(a)`, where `a` is an
action of the state or a closure over the state, each possibly under `all x: D { .. }` (one
condition per element of the closed domain `D`), or a function that returns such a list. -/
def elabFair : Nat → Cx → Ty → Expr → E (List (Bool × FAct))
  | 0, _, _, _ => fuelErr
  | fuel + 1, cx, st, e => do
    match e with
    | .seq es => return (← es.mapM (elabFair fuel cx st)).flatten
    | .block (.mk [] tail) => elabFair fuel cx st tail
    | .call (.path [kind]) [.mk none a] =>
      let strong ← match kind with
        | "weakly_fair" => pure false
        | "strongly_fair" => pure true
        | k => throw s!"fairness: {k}"
      let self : TExpr × Ty := (.var "self", st)
      match a, st with
      | .path [owner, f], _ => match cx.sig.fn (some owner) f with
        | some fn =>
          if fn.kind != .action || !fn.selfParam || !fn.params.isEmpty then
            throw s!"fairness: {f} is not an action of the state without parameters"
          return [⟨strong, ← inlineA fuel cx owner fn (some (.var "self", .struct owner)) [] .ret⟩]
        | none => throw s!"fairness: no action {owner}::{f}"
      | .closure [.mk x _] body, _ =>
        return [⟨strong, ← elabA fuel { cx with vars := (x, self) :: cx.vars } { ty := st } body⟩]
      | _, _ => throw "fairness: not an action or a closure over the state"
    | .quant .all [] (.mk [] body) => elabFair fuel cx st body
    | .quant .all (b :: bs) body =>
      let b ← bindOne fuel cx b
      let elems ← closedElems "fairness" b.dom
      let inner ← elabFair fuel b.cx st (.quant .all bs body)
      return (elems.map fun v => inner.map fun c =>
        (c.1, .letAct b.var v (letsF b.lets c.2))).flatten
    | .path [owner, f] => match cx.sig.fn (some owner) f with
      | some fn =>
        if fn.selfParam || !fn.params.isEmpty then throw s!"fairness: {f} takes parameters"
        let .mk stmts tail := fn.body
        if !stmts.isEmpty then throw s!"fairness: {f} has statements"
        elabFair fuel { cx with fn := fn.name, selfTy := some owner } st tail
      | none => throw s!"fairness: no function {owner}::{f}"
    | _ => throw "fairness: not a list of fairness conditions"
```
<!-- /item -->

<!-- item: elabBlockA -->
[`formal/Pipeline/Pipeline/Surface/Elab.lean:1389-1434`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/Surface/Elab.lean#L1389-L1434)

```lean
def elabBlockA : Nat → Cx → Out → List Stmt → Expr → E FAct
  | 0, _, _, _, _ => fuelErr
  | fuel + 1, cx, st, stmts, tail => do
    match stmts with
    | [] => elabA fuel cx st tail
    | .let_ (.path [x]) _ (.call (.path ["one_of"]) [.mk _ (.call (.path ["maps"]) [.mk _ d, .mk _ r])])
        :: rest =>
      -- One choice from `r` for each element of the closed set `d`, then the map.
      let (d, dt) ← elabE fuel cx .any d
      let (r, rt) ← elabE fuel cx .any r
      let (kt, vt) : Ty × Ty := match dt, rt with
        | .set k, .set v => (k, v)
        | _, _ => (.any, .any)
      -- Keys that depend on the state: a choice from the set of the maps.
      let .ok keys := closedElems "maps" d
        | return .oneOf (cx.name x) (.setMaps d r)
            (← elabBlockA fuel (cx.bind x (.map kt vt)) st rest tail)
      let pick (i : Nat) : String := cx.name s!"{x}#{i}"
      let m := keys.zipIdx.foldl (fun m (k, i) => .mapUpdate m k (.var (pick i))) .mapEmpty
      let body ← elabBlockA fuel (cx.bind x (.map kt vt)) st rest tail
      return keys.zipIdx.foldr (fun (_, i) acc => .oneOf (pick i) r acc) (.letAct (cx.name x) m body)
    | .let_ (.path [x]) _ (.call (.path ["one_of"]) [.mk _ s]) :: rest =>
      let (s, t) ← elabE fuel cx .any s
      match t with
      | .set t => return .oneOf (cx.name x) s (← elabBlockA fuel (cx.bind x t) st rest tail)
      | t => throw s!"one_of over {t.describe}"
    | .let_ pat ty v :: rest =>
      if let some a ← elabLetCall fuel cx st pat v rest tail then return a
      let hint ← match ty with
        | some t => resolveTy fuel cx t
        | none => pure .any
      let (e, t) ← elabE fuel cx hint v
      if let .path [x] := pat then
        return .letAct (cx.name x) e (← elabBlockA fuel (cx.bind x (hint.pick t)) st rest tail)
      let tmp := cx.name s!"__l{fuel}"
      let (cond, lets, cx') ← matchPat fuel cx pat (.var tmp) (hint.pick t)
      if !isTrueLit cond then throw "a let with a pattern that may not match"
      return .letAct tmp e (letsF lets (← elabBlockA fuel cx' st rest tail))
    | .require c :: rest =>
      return .req (← elabE fuel cx .bool c).1 (← elabBlockA fuel cx st rest tail)
    | .requireLet pat v :: rest =>
      -- The step is disabled where the pattern does not match.
      let (e, t) ← elabE fuel cx .any v
      let tmp := cx.name s!"__l{fuel}"
      let (cond, lets, cx') ← matchPat fuel cx pat (.var tmp) t
      return .letAct tmp e (.req cond (letsF lets (← elabBlockA fuel cx' st rest tail)))
```
<!-- /item -->

<!-- item: elabAny -->
[`formal/Pipeline/Pipeline/Surface/Elab.lean:1373-1387`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/Surface/Elab.lean#L1373-L1387)

```lean
/-- `any binders { arms }` or `any binders { block }`. -/
def elabAny : Nat → Cx → Out → List Binder → AnyBody → E FAct
  | 0, _, _, _, _ => fuelErr
  | fuel + 1, cx, st, binders, body => do
    match binders, body with
    | [], .arms arms => return .any (← arms.mapM (elabA fuel cx st))
    | [], .block (.mk stmts tail) => elabBlockA fuel cx st stmts tail
    | .mk (.path [x]) (.in_ (.call (.path ["maps"]) args)) :: bs, body =>
      -- `any x in maps(D, R)` is `let x = one_of(maps(D, R))`.
      elabBlockA fuel cx st
        [.let_ (.path [x]) none (.call (.path ["one_of"]) [.mk none (.call (.path ["maps"]) args)])]
        (.any bs body)
    | b :: bs, body =>
      let b ← bindOne fuel cx b
      return .oneOf b.var b.dom (letsF b.lets (← elabAny fuel b.cx st bs body))
```
<!-- /item -->

**Check.**

1. In `elabParts`, `fair` is `(elabFair ...).toOption`: a fairness setting that `elabFair`
   cannot read is dropped and only listed in `ignored`. `elabRefine` refuses such a model, so
   refinement is safe. Is there any other verdict that could be read as covering fairness?
2. The liveness shape is detected syntactically (`wfNext`, the `eventually(always(p))`
   match). A property written another way is skipped without error.
3. `require c` becomes `.req c`: false disables the step, an error is an error. Matches spock?
4. A `match` step takes, per constructor, the first arm whose pattern fits it. Matches spock?
5. `elabModel` does not type-check; it resolves names and infers types itself. A wrong verdict
   from it (`len` on range-typed sets, `range_len.spock`) was found by a diff on Dec 10, not by
   reading. Is "trusted, validated by sampled diffs" acceptable as the base for C1 to C3?

---

## C5. spock's lowering agrees with `elabModel` (F0020, PR 67)

**Claim.** F0020: for each model the check accepts, spock's own IR (from `ir_dump`) has the same
safety meaning as `elabModel`'s reading.

**Gloss.** `checkLowering c E` lifts spock's IR program `c` into Typed TLA and compares it with
`E` structurally. `checkLowering_sound`: if the check passes and the IR program is safe in the
IR's semantics (`IRSafe`, a Lean model of what spock's engine decides), then `E` is `SafeC`.

<!-- item: checkLowering -->
[`formal/Pipeline/Pipeline/Lowering/Check.lean:49-55`](https://github.com/joshvera/vrai/blob/9a8f65c/formal/Pipeline/Pipeline/Lowering/Check.lean#L49-L55)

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
[`formal/Pipeline/Pipeline/Lowering/Check.lean:57-61`](https://github.com/joshvera/vrai/blob/9a8f65c/formal/Pipeline/Pipeline/Lowering/Check.lean#L57-L61)

```lean
/-- **End to end (F0020, L6)**: when the check passes and the IR program holds in the IR's
semantics, `E` holds: its verdict `SafeC`, which is `Safe` when `E` is plain
(`safeC_iff_safe`). -/
theorem checkLowering_sound {c : SpockIR.Ctx} {E : Model} (h : checkLowering c E = true)
    (hS : IRSafe c) : SafeC E :=
```
<!-- /item -->

<!-- item: IRHolds -->
[`formal/Pipeline/Pipeline/Lowering/Verdict.lean:110-112`](https://github.com/joshvera/vrai/blob/9a8f65c/formal/Pipeline/Pipeline/Lowering/Verdict.lean#L110-L112)

```lean
/-- What spock checks of every state it meets: its declared types and the invariants. -/
def IRHolds (x : IVal) : Prop :=
  InTy c (stateTy c.prog) x ∧ ∀ f ∈ c.prog.model.invariants, c.predicate f x = .ok true
```
<!-- /item -->

<!-- item: IRReach -->
[`formal/Pipeline/Pipeline/Lowering/Verdict.lean:114-119`](https://github.com/joshvera/vrai/blob/9a8f65c/formal/Pipeline/Pipeline/Lowering/Verdict.lean#L114-L119)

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
[`formal/Pipeline/Pipeline/Lowering/Verdict.lean:121-127`](https://github.com/joshvera/vrai/blob/9a8f65c/formal/Pipeline/Pipeline/Lowering/Verdict.lean#L121-L127)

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
[`formal/Pipeline/Pipeline/Lowering/Verdict.lean:129-138`](https://github.com/joshvera/vrai/blob/9a8f65c/formal/Pipeline/Pipeline/Lowering/Verdict.lean#L129-L138)

```lean
/-- **The IR program's safety verdict**, in the IR's semantics, as spock's engine decides it
(RFD0001): the assumptions hold; `init` gives states without error, each within the
constraints or else checked; at every state of the model the step does not err, the state is
within its declared types and holds the invariants, a state without successors is terminal
(when deadlock is checked), and every successor is checked as `IRLocal` says. -/
structure IRSafe : Prop where
  assumes : ∀ f ∈ c.prog.model.assumptions, closedPred c f = .ok true
  init : ∃ l, c.initStates = .ok l ∧ l ≠ [] ∧
    ∀ x ∈ l, (∃ b, c.stateIn x = .ok b) ∧ (c.stateIn x = .ok false → IRHolds c x)
  local_ : ∀ x, IRReach c x → ∃ l, c.successors x = .ok l ∧ IRLocal c x l
```
<!-- /item -->

**Check.**

1. Direction: IR safe implies `elabModel`'s reading safe. Nothing says an IR violation implies
   an `elabModel` violation. Is one direction enough for the claim?
2. `IRSafe` is a Lean statement about `SpockIR.Ctx` (`successors`, `predicate`), not a run of
   the Rust engine. The link from `spock check` printing `ok` to `IRSafe c` is the walk diff,
   which samples. Is this stated wherever C5 is cited?
3. `IRLocal.steps` checks only `ownStepProps`, so a refinement's step properties are outside
   it. Is that excluded in F0020's text?
4. The check covers the models it accepts (138 on Dec 11); refused models have no C5 result.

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
[`formal/Pipeline/Pipeline/FxVerify.lean:25-30`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/FxVerify.lean#L25-L30)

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
[`formal/Pipeline/Pipeline/FxVerify.lean:32-36`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/FxVerify.lean#L32-L36)

```lean
/-- **A model with effects refines `A` through `f`**, a mapping of the workload's state. -/
structure FxRefines (F : FxModel) (A : Model) (f : Expr) : Prop where
  wf : F.wfB = true
  refines : ClosedRefines F.subst A (fxMap f)
  committed : F.Committed
```
<!-- /item -->

<!-- item: FxModel.Committed -->
[`formal/Pipeline/Pipeline/FxCommit.lean:276-280`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/FxCommit.lean#L276-L280)

```lean
/-- **The commit rule at the reachable states**: from no reachable world does a run of
`next` under the model's handler perform an operation and then have no way to finish. -/
def Committed (F : FxModel) : Prop :=
  ∀ d c, Reachable F.subst.Init F.subst.Next (.pair d c) →
    ¬ Strands F.cfg (hdOf F.cfg F.ops) F.next (Model.env d) (d, c)
```
<!-- /item -->

<!-- item: FxModel.Behavior -->
[`formal/Pipeline/Pipeline/FxModel.lean:137-142`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/FxModel.lean#L137-L142)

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
[`formal/Composed/Composed/Effects.lean:411-417`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Composed/Composed/Effects.lean#L411-L417)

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
[`formal/Pipeline/Pipeline/FxModel.lean:428-433`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/FxModel.lean#L428-L433)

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
[`formal/Pipeline/Pipeline/FxModel.lean:435-436`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/FxModel.lean#L435-L436)

```lean
/-- The model's handler conforms to itself. -/
theorem conforms_self (F : FxModel) : F.Conforms Eq (hdOf F.cfg F.ops) pre :=
```
<!-- /item -->

<!-- item: FxSafe.transfers -->
[`formal/Pipeline/Pipeline/FxVerify.lean:93-100`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/FxVerify.lean#L93-L100)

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
[`formal/Pipeline/Pipeline/FxVerify.lean:103-106`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/FxVerify.lean#L103-L106)

```lean
/-- The verdict is about something: the model has a behaviour under its own handler, and
that handler conforms. -/
theorem FxSafe.nonvacuous {F : FxModel} (hF : FxSafe F) :
    F.Conforms Eq (hdOf F.cfg F.ops) pre ∧ ∃ b, F.Behavior (hdOf F.cfg F.ops) pre b :=
```
<!-- /item -->

<!-- item: FxRefines.transfers -->
[`formal/Pipeline/Pipeline/FxVerify.lean:112-119`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Pipeline/Pipeline/FxVerify.lean#L112-L119)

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

## C7. The trace validator never rejects a conforming driver's log

**Claim.** The driver theorem: a log written by a driver that conforms to the model is accepted
by the validator, including when the harness goes on after failed attempts that leave the state
unchanged.

**Gloss.** A `Line` is one logged action: its label, its operations on the wire, and an optional
observation. `verdict` returns the model states that explain the lines, or `none` when it runs
out of fuel; `verdict_exact` says the answer is exact. `verdict_skips`: if a Lean handler `h₁`
for the driver simulates the model's handler, the actions simulate, the views agree, and every
failed attempt the harness goes on after maps to no change of the model, then whenever the
validator answers it lists a state related to the driver's. That is "no false alarm"; the
"an accepted log means something" direction is `verdict_exact`.

<!-- item: Matcher -->
[`formal/Composed/Composed/EffectReplay.lean:41-45`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Composed/Composed/EffectReplay.lean#L41-L45)

```lean
/-- How events are written to the wire. -/
structure Matcher (E : Type → Type) (W : Type) where
  enc : Event E → W
  /-- The wire keeps every event apart, so a wire log determines the events behind it. -/
  enc_inj : ∀ ev ev', enc ev = enc ev' → ev = ev'
```
<!-- /item -->

<!-- item: Line -->
[`formal/Composed/Composed/EffectReplay.lean:282-290`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Composed/Composed/EffectReplay.lean#L282-L290)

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
[`formal/Composed/Composed/EffectReplay.lean:304-309`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Composed/Composed/EffectReplay.lean#L304-L309)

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
[`formal/Composed/Composed/EffectReplay.lean:583-588`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Composed/Composed/EffectReplay.lean#L583-L588)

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
[`formal/Composed/Composed/EffectReplay.lean:590-592`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Composed/Composed/EffectReplay.lean#L590-L592)

```lean
theorem verdict_exact {front : List σ} {lines : List (Line Lab W Ob)} {ends : List σ}
    (hv : verdict n h M acts view front lines = some ends) (s' : σ) :
    s' ∈ ends ↔ ∃ s ∈ front, Steps (WStep h M acts view) s lines s' :=
```
<!-- /item -->

<!-- item: GapSim -->
[`formal/Composed/Composed/EffectHidden.lean:185-187`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Composed/Composed/EffectHidden.lean#L185-L187)

```lean
/-- Every gap on the left is matched by a gap on the right, from related states. -/
def GapSim (R : S₁ → S₂ → Prop) (G₁ : S₁ → S₁ → Prop) (G₂ : S₂ → S₂ → Prop) : Prop :=
  ∀ s₁ s₁' s₂, R s₁ s₂ → G₁ s₁ s₁' → ∃ s₂', G₂ s₂ s₂' ∧ R s₁' s₂'
```
<!-- /item -->

<!-- item: SkipAt -->
[`formal/Composed/Composed/EffectAttempt.lean:85-90`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Composed/Composed/EffectAttempt.lean#L85-L90)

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
[`formal/Composed/Composed/EffectAttempt.lean:92-94`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Composed/Composed/EffectAttempt.lean#L92-L94)

```lean
/-- **A failed attempt, as a hidden step of the driver.** -/
def Skip (rc : Recover E σ ε) (h : Handler E σ ε) (acts : Lab → Prog E σ ε α) (s s' : σ) : Prop :=
  ∃ lab, SkipAt rc h acts s lab s'
```
<!-- /item -->

<!-- item: verdict_skips -->
[`formal/Composed/Composed/EffectAttemptDriver.lean:65-71`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Composed/Composed/EffectAttemptDriver.lean#L65-L71)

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
[`formal/Composed/Composed/EffectAttemptDriver.lean:75-79`](https://github.com/joshvera/vrai/blob/f6d3dca/formal/Composed/Composed/EffectAttemptDriver.lean#L75-L79)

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

---

## C8. redb: the store spec states crash safety

**Claim.** "`specs/redb/store.spock` is an atomic store: commits are atomic, a crash keeps the
last durable commit or a later one, open returns it." (testbed `eval/redb/README.md`)
`redb.spock`'s `cert` model refines it.

<!-- item: redb.store -->
[`specs/redb/store.spock:1-72`](https://github.com/joshvera/conformance-testbed/blob/4fe6f53/specs/redb/store.spock#L1-L72) (testbed)

```rust
// The store redb's commit protocol implements (specs/redb/redb.spock refines it): two keys,
// written together by commits that are atomic, and a power loss that keeps the last durable
// state, or the state an interrupted commit or check was making durable, and nothing else.
// `dur` is what the next open serves.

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

    // The power goes while the database writes `(a, b)` durably (a commit or a check): the
    // next open serves it or the durable state before.
    action crash(self, a: V, b: V) -> State {
        require self.up;
        any keep: Bool {
            State { ..self, up: false, dur: if keep { (a, b) } else { self.dur } }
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
[`specs/redb/redb.spock:486-491`](https://github.com/joshvera/conformance-testbed/blob/4fe6f53/specs/redb/redb.spock#L486-L491) (testbed)

```rust
    // The store this is: what it shows, and what an open would serve (the primary while up;
    // what recovery serves from the image while down).
    fn as_store(self) -> store::State {
        let d = if self.up { prim(self.hdr) } else { prim(served(self.img, self.base)) };
        store::State { a: self.a, b: self.b, up: self.up, dur: self.hist[d] }
    }
```
<!-- /item -->

<!-- item: redb.cert -->
[`specs/redb/redb.spock:527-535`](https://github.com/joshvera/conformance-testbed/blob/4fe6f53/specs/redb/redb.spock#L527-L535) (testbed)

```rust
// Bounded to `VMAX` versions, the store refines `store::main`: commits are atomic, and a power
// loss leaves the last durable state or the one being made durable (Reorder and Strict alike).
model cert {
    ..walk;
    const VMAX = 3;
    // At the bound, nothing is enabled.
    deadlock = false;
    refines = [store::main via State::as_store];
}
```
<!-- /item -->

**Check.**

1. `crash(self, a: V, b: V)` takes any `a` and `b`, and `next` draws them from all of `V`.
   Nothing ties them to a commit in flight, so after a crash `dur` may be any pair. The Dec 10
   review built `torn.spock`, a store that loses data on power loss, and spock passes its
   refinement to `store::main`. Does the spec state the README's claim? If not, the fix is a
   `pending` write in the abstract state, and `torn.spock` as an expected failure.
2. `cert` sets `deadlock = false` ("at the bound, nothing is enabled"). Does that hide a real
   deadlock below the bound?
3. `as_store` maps `dur` through `hist[d]`. Is reading the durable state through the history the
   right abstraction of "what an open would serve"?

---

## C9. raft-rs: the committed-log spec

**Claim.** `raftrs.spock`'s `cert3` (3 nodes, restarts reloading Storage) refines the committed
log of `raftrs_commit.spock`; `cert3_small`'s certificate passes the Lean checker. (testbed
branch `claude/project-thread-b12j1d`, not merged)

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
