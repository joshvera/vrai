# F0026: Contracts at a checked boundary

Design and standalone byte checks. The original inventory from 2026-12-12
uses `codex/contracts` at local `origin/main`
`1dcdd874c4ce5518dff6aa1114983f5b109ccafe`. All line references are to
that tree. The step 1 implementation starts from local `origin/main`
`3345b158c0ebc3e60bb08cae7b62d90b121e4292` (includes PR #216).

**Start with a pure function called twice.** Check its body once for every
admitted input. At each call prove that the argument is admitted, then use
only what the function promised. Reuse the same rule for a concrete trait
instance. For a stateful operation, the promise also says which observations
can change. The hard part is specifying what counts as an observation and
who must produce one.

## Decisions already made

- Josh ruled out empty contracts, including unsatisfiable `requires`. No
  opt-out. Failure to find an input can still be inconclusive.
- Keep ordinary Spock types and checked evaluation. No refinement types or
  hot-path SMT. Rust search performance is a requirement. Expected types
  resolve expressions and Lean mirrors every surface rewrite in the same
  change (`docs/type-directed-syntax.md:19-39`,
  `docs/F0019-surface-semantics.md:1006-1018`).
- Apply Josh's “Ship new checks behind a flag” rule from
  [PR #212](https://github.com/vrai-lang/vrai/pull/212) to each check. It is
  a launch requirement supplied for this design, absent from this base's
  `AGENTS.md`. A failing control and clean full-corpus CI are prerequisites
  for either default enablement or public documentation.
- Freeze the approved model, configuration, observations and checks during
  a repair. Weakening a promise requires Josh's separate approval
  (`docs/F0024-agent-loop.md:8-18`).

## 1. What the base checks

Paths use `R/` for `spock/crates/`, `D/` for `spock/docs/rfds/`,
`S/` for `formal/Surface/Surface/`, `P/` for `formal/Pipeline/Pipeline/`
and `C/` for `formal/Composed/Composed/`. These are source findings.
Fixture counts below are assertions in the tree.

### Pure-trait laws (PR #109)

Rust checks signatures and bounds per instance, makes inherent methods
and rewrites each law to a Boolean method. For finite instances found in
the entry file it generates a separate `M_laws` model. Its initial states
enumerate argument tuples tagged by case. The generated `next` stutters.
Each invariant tests its own tag and returns true for other tags
(`R/spock_types/src/pure.rs:682-720`, `R/spock_types/src/pure.rs:748-755`).
The parent search pays no extra states. Nonfinite instances
are filtered before sizing. A finite case above 1,000,000 inputs or of
unknown size is skipped, and with no retained cases there is no child
(`R/spock_types/src/pure.rs:16-34`, `R/spock_types/src/pure.rs:71`,
`R/spock_types/src/pure.rs:355-405`, `R/spock_types/src/pure.rs:779-849`).
Garage expects 61,952 parent states and 433,483 law states. Keeping the local
value on a timestamp tie breaks commutativity
(`R/spock/tests/pure_traits.rs:31-53`).

Lean independently generates the cases and model
(`S/Pure.lean:352-383`, `S/Pure.lean:551-575`). The surface notes identify
gaps in bound checking and warnings (`docs/pure-traits.md:101-124`).
`lawCheck` checks emission, alias membership and child admissibility.
The law conclusion in `Satisfied` names that invariant and child safety
(`P/Ledger.lean:152-164`, `P/Ledger.lean:189-204`). A nonempty child can
owe all its states to a different case. A witness per case and a reusable
algebraic theorem for callers are new work.

### Function preconditions and postconditions

RFD0009 sketches `requires`, `ensures`, call-site duties and body duties
(`D/RFD0009-contracts-and-proofs.md:29-35`,
`D/RFD0009-contracts-and-proofs.md:120-131`,
`D/RFD0009-contracts-and-proofs.md:314-318`). These remain proposals.
The IR function has parameters, locals, result type, body and recursion
metadata. Rust rejects action guards in functions and executes the body
inline or by subroutine (`R/spock_ir/src/lib.rs:294-305`,
`R/spock_types/src/lower.rs:4546-4551`,
`R/spock_engine/src/compile.rs:2922-2943`). Lean's typed translator inlines
by instance key, handling recursion with `letRec`
(`P/Surface/Tr/Expr.lean:1045-1072`, `P/Surface/Tr/Expr.lean:1096-1135`).
Both routes can encounter an evaluation error. Neither supplies a function
summary. The existing SMT non-vacuity pass concerns model assumptions and
constrained initialization (`R/spock_smt/src/prove.rs:381-388`,
`docs/F0017-proof-certificates.md:336`).

### Effect handlers

Rust checks opacity, linear use and commitment, then substitutes the selected
handler for ordinary model search (`R/spock_types/src/effects/mod.rs:1-18`,
`R/spock_types/src/effects/mod.rs:116-176`). In Lean, `Prog.Refines` and
`soundness` lift per-operation obligations to whole programs. An operation
that never returns can satisfy this safety rule
(`C/Effects.lean:169-177`, `C/Effects.lean:226-229`).

For the pipeline, enumeration checks the substituted model and commitment.
`Conforms` requires related initial states and a matching model outcome
for each good implementation outcome. `FxSafe.transfers` then transfers
workload invariants. `FxSafe.nonvacuous` supplies a behavior for the model's
own handler (`P/FxVerify.lean:25-50`, `P/FxModel.lean:428-436`,
`P/FxVerify.lean:93-110`). Neither conformance of an arbitrary replacement
nor its progress follows from that search. Fair transfer additionally needs
the view and service premises, including service relative to what the
model can do (`P/FxLive.lean:516-524`, `P/FxLive.lean:550-560`,
`docs/F0019-surface-semantics.md:534-567`).

### Action guards and frames

`require p` lowers to a branch with `Stop` on false. A yielded
`Self { ..self, x: e }` copies all other fields. These are transition
semantics in compiled search (`R/spock_types/src/lower.rs:5165-5171`,
`R/spock_types/src/lower.rs:6913-6922`,
`R/spock_engine/src/compile.rs:1124-1135`,
`R/spock_engine/src/compile.rs:1849-1874`). Lean translates the guard
and takes omitted fields from the base (`P/Surface/Tr/Expr.lean:1229-1239`,
`P/Surface/Tr/Expr.lean:698-718`). A different base can change those fields.
Guard and write coverage seek witnesses (`R/spock_engine/src/requires.rs:1-20`,
`R/spock_engine/src/writes.rs:1-15`). A separately declared frame checked
against every yield would catch an unintended write even after a body edit.
Existing model step properties apply to changing steps, including excluded
successors (`P/Constrained.lean:102-132`, `D/RFD0001-spock-language.md:161-170`).

### Component assumptions and guarantees

The pieces are narrower than a general component rule. Model `assumptions`
are closed predicates checked before initialization
(`R/spock_ir/src/lib.rs:693-700`, `R/spock_engine/src/search.rs:1484-1505`,
`P/Surface/Tr/Model.lean:314-323`). Rust can check an explicit projection
through `refines` using initial, step, image and fairness obligations
(`R/spock_types/src/lower/refine.rs:40-99`). Lean can pair two handler
simulations and lift a simulation to behavior inclusion
(`C/EffectLift.lean:418-442`, `C/EffectSubst.lean:396-403`,
`docs/user-effects.md:69-81`). F0024's server projection illustrates the
obligation and the client observations it loses
(`docs/F0024-agent-loop.md:36-62`). Automatic discharge of one component's
environment assumptions from its neighbors' guarantees is proposed.

### Driver contract v2

The generated Rust driver promises that `Took` is visible on return,
`Refused` changed nothing and `Unsupported` could not be driven.
`Broken` aborts without a system verdict. `Unmodelled` reports an output
outside the model's types (`D/F0001-fork-extensions.md:450-485`,
`R/spock/src/types_rust.rs:302-322`, `R/spock/src/types_rust.rs:352-358`).
Concurrent lanes report only what the operation itself showed
(`R/spock/src/types_rust.rs:496-510`).

In-process drive checks a sampled observation sequence against possible
model paths. It pushes a named step or a refusal stutter, rejects refusal
when enabled everywhere in strict mode (no hidden actions), retires an
unsupported input and finishes the session. Both error variants leave
the normal application path (`R/spock_trace/src/drive.rs:272`,
`R/spock_trace/src/drive.rs:426-492`, `docs/F0022-in-process-driving.md:94-117`).
Lean has a conditional theorem about logs of simulated attempts, including
failed attempts (`C/EffectAttemptDriver.lean:182-196`,
`C/EffectAttemptDriver.lean:273-285`). Connecting a concrete v2 adapter,
its reset, failures and observations to those hypotheses remains work.

## 2. One proposed construct

Use one typed relation at a named boundary. A contract selects a subject,
an admission predicate `P(x)` and a promise `Q(x,y)`. The subject supplies
the input type, observable outcome type, scope and whether an outcome is
owed. A frame is a conjunct of `Q` comparing old and new projections.
All predicates are ordinary pure Boolean expressions. A contract introduces
no subtype, implicit conversion, new equality or mutable state.

For the first slice, use an ordinary model setting with references to
declared functions. Only the `contracts` entry below is new syntax.

```spock
fn bump(x: u8) -> u8 { x + 1 }
fn room(x: u8) -> Bool { x < 255 }
fn raised(x: u8, y: u8) -> Bool { y == x + 1 }

struct State { n: u8 }
impl State {
    action init() -> State { State { n: 0 } }
    action next(self) -> State {
        require self.n < 254;
        Self { ..self, n: bump(bump(self.n)) }
    }
    fn even(self) -> Bool { self.n % 2 == 0 }
    fn done(self) -> Bool { self.n == 254 }
}

model counter {
    init = State::init;
    next = State::next;
    invariants = [State::even];
    terminal = State::done;
    contracts = [(bump, room, raised)];
}
```

Resolve `bump` first. For `f(A₁,…,Aₙ) -> B`, the next slots expect
`(A₁,…,Aₙ) -> Bool` and `(A₁,…,Aₙ,B) -> Bool`. Here the expected result
argument is `u8`, and the other operand gives `1` its width. The last
parameter names the result. `requires`, `ensures` and `result` need no
special lexical meaning. These paths are resolved statically, like model
property references. There are no first-class function values. Explicit
qualified names resolve ambiguities. Reject unresolved targets, duplicate
bindings for the same instance, wrong arity, effects in predicates and
out-of-range literals. Outside the setting a tuple keeps its usual meaning.
Resolution alone inserts no runtime check.

Use the effective model after inheritance and concrete bindings. Each
target brings the following interpretation to the same slots. Existing
forms keep their behavior. New checks require explicit selection.

| Subject | Input and admission | Outcome and promise |
| --- | --- | --- |
| Pure function | Actual arguments including receiver. Every evaluated call owes `P`. | Exactly one defined result satisfying `Q`. |
| Trait law | Tuple of operands for one impl. Existing laws use `P = true`. | Evaluate the law body and require `true`. It can compare several method calls. A law stays one claim per instance. |
| Action | Pre-state and parameters. For a guard contract `P` describes enabledness. | False allows no yield. True requires at least one. Every yield satisfies `Q`, including its frame. Compare to the declared guard independently of the body. |
| Effect operation | Related handler states and request under the interface assumptions. | Match each result and new state through the relation, preserving unrelated state. Include modeled failures as values. Record blocking and progress duties separately. |
| Component | Initial interface state and admissible environment history. | Each visible output and projected next state extend a permitted history. Private steps must project to permitted steps or stutters. |
| Driver | Reset, observation history and a supported input, including disabled probes. | A tagged response and observation extend the same matching path under v2. Keep refusal, missing coverage and harness error distinct. |

For example, `(State::send, can_send, sent)` expects predicates over
`(State, Msg)` and `(State, Msg, State)`. A false guard disables a branch.
A false function precondition reached while evaluating the guard is a
caller violation. A later guard or constraint cannot erase it. A failed
predicate evaluation is an error with its own span. Preserve argument order,
short-circuiting, checked arithmetic, explicit wrapping and declared boundary
checks (`docs/F0019-surface-semantics.md:247-256`). Never implement a
postcondition as a filter that drops the offending successor.

## 3. Admit a contract only with evidence

For each request and concrete binding let `D` be its declared input scope
under the recorded assumptions. First establish that those assumptions
are consistent. For a family, require a witness **for each admitted
valuation**, allowing the witness to depend on it. A stateful model still
owes constrained initialization independently
(`P/Ledger.lean:122-141`). Reject an explicit empty list, a missing promise
or a declaration with no subjects. An unannotated model remains legal.
Do not infer a smaller function domain from observed calls. In particular,
a range annotation on a parameter behaves as `Int` outside state checks
(`D/RFD0001-spock-language.md:197-207`). State the bounds in `P` or
record a restricted enumeration scope and prove membership at every use.

1. **Feasibility.** Require `∃ x, D x ∧ eval P x = ok true`. Accept a
   Lean-checked witness or an actual enumerated tuple with its binding,
   domain membership and evaluated predicate. One tuple suffices for
   existence. Recheck it in Lean before using it in a Lean theorem.
2. **Emptiness.** A Lean proof of the negation or a complete, error-free
   traversal of exactly `D` with zero hits refutes feasibility. Refuse
   that contract. For example, `x < 3 && x >= 3` on `u8` has no witness.
   Searching only 0 through 99 for `x == 254` establishes neither answer. Report
   `unknown` and withhold the summary. Never treat evaluation errors,
   missing instances, a timeout or zero observed calls as emptiness.
3. **Realization.** Check that `P` is defined throughout `D`. For every
   admitted input check every actual outcome against `Q` and enforce the
   subject's return duty. A function with `Q = false` fails on its first
   admitted return. For a blocking relation also require a concrete
   admitted, observable outcome somewhere in scope. An everywhere-stuck
   handler cannot earn a contract through `stuck_refines`. A safety
   witness gives no general progress guarantee.

For a law, count tuples of its own tag before applying the invariant.
For an action or operation in a reachable scope, supply a prefix to the
pre-state and a real enabled yield or response. For components check a
jointly realizable initial history and the designated exchange. For a driver
use a reset and a checked supported interaction, with a taken step for a
take claim. A refusal-only probe can witness a refusal claim. All-skipped
campaigns establish nothing. Check each conditional case separately when
it is a named request. A library witness says nothing about whether a given
caller reaches that function. Report call coverage separately.

## 4. One ladder in F0023

Inventory requests before limits and generation. Keep F0023's entry path,
model instance, kind and qualified name, including the concrete impl and
bindings. Identify each caller duty by enclosing instance and call site.
Link feasibility, realization, caller duties and dependencies to the
request. Carry the source graph digest, effective settings, bounds,
projection, evaluation mode, checker revision and dependency identities.
Reject duplicates, stale evidence and missing requests. A generated alias
links to its parent (`docs/F0023-property-ledger.md:16-42`,
`ci/ledger.py:270-290`). The base has five kinds
(`P/Ledger.lean:20-33`). New request kinds would require a separate change.

**Runtime → enumerated → proved** describes the strongest evidence for
the exact claim. Preserve the underlying method and producer. No step
requires running a weaker one first.

| Subject | Runtime observation | Enumerated within recorded bounds | Proved in Lean |
| --- | --- | --- | --- |
| Function | Check entry and return on reached calls | All input tuples, plus separate reachable caller checks | Total body summary and each call's admission |
| Law | Evaluate one operand tuple | Every tagged tuple for that instance | Law theorem for the resolved methods |
| Handler | Match one request and response | All reachable related pairs and outcomes of finite handlers | Initial relation, simulation and transfer, with service for fairness |
| Action | Check one guard and yielded frame | Compare enablement and all yields at every scoped state and argument | Two directions for enabledness and preservation on every yield |
| Component | Validate one projected prefix | Full finite product or justified projection with every environment step | Local guarantees plus compatibility, frame and projection proofs |
| Driver | Check one replayed execution | Exhaust a bounded driver model and schedules | Simulation of the specified implementation under explicit adapter and environment premises |

Use the five existing statuses per checker and run
(`docs/F0023-property-ledger.md:44-65`, `ci/ledger.py:25-57`).
A clean sample leaves a universal claim `unchecked`. Completed exhaustive
Rust evidence can be `proved` **in the engine tier** for the bounded claim,
displayed as *enumerated*. Only a Lean theorem earns the proof rung.
Lean can prove a finite statement by enumeration. Retain its bounds, name
the soundness theorem and distinguish kernel reduction, compiled
`native_decide` and an observed executable answer. Agreement alone supplies
no theorem. A driver model and a binary have different identities.

A validated counterexample gives `refuted`. Replay a reported violation
against the same claim, input and settings, including reachability when
required. Until then keep the report with `unknown`. An attempted but
inconclusive search is `unknown`, a missing translation or procedure is
`unsupported`, and a skipped case or dependent check blocked before it
runs is `unchecked`. A refuted feasibility duty fails the request even
if the implication is true. No evidence erases a conflicting result.
Aggregate by tier with F0023's failure precedence, partial safety and
subset rules. Only Lean can give unqualified `complete`
(`docs/F0023-property-ledger.md:91-117`). Preserve existing exits and
`expect` grading. Nothing here changes the v1 schema.

## 5. Modular checking

### Two calls, one summary

In the counter above, `n` starts at zero and must stay even. The
function domain is all 256 byte values. A dedicated checker can supply
that explicit list. Both front ends currently refuse a full fixed-width
type binder (`R/spock_types/src/lower.rs:4653-4662`,
`S/Check/Expr.lean:2176`).

1. The input `0` witnesses `room`. Check `room` on 256 inputs and the body and
   `raised` on the 255 admitted ones, or prove the same statement
   arithmetically. Under `x < 255`, checked addition cannot overflow.
2. The caller knows `n < 254`, hence `room(n)`. Introduce a fresh
   `y` and use only `raised(n,y)`. Thus `y = n + 1 ≤ 254`, which proves
   `room(y)`. For every `z` satisfying `raised(y,z)`, `z = n + 2` and
   parity is preserved. Neither call needs the body in this argument.
3. Change the guard to `n < 255`. At reachable `254`, the first call
   returns `255`. The second call fails admission before any overflow.
   Separately, change the body to return `x`. The provider fails at zero.
   Weakening the promise to `y > x` leaves the body valid but loses
   the second call proof. At zero the weaker promise permits `255`.
   This is a counterexample to the argument. Replay on the original
   body before alleging a reachable failure.

**State count.** The successful concrete run reaches exactly the 128
even values from 0 through 254. Pure calls add no transitions. Reuse
leaves all 128 states in Rust search. The separate input check adds work
once, with no product of caller states and function inputs. A weak
relational summary can actually add abstract branches. A checker using
it for universal safety must consider every allowed result. Picking one
convenient result would be unsound.

To see a real reduction, add a private bit initially false with an
independent toggle action enabled at every count. Both bit values are
reachable at every count, giving 256 concrete states. For parity alone,
project to `n`. Initialization projects to zero, toggle stutters and
each increment projects to the proved two-call step. These obligations
justify checking 128 projected states for parity. They give no claim
about the bit, deadlock or fair progress. This projection is a separate
proof obligation, never an automatic change to the Rust state key.

**Proof size.** With `k` unshared body derivations of size `B`, inlining
costs about `kB` before continuation reasoning. Sharing costs one `B`
plus feasibility and `k` applications with their admission proofs. For
two sites and a body with 12 arithmetic side conditions this can mean
12 body checks plus two admissions in place of 24 body checks. These
are illustrative obligation counts. The one-addition example may cost
more with a summary. Translation can still duplicate syntax. Measure
generated expression nodes, proof term size and kernel checking time
separately before claiming a saving.

### What Lean must check

Keep the existing concrete meaning. `Tr.accept` already combines checking,
typed translation and handle discipline (`P/Surface/Tr/Accept.lean:24-36`,
`P/Surface/Tr/Accept.lean:52-58`, `docs/F0019-surface-semantics.md:782-807`).
Add a proposed `P/Surface/Tr/Contracts.lean` pass which resolves the
subject and both predicates in that same checked instance. Retain a
call-site correspondence before inlining. Prove that evaluating the
translated application with its actual bindings equals evaluating the
selected body on the resulting arguments, including failures. Respect
receiver evaluation, capture avoidance, parameter and result checks,
and evaluation mode. A digest locates a candidate proof. This equality
connects the proof to the call.

Put the reusable definition and elimination theorem in a proposed
`P/Contracts.lean` beside `SafeCertC` (`P/ProofCert.lean:32-40`,
`P/ProofCert.lean:66-68`). Store the concrete theorem once per resolved
instance in a generated module under `P/Proofs/Gen/`. Import it in the
caller certificate. In this schematic statement `pre`, `run` and `post`
evaluate the translated terms with checked semantics. `D` includes the
parameter domain and applicable assumptions. `K` is the caller's goal.

```lean
def Summary (c : Contract) : Prop :=
  (∃ x, c.D x ∧ c.pre x = .ok true) ∧
  (∀ x, c.D x → ∃ b, c.pre x = .ok b) ∧
  (∀ x, c.D x → c.pre x = .ok true →
    ∃ y, c.run x = .ok y ∧ c.post x y = .ok true)

theorem useSummary (h : Summary c) (hx : c.D x)
    (hp : c.pre x = .ok true)
    (next : ∀ y, c.post x y = .ok true → K y) :
    ∃ y, c.run x = .ok y ∧ K y
```

Discharge the caller's premises only where evaluation reaches the call.
Build summaries in dependency order, including calls inside predicates.
Reject self-supporting proof cycles. Keep recursive groups outside the
pilot until a joint induction proves termination and the promises.
If a callee theorem is unavailable, block dependent modular proofs.
After a body edit recheck the provider against the frozen promise.
Reuse the caller argument only after relinking it to the new proof
with identical assumptions, scope and promise.
An independent concrete check can still report its own narrower result.
No solver answer, unproved axiom or Rust report fills a Lean premise.

For stateful composition, replace the function equation with simulation
of **every** concrete outcome and a separate existence duty wherever
service is promised. Prove compatible initial states. At each reachable
prefix, the environment and already established peer guarantees must
imply the next receiver's assumptions. Prove the step preserves that
relation, ownership of unchanged fields and the observation projection.
For example, a sender promising values up to 3 cannot supply a receiver
that assumes at most 2. Two components each assuming the other sends
first need a joint initialization and progress argument. Reject circular
discharge at the same instant. Temporal claims additionally require the
actual fairness, closure and any service hypotheses.

### Matching the surface

Use the raw parser tree on both sides. Resolve the new setting in Rust
and independently in Lean, retaining the source identity across pure-law
generation and handler substitution. Mirror any expansion, synthesized
binders and spans in `formal/Surface` in the same change. Compare rewritten
trees, acceptance, expected types and evaluation results including errors
and disabled branches. Compare explicit and inferred literal forms after
erasing spans. The existing differential entry points are
`.github/workflows/surface.yml:29-62` and
`.github/workflows/pipeline.yml:83-115`. Add cases for the contract
obligations themselves. Equal parent state counts cannot detect a dropped
clause.

## 6. Cost and release gate

- **Off or unused.** Keep existing model IR, emitted instructions and
  search allocations unchanged. No per-call flag branch, solver, ledger
  update or state-key change. Reject a new setting without its flag so
  users cannot silently lose a check. Existing laws and guards keep
  working.
- **Runtime on.** Compile checks only at selected boundaries. Evaluate
  arguments and result once. Each admitted call pays one `P` and one
  `Q` evaluation, including any collection walks they contain. Retain
  only the necessary old values and materialize diagnostics on failure.
  A checked action pays for each yield and compared field. Driver cost
  includes trace matching over the current possible states.
- **Separate checker.** For `N` tuples and `A` admitted inputs budget
  `N × cost(P) + A × (cost(body) + cost(Q))` for a deterministic
  function. Tuple counts multiply across arguments. Stream cases where
  possible, cap work explicitly and record incomplete coverage. A
  component product can still cost the product of state counts. Lean
  elaboration, proof checking and report assembly stay outside Rust search.
- **Measure before release.** Compare release builds with checks absent,
  disabled and enabled on the same inputs, worker counts and seeds, on
  JIT and VM. Record IR and instruction equality for unused checks, verdicts,
  generated and distinct states, wall time, throughput and peak memory.
  Investigate any repeatable unused-path regression before promotion.

Following Josh's recipe rule in PR #212, put scripts, test runners and
repeatable invocations in a root or subproject `justfile`. Docs, PRs and CI should
use the same recipes. The following recipes are proposed for the
implementation work. None exists at this base.

| Proposed recipe | Responsibility for the selected check |
| --- | --- |
| `just contracts-test <check>` | Run the passing and breaking controls below, including Rust and Lean surface comparisons. |
| `just contracts-bench <check>` | Compare the three release configurations above on JIT and VM. |
| `just contracts-corpus <check>` | Run the full baseline and experimental CI inventories and compare evidence per request. |

Give every new check its own experimental flag, including feasibility,
summary reuse and additions to existing mechanisms. The recipes select
the flag and its prerequisites. A missing prerequisite blocks the claim.
Keep each flag off by default until **both** gates hold for that check
on the candidate revision.

1. A positive control exercises it, an otherwise valid model breaking
   just that promise fails for the right reason, and an empty-domain
   control cannot pass. A parser failure cannot stand in for a violation.
2. Run full-corpus CI with the check enabled and compare with the
   uninstrumented baseline. Independently inventory all models and
   instances under `spock/specs`, `spock/examples` and the surface
   effects corpus, plus the controls. Require exact accounting, exercised
   cases, no unexplained changes, no Rust/Lean disagreement and no
   missing, skipped or inconclusive applicable new check. Show reviewed
   pre-existing partial results separately under F0023
   (`docs/F0023-property-ledger.md:216-221`). Record revision, recipes, arguments,
   counts, exclusions and CI run. A filtered run or an ordinary Gate
   success alone cannot qualify (`.github/workflows/gate.yml:1-18`).

## 7. Smallest acceptance tests, in order

Step 1 and standalone provider enumeration from step 2 are available.
Runtime checks at call sites and the remaining steps are proposals.

| Step | Passing control | Breaking model and expected result |
| --- | --- | --- |
| 1. Typed setting and feasibility | `bump` with `x == 254` admits exactly one byte. Inferred and suffixed literals agree. | Empty list and missing promise are rejected. `x < 3 && x >= 3` is refused after exhaustion. A truncated singleton search is unknown. `x < 256` is a type error. |
| 2. Function runtime and enumeration | Check the two-call counter on JIT and VM. An unselected branch containing `bump(255)` stays unevaluated. | Weaken the guard as above for a caller failure. Return `x` for a postcondition failure. Admit 255 for checked overflow. Each report names the clause or expression, site and input. |
| 3. Lean reuse | One theorem supports both calls and proves parity. | Remove the theorem or change a binding. Both proofs must stop. Weaken `raised` to strict growth and the second admission is no longer derivable. |
| 4. Trait instances | Boolean OR commutes on four pairs. Keep parent counts unchanged and reuse the instance theorem. | Left projection fails on `(false,true)`. Add an empty case beside a populated one and refuse that case. An over-limit sibling remains unchecked. |
| 5. Action guard and frame | A one-slot send is enabled exactly when empty and preserves the owner. | Remove the guard, then separately change the owner on one nondeterministic branch. Detect the extra yield and the frame violation respectively, even on an excluded successor. |
| 6. Handler substitution | Transfer the bag token invariant with the initial relation and operation simulation. | `Dup` keeps the delivered token. Reject substitution. A conforming but starving run cannot obtain fair transfer (`P/Proofs/ElabFx.lean:72-101`, `P/Proofs/ElabFx.lean:163-175`). |
| 7. Component composition | Prove the bit projection and connect a sender bounded by 2 to the receiver above. | Allow a reachable send of 3. Report the receiver's unmet assumption with the prefix. Let toggle change the count by one and reject the projection. |
| 8. Driver evidence | Reset a one-slot store, take a write, observe it and refuse a disabled probe unchanged. | Acknowledge without writing, mutate on refusal, or refuse an everywhere-enabled write without hidden steps. Reject each trace or strict refusal. All unsupported gives no coverage. A broken harness gives no system verdict. |

### Standalone contract checks

In `research/contracts`, run `just provider` to check the
[counter](../spock/crates/spock/tests/fixtures/contracts/counter.spock).
The model requests `contracts = [(bump, room, raised)];`. Of 256 inputs,
`room` admits 255. For each of those, `bump` returns a byte that satisfies
`raised`. The first witness is zero.

On `spock check`, `--contract-feasibility` enumerates admissions for one
concrete model. Add `--contract-provider` to evaluate the body and check the
postcondition on each admitted input. A false postcondition reports the
input and result and fails. An empty admission domain fails in either mode.
Both modes replace state search. They do not check that callers satisfy
the admission predicate. Without the feasibility flag both checkers
reject the setting. The old `--experimental-contract-feasibility` and
`--experimental-contract-provider` spellings remain aliases.

Use the exact concrete model name, including any expanded bindings such as
`counter[Net=Other]`. The checker supports local, non-generic effect traits.
An initializer in `impl State` selects the same instances whether it returns
`Self` or `State`. Each selected handler must declare every required
operation with the matching signature, including unused operations.

The effective model supplies the requests after inheritance. Resolve each
subject with one `u8` input, then check both pure predicates against its
signature. Validate literals even in patterns, skipped branches and promises.

Initialize every effective constant once in dependency order before checking
model assumptions. Undefined or unsupported initialization blocks the check,
even if no predicate reads the constant. This includes implicit integer
range bounds outside the Boolean and byte fragment. An unsupported or false
assumption also blocks the check. The admission domain is all 256 bytes,
independent of reachability.

Each request reports its model and resolved triple, the number checked,
the number admitted and the first witness if any. An error-free full pass
with no witness reports `empty` and fails. The `--contract-limit` option
bounds the prefix length. An incomplete pass reports `unknown`, even with
a witness, since definedness remains open. Undefined arithmetic reports the
input and location. The checker evaluates Boolean and byte literals, the
argument, bound scalar constants, Boolean connectives, comparisons, simple
conditionals and byte arithmetic (including wrapping and saturating
addition, subtraction and multiplication). Unsupported expressions, including
helper calls, stop the request without an emptiness verdict.

Run `just differential` in `research/contracts` for the Rust and Lean Surface
controls. The [contract differential](../.github/workflows/contracts.yml)
runs `just corpus` nightly and on demand. It compares ordinary and
contract-mode release IR, checks both spellings against both executables
and saves one result per concrete model in `contract-results/models.jsonl`.
These modes return before JIT or VM compilation. Only the ordinary
counter control searches states on both backends.

The current core and effects models declare no contracts. Their refusals
are compatibility checks. The two SharedWire symmetry models in
[`two_phase_sym.spock`](../spock/bench/effects/symmetry/two_phase_sym.spock)
already fail Rust lowering because their queue depends on atom order.
Surface accepts the setting and reports no contracts. The job checks
these two identities and diagnostics separately. The [Spock 0.18 additions](../research/contracts/core-018.txt)
pin 29 more core models by identity, Rust lowering result and Surface
refusal. Seven already fail Rust lowering. On 13 more, Surface reports
a front-end limit before checking for contracts. A new request needs
an explicit expectation. The passing and breaking controls exercise
the contract evaluator. These comparisons are executable observations,
with no claim about summary reuse or whole-model safety.

## Decisions settled by Josh, 2026-12-12

1. **Attachment.** Contracts start as model-scoped triples with explicit
   input domains and effective bindings.
2. **Publication.** Reusable function summaries are named requests under
   a model. Standalone checking started behind experimental flags.
3. **Availability.** Potentially blocking handlers need explicit availability
   promises. Always enforce the nonempty-case rule.

## Shortcuts

No agreed step 1 check is waived. A deliberate deferral needs a linked
`shortcut` issue here with the risk and exit test.
