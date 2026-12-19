# G1 unified certification driver

**Experimental design and results for [#569](https://github.com/vrai-lang/vrai/issues/569).**
A user selects a Spock model and supplies ordinary surface invariants.
One opt-in request asks for a kernel-checked answer. The user needs
neither a strategy choice nor a Lean file. The names and schemas below
are proposals. This draft leaves the [G0 inventory](f0029-migration-inventory.md#the-first-g1-change),
the frozen finite pilot and the [graduation gates](../F0029-evidence-producing-elaboration.md#implementation-plan)
unchanged.

**Approved execution policy.** [#566's strict rule](https://github.com/vrai-lang/vrai/blob/cd6d7eb87/spock/crates/spock_report/src/evidence.rs#L1758-L1799)
requires a complete Rust engine run with exit 0 for success. Its
[raw exit check](https://github.com/vrai-lang/vrai/blob/cd6d7eb87/spock/crates/spock_report/src/evidence.rs#L1620-L1647)
also rejects a certificate with no engine exit. Induction needs no
reachable-state search and one finite engine run cannot cover every N.
Keep that rule for every existing invocation. G1 uses a separate opt-in
`proof_only` execution policy, selected up front, bound into the
request and printed in the result. Report the engine as `not_run` with
no exit. Never manufacture a pass or switch policies after a budget stop.
Identify the verifier and the proof method on every certified result.

### Checkpoint 1. Fixed-instance report boundary

The [experimental report module](../../spock/crates/spock_report/src/evidence/proof_only.rs)
adds a separate `vrai.certification/2` candidate and a write-only
`vrai.evidence-report/2` result. Only `assess` constructs the report.
The scope is `surface_and_core` for one instance. A finite proposal
can yield either `finite_closure` or `replay`. A replay request can
only refute a named safety goal. Both require a successful verifier
process. The CLI must supply its actual exit, stdout and the digest of
the bytes sent. The verifier's statement must bind that digest, the
exact candidate, all ordered requests and mandatory checks. In
particular, changing an unrefuted sibling invalidates a replay receipt.
The checker must derive the conclusion, including the slot and trace
digest, from the theorem it verified. Echoing proposal data is unsafe.

The [tests](../../spock/crates/spock_report/src/evidence/tests/proof_only.rs)
construct process observations at this boundary. They establish no
new model verdict. The CLI, verifier invocation and pins, automatic
strategy selection, unnamed targets, induction and families remain to
be integrated. The interface below describes the complete target.

**Verification.** The blind protocol was committed at `691ac53c8`.
After integrating #566, the baseline experimental report suite passed
60 tests. The new crossed-inventory control first accepted a replay
after an unrelated request's specialization changed. Binding the whole
inventory closed that gap. The single-crate guarded equivalents of
`evidence-test` passed 71 report tests (including ten new unit tests
and one compile-fail doctest) and 11 strict CLI unit plus 11 strict
CLI integration tests. The unit filter excluded 53 unrelated CLI tests.
Nine default-feature report tests passed separately. The strict
integration tests use process doubles. The real Lean gate and ordinary
Rust performance comparison remain open.

### Checkpoint 2. CLI request and process boundary

The [opt-in CLI](../../spock/crates/spock/src/certified_strict/proof.rs)
selects a strategy before any search. It keeps the strict switches
mutually exclusive with proof-only, limits the accepted options, and
binds the locally lowered program, Surface export, transitive graph,
requests, selection, settings, witness and tool pins. Only a second
process receives the verification packet. The CLI checks its exit and
stdout and repeats the local load, export and pin checks. This checkpoint
has no bundled verifier yet. An absent installation exits 150. Induction
and family proofs are still refused.

At `6d25c518f` scalar35 found that an unresolved sibling lost its
reason. Both controls reproduced the old behavior, reporting an open
obligation or an unchecked sibling. The row now retains the resolution
error. It takes precedence over an open obligation in the summary while
a checked counterexample still settles failure. The guarded single-crate
checks from `evidence-test` passed 73 report tests, six proof-only CLI
tests and 11 strict units (53 unrelated units filtered). The strict
integration suite was not repeated at this checkpoint.

### Checkpoint 3. Finite closure and replay

The experimental `experimental-driver-install` and `experimental-driver-test`
recipes in [the pilot justfile](../../formal/experimental/f0029/justfile)
install and exercise a private CLI bundle. Use Python 3.10+, a fresh
trusted module directory, pinned Lean 4.37.0 and the feature-built
exporter and CLI. Installation is trusted. Rehashing the installed
files detects drift, it does not authenticate a malicious installer.

[The supervisor](../../formal/experimental/f0029/driver.py) runs
the existing `FiniteGenerate` and `FiniteVerify` in separate private
directories. Only verification can emit a receipt. The audited theorem
determines the scope, diagnosis and slot. The verifier maps ordered
predicate references and settings to the CLI's independent inventory,
including typing and generated checks, and hashes the exact packet and
trace. Save the result's `artifact` field as the input to `--witness`.
The artifact contains the graph, selection and typed evidence. A trace
is final-state first. A deadlock or failed generated check refutes its
mandatory row. A step or predicate fault refutes safety without claiming
that a named Boolean predicate returned false.

**Checks.** Guarded CLI requests were captured at the proposer input.
Direct `lane_lean.py` checks on their exported graphs verified three
and 34 states for lost-update and transaction commit, the five-state
lost-update violation and its replay, and generated, deadlock, step
fault and predicate fault failures. The mixed failure selected fault
slot 1 ahead of false slot 0. Deleting a trace state failed verification
and the audit. FIFO refused the frame. A one-state cap left an open
obligation. All seven checked summaries agreed with the proposed
classifications. Peak verification RSS was 1,458,061,312 bytes.
Guarded Rust tests passed 74 report checks and six CLI controls.
The nested fleet slot lock is inaccessible inside this lane's sandbox.
The installed CLI failed closed at 150 there. These are component
checks, with the full `experimental-driver-test` still owed on a host
allowed to invoke the guard as a child.

### Checkpoint 4. Induction and positive atom families

`experimental-driver-modules` adds the shared proofs and generators
to a fresh `experimental-induction-modules` build. The CLI selects
fixed induction for explicit `inductive` hints or a pinned request.
[DriverInput](../../formal/experimental/f0029/DriverInput.lean) reads
the selected entry model, recognizes one nonempty list of qualified
references alongside an explicit invariant list, and defines two
views of the raw input. One removes just the proof hint. The other
also appends the hints to the goals. Both must produce typed evidence.
[DriverSelect](../../formal/experimental/f0029/DriverSelect.lean)
proves the exact reference list and the equality of loads, assumptions,
starts, successors and deadlock policies. The general transfer theorem
projects the observation prefix and proves safety in both semantics
for the original goals. Only the original goals get requested rows.

With `--family RM` the first supported family has one atom carrier with
numbered labels from 1, a uniform table, one binary universal assertion
and deadlock disabled. The driver reuses the M7 proof at arbitrary
positive N, including freshness, selection, exact declarations and
predicates, N = 1 and recovery of the original input. It requires the
raw graph unchanged and matches the requested carrier, stem and anchor
in the checked summary. Additional family hints are unsupported.

Shape diagnostics precede the attempt. The proposer tries the actual
proof once so it can return an open goal and phase. For a candidate
the verifier regenerates and audits all proofs in a fresh directory.
Any failure on this second pass is an evidence error. There is no
reachable-state enumeration in either pass. This duplicates successful
proof work and avoids trusting a cached per-request module.

| Direct guarded pass, including probe | Seconds | Peak RSS bytes |
|---|---:|---:|
| Snapshot store, small | 15.13 | 1,459,961,856 |
| Lost update, one process with separate phases hint | 5.81 | 1,157,726,208 |
| Transaction commit, three managers | 5.34 | 1,128,939,520 |
| Transaction commit, all positive sizes | 5.05 | 1,123,745,792 |

The same CLI-captured inputs passed the supervisor's subject checks.
A false auxiliary predicate left initialization open. Omitting the
phases predicate left checked addition open in `InductionSafety`.
The store's no-open predicate and the abort mutant left goals in
`InductionAdvance` and `ParametricStep`. A different carrier was
unsupported. No failed obligation yielded a violation. Guarded Rust
tests passed 75 report checks and six CLI controls. The times cover
one pass, excluding installation, CLI binding and the repeated verifier.
The nested guard restriction at checkpoint 3 still applies.

### Checkpoint 5. Family replay

For a positive-size family, a witness contains the finite failure
artifact with the original Surface graph plus `carrier` and `size`.
The trace itself must be for that size. [DriverReplay](../../formal/experimental/f0029/DriverReplay.lean)
rebuilds the exact member, proves its size, selection and unchanged
declarations, and applies the same finite replay theorem, including
earlier clean states and first-failure order. The verifier checks
the carrier and size and the typed receipt binds the nonzero size.
Instance replays cannot supply one. A family replay cannot prove safety.

The M7 mutant's five-state path at N = 2 passed direct kernel verification.
The same path with the original protocol's own graph failed at
`Finite.accepts`. N = 0 failed the positivity proof. The supervisor
also rejected a crossed carrier and changed size. A separate regression
found that multiline Lean goals violated the report's single-line text
rule. The normalized open safety goal passed the text check. Guarded
Rust tests passed 76 report tests, six CLI controls and 11 strict units.
These component checks retain the checkpoint 3 integration caveat.

### Checkpoint 6. Wider checks and operational handoff

The experimental entry point is feature gated. Use the pilot
[justfile](../../formal/experimental/f0029/justfile) recipes in this order.

1. Start with a fresh `experimental-induction-modules` tree. Add
   `experimental-driver-modules` using the absolute fleet lane runner.
2. Build `spock-cli` (binary `spock`) and `spock_types` (example
   `surface_ast_dump`) separately, both with `experimental-certified-run`.
   Use `experimental-driver-install` with the runner, module directory,
   exporter, CLI and a new private output directory. Record the bundle
   digest. Only a trusted install may supply the checker.
3. Run `experimental-driver-transport` and `experimental-driver-test`
   with the installation directory. The former substitutes the guard
   only in a disposable copy. The latter requires a host allowed to
   acquire the fleet guard lock from a child process. Do not substitute
   transport tests for the latter gate.

**Direct guarded regressions.** The new [development cases](../../formal/experimental/f0029/driver_cases.py)
exercise the shared path. The additional component runs below used
the CLI-selected input and stock kernel, one pass each. A fresh
feature-built exporter reproduced all 34 sampled input graphs from
checkpoints 3 to 6. The M4b holdout was already known at G1.

| Family | Observations |
|---|---|
| Closure | Channel and Asynch Interface 12 each, Simple 723, changed constant 51, changed domain 8. Simple used 54.98 s including proposal and peaked at 3,831,611,392 bytes. |
| Replay | Hanoi eight states, river crossing 12, frozen `head_on` six. The latter refutes occurrence 1 at slot 2 with the generated check at slot 0. |
| Budget | The 2,641-state request store stopped at 1,024 unique states. No closure claim. |
| Induction | Multiple starts (Channel), integer-indexed tables (Simple and Regular) and message receipts succeeded. Regular took 25.34 s, peak 1,567,703,040 bytes. |
| Open | A later bad initial row, a missing index, signed overflow and an unsent message left initialization, safety, safety and preservation open respectively. |

The unsent-message proposal originally produced a generic tactic failure.
One added fallback in `prove_subset` leaves the residual goal for Lean
to print. The same proposal still failed the kernel check and now named
the obligation. The receipt positive rechecked. No theorem statement or
proof body changed. Six captured open goals survived single-line reporting
and were rejected as verifier failures when presented in that phase.

**Transport.** Ten CLI cases passed with the guard double, including
two success paths, an open goal and seven evidence errors. The latter
cover partial input delivery, a guard stop, missing output, wrong goal,
nonzero exit despite output, source drift and template drift. These are
process checks only. With the real nested guard this sandbox refused
the slot lock and the CLI returned 150. The host run below exercises
the real installation.

**Ordinary Rust.** `experimental-driver-perf` used guarded Rust 1.97
debug builds of the pre-driver tree at `69f8bd3f5`, ordinary G1 and
feature-enabled G1 at `2251289cd`, without requesting certification.
One warm-up per binary and model preceded 18 measured runs per pair,
balanced across all six orders. All 108 uncached checks agreed on the
verdict, distinct and generated counts and depth. Median engine / wall
times in milliseconds follow. These are local smoke measurements.
Hosted paired performance remains the graduation gate.

| Model | Pre-driver | Ordinary G1 | Feature on, option absent |
|---|---:|---:|---:|
| Simple | 19.701 / 28.912 | 19.695 / 29.160 | 19.656 / 29.175 |
| Request store | 24.682 / 34.409 | 24.775 / 34.595 | 24.937 / 34.591 |

The shared Cargo cache printed stale or unknown version labels. The
comparison used the build inputs and private binary copies. Proof
identities hash the executable bytes independently of the label.

### G1 installed acceptance and product test

The host ran `experimental-driver-test` at `9e22140b5` with the real
fleet guard. Exit 0 across 43 cases, with 15 certified, 10 certified
violations, 12 expected incompletes and six expected evidence errors.
The selected strategies were finite (18), replay (8), induction (14)
and parametric (3). The positive family proof for `tcommit.three_rms`
took 12.888 s. The host log SHA-256 is
`8fe44b198d3925786e30430aab2878c972c98e6abb6b3c84a120763c53cba924`.
This is the G1 acceptance run for that revision. It predates the four
additional cases below and the stricter report checks.

An independent author supplied `chain_register.spock` with three nodes,
up to three writes and ordinary surface invariants. Its SHA-256 is
`ea1ccd152229678cb67657dd2e62a1b4698a8dfd2180bcadf54ea341385c1d58`.
The host reports identify the CLI and exporter by SHA-256
`102e0a851df8ffc6569bdd5ab4b5e30345d477fafc90cd834a638336b8080789` and
`4c38dc2b145dd47798baea013ba1830a8a91b23e62761aa37baa45e720b0dbdc`.
The input, author notes and reports stayed outside the lane and unchanged.
Auto handled both selections without edits or user Lean.

| Selection and strategy | Result | CLI wall | Verifier peak bytes |
|---|---|---:|---:|
| `safe`, auto | Stock kernel finite closure, 35 states, all three invariants | 4.567 s | 1,364,721,664 |
| `broken_early_ack`, auto | Stock kernel replay refuting `State::read_fresh` in four states | 3.455 s | 872,251,392 |
| `safe`, inductive | Exit 15, unsupported, no receipt | 2.006 s | No verification |

**Induction boundary before the extension.** The checked frontend accepts the model. Starts
and the generated bounds check pass. A guarded per-expression probe
found the first refusal at `!self.stale_read`. Symbolic scalar columns
range over general values. The generator lacks a proof of the Boolean
tag needed for that direct test. Explicit `self.stale_read == false`
expresses this predicate using the supported equality rule. Independently,
`chain_monotone`, `tail_has_acked` and the step code need integer ordering
beyond the current induction fragment. Rewriting the first predicate
alone cannot prove the protocol. All three original unsupported rows
reflected one blocked joint proof.

The diagnostic now gives the first invariant occurrence and name and
suggests the equality form. The separate [indicator regression](../../formal/experimental/f0029/fixtures/indicator.spock)
exercises negation, a subsequent order comparison and successful induction
after the equality rewrite. The rewrite exposed a redundant tactic after
simplification had closed the goal. Applying it only to remaining goals
let the stock kernel check `F0029.Induction.Run.certified` with the three allowed
axioms. Six direct guarded phases used at most 1,031,880,704 bytes.

**Review follow-up.** Fleet reviewer scalar35 closed checkpoint 1 and
found two further gaps at `9e22140b5`. Strategy applicability now precedes
initialization. On the same failing later start, fixed induction still
reports inconclusive and the new `--family RM` control reports unsupported
carrier. All 15 earlier probe outputs compared byte for byte. This changes
diagnostics and proof generation, with no theorem statement changes.

The [report checks](../../formal/experimental/f0029/driver_report.py)
bind exits, verdicts, subject, method and receipt presence. The transport
test accepted all five malformed replies before the fix under optimized
Python. It now rejects all five. The ten transport cases and 108 ordinary
Rust comparisons passed with optimization enabled. Installation resolves
Python 3.10+ to the interpreter executable. Transport doubles confer no
proof credit.

**G1 acceptance at `418800dd6`.** Fleet reviewer scalar35 returned READY.
The host ran `experimental-driver-test` under optimized Python on the
installation used for the [G2 runs](f0029-g2.md#rescored-host-runs).
Exit zero across 47 cases, with 16 certifications, 10 certified violations,
15 expected incomplete answers and six expected evidence errors. Log
SHA-256 `ea4645d3bbe9c8d5b3d6875601acf3c6767cbd7d41de6f5615a5af52354d3fc9`.
This run predates the induction changes below.

### Plan for direct Boolean tests and integer ordering

The plan below records the starting point at `77eb9f9af`.

**Target.** Certify the unchanged `chain_register.safe` by fixed induction
with all three supplied invariants, no state search, user Lean or SMT.
Keep the existing four-state replay for `broken_early_ack`. The observed
finite success leaves the induction requirement open.

| Work | Obligations | Estimated checkpoints |
|---|---|---:|
| Boolean fields | Use the checked shape to propose Lean `Bool` columns encoded as `Val.bool`. Reflect direct reads, negation, short-circuit connectives and Boolean writes. Prove exact encoding of every start and closure under every enabled return. | 2–3 |
| Integer fields and fixed table entries | Encode signed payloads as `Val.int`. Prove tag and signed 64-bit bounds through initialization and preservation. Reflect `<` on successful reads and reuse [operand reversal and negation](../../formal/experimental/f0029/ModelResolve.lean#L452-L468) for the other comparisons. Use core Lean `omega` on linear goals after proving lookup and checked arithmetic succeed. | 3–5 |
| Guarded actions and regression | Specialize bounded indices and closed constants, including the acknowledgement branch. Check write, forward, acknowledgement and read for fault freedom, preservation and progress where requested. Rerun the installed suite and measure proof edits, wall time and peak RSS under the 16 GiB guard. | 3–5 |

Reuse [Columns](../../formal/experimental/f0029/InductionRules.lean#L8-L51)
and its existing source obligations. For every well-formed symbolic row,
the kernel must check that the predicate holds **iff** the independent
source observations succeed and are true, including generated bounds. Keep
[evaluation faults](../../formal/experimental/f0029/ModelSource.lean#L262-L290)
distinct from false. Never assume a tag from the first start or a declared
range from the type alone. Use the pre-state bounds and the write guard
to prove the increment fits before reasoning about its result. For a read,
use `tail_has_acked` and `read_fresh` to prove that `stale_read` stays false.

The hardest case is the last index. Prove the guard false before expanding
the right side of `&&` or `==>` and before constructing an update at
`i + 1`. [Step generation](../../formal/experimental/f0029/InductionSteps.lean#L72-L91)
currently visits the body eagerly. Keep the full source equation so
reversing the guard or enabling that access exposes the fault.

Budget **8–13 checkpoints** for this fixed-size fragment. First require
the [indicator](../../formal/experimental/f0029/fixtures/indicator.spock)
direct and comparison cases to pass. Add a wrong-tag encoding control
and keep the overflow and enabled out-of-range cases. A failed proof
alone stays inconclusive.
Stop on repeated stalls with the first residual goal and reproducer.
No design decision is needed for this plan. Changing auto selection or
the certification contract would be a separate decision.

### Fixed induction on the product input

At `ee8a163eb` the stock Lean 4.37.0 kernel checked
`F0029.Induction.Run.certified` for the unchanged `chain_register.safe`.
The exported graph matched the independent finite report's Surface
object. The original ordered requests were `read_fresh`,
`chain_monotone` and `tail_has_acked`, with one generated bounds
predicate and deadlock checking enabled. There were no assumptions or
extra hints. The result covers initialization, fault freedom, preservation,
progress and the requested safety predicates in source and core for
three nodes and three writes. It uses zero model-specific Lean, no
reachable-state search and no SMT. The final axiom audit found only
`propext`, `Classical.choice` and `Quot.sound`.

| Direct guarded run | Sum of Lean wall times | Largest child RSS |
|---|---:|---:|
| Applicability probe and all six proof phases | 6.906 s | 1,230,536,704 B |
| Fresh proof from the installed templates and modules, six phases | 6.505 s | 1,229,160,448 B |

Both runs used `lane_lean.py`, one thread and the 16 GiB guard. The
second used installation digest
`5946e08909b4806c4e211bdb28529e4e5251d71538c35c705859846ee295d5a2`.
The two subjects matched exactly and passed the driver's inventory check
against the original inductive request. Timings exclude CLI overhead.
The lane's nested CLI invocation could not open the guard's slot file.

**G1 installed product acceptance.** The host ran
`experimental-driver-test` with optimized Python on the verified installation
for `ee8a163eb`. All 51 cases passed (exit 0, log SHA-256
`484fd51db397707f6bf4eed02071a068bb6f3923036e8de9756e938bb7056550`).
With the unchanged independent protocol and its three surface invariants,
the installed CLI certified `safe` by fixed induction in 16.136 s,
exit 0, peak verifier phase 1,229,160,448 bytes. The report names
`induction` and `stock_lean_kernel`, receipt
`8d953ad2064f261a4a1f8796385e8d150bb5426cbff51dc89e11882e7902d5d0`.
On `broken_early_ack` the same strategy left `InductionAdvance` open
(8.193 s, incomplete, exit 15, no receipt). Auto certifies the violation
by replay. These are installed binary observations. The shared induction
extension followed the initial blind refusal, so this rerun counts as
product regression evidence and stays separate from the G3 blind challenge.

**Proof changes since G1.** Three new reusable theorems in
[InductionRules](../../formal/experimental/f0029/InductionRules.lean#L189-L223)
relate range membership to inequalities, establish successful checked
literals and recover signed integer payloads for bounded draws. No
existing named Lean theorem statement or handwritten theorem body
changed. Two [preservation tactics](../../formal/experimental/f0029/InductionAdvance.lean)
and the generated proofs for initialization, observation and step
equations, fault freedom and preservation changed. The kernel checks
the proposed tags and all starts. Integer writes require signed 64-bit
bounds from the pre-state and guard before rebuilding a map. In
particular, the source evaluates the increment before the update.
The independent successor equation rejected the first attempt to build
the updated table directly.

The two step proofs each covered five returns, one write, two forwards,
one acknowledgement and one read. The last forward short-circuits at
the index guard. The generator can skip an operand only on a successful
fixed test that determines the result. When the right operand runs,
the source still checks its Boolean tag. Omitting that check at
`fe80ffd6f` broke the observation equation for Regular and the message
set controls. Both positive proofs passed after restoring the check.

**Controls.** The original `broken_early_ack` requests only
`read_fresh`. Its read preservation goal needs
`acked ≤ ver[tail]` and stays open. Separately, the kernel verified
the original four-state replay refuting occurrence 0 at slot 1.
In the separate [guarded fixture](../../formal/experimental/f0029/fixtures/guarded.spock)
the correct limit proves safety. Changing only the read limit from 2
to 3 opens `InductionSafety` with goal `False`. A one-state kernel
replay confirms a step fault. The two corrupt initial tag controls
refuse Boolean-as-integer and integer-as-Boolean.

The ordinary Rust checker completed the guarded fixture in 36 distinct
states and reported a missing map key from the initial state on the
exposed selection (ordinary exit 150). The proof-only replay classifies
that evaluation fault as a mandatory violation.

**Direct regression checks at `ee8a163eb`.** Thirteen fixed proofs
passed, counting the product, guarded fixture, four indicator selections,
strengthened LostUpdate, snapshot store, TCommit, Channel, Simple,
Regular and the receipt model. The parametric TCommit proof passed
separately. Safety stayed open for exposed, missing key, weak LostUpdate
and overflow. Preservation stayed open for broken early acknowledgement,
unsent receipt and the store with the extra `no_open` invariant. None
of these seven failed proofs received credit. Regular took 25.513 s
including its probe, with 1,596,145,664 B peak. The ten optimized
transport controls also passed on a disposable copy.

## One request

Under the `experimental-certified-run` feature, extend `spock check`
with `--experimental-certify[=STRATEGY]`. The bare option selects `auto`.
It requires proof-only certification using `spock_report/experimental-evidence`.
Reject combinations with the old certified-run switches. With the option
absent, ordinary checking keeps its existing path, with no graph hashing,
proof data allocation, extra search or Lean process.

| Input | Meaning |
|---|---|
| Entry file and `--model` | Exactly one selection and its transitive imports. Read the effective settings, constants, bindings, domains and request order. Initially refuse external bindings until independently checked. |
| Model declarations | Keep `invariants` and other requested properties as goals. Read optional [`inductive`](../../spock/specs/ewd998.spock) declarations as a proposed strengthening J. Without them, induction tries the conjunction of state invariants. A predicate in both lists has both roles. |
| Strategy | `auto`, `replay`, `finite`, `inductive` or `parametric`. Record both requested and selected values and the selection reason. |
| Optional `--family` | A data description naming the selected carrier, symbolic parameter, admissible domain and label rule. First support one atom carrier over positive N with a checked original instance. Omission requests exactly the file's instance. |
| Optional `--witness` | Trace data with origin, selection, bindings, diagnosis and occurrence. A family witness also supplies N. The verifier derives the actual diagnosis. |
| Limits | Bind the effective search cap, proof budget and verifier limits. Start finite proposal at the pilot's 1,024-state cap. Retain the 16 GiB guard. |

These are frontend requirements. For example, [the current frame reader](../../formal/experimental/f0029/Frame.lean)
needs extension to retain `inductive` and resolve each function in the
selected environment. An unrecognized setting cannot be ignored.

The first proof scope is **the quoted Surface graph and its F0029 core**
for the declared semantics and domain. Label it explicitly. Keep the
instance/family distinction separate from semantic scope. Equality of
exported bytes or matching observations gives no theorem about the
parser, production checker or Rust execution. Refuse requests for an
unavailable scope. [G4](../F0029-evidence-producing-elaboration.md#technical-gates-and-measurements)
still owes production compatibility, independent source semantics,
F0028 completeness and preservation, SI-05 and human review.

## Deterministic selection

Resolve the request before choosing. For `auto`, use the first matching
row. A pinned strategy must fit its inputs. Replay requires a witness.
Parametric induction requires a family. Fixed induction and finite search
require an instance. Only replay accepts a supplied trace. Report an
incompatible choice as unsupported.
Do not silently change strategy, drop a property or shrink the domain.

| Condition | Route | Required evidence |
|---|---|---|
| Witness supplied | Replay | Check the initial state, every edge, earlier clean observations and final diagnosis in both semantics. For a family, prove membership and the exact instantiated graph. Apply the [finite diagnosis](../../formal/experimental/f0029/FiniteVerdict.lean) order for its fragment (step fault, predicate fault, first false slot, enabled deadlock). Replay can refute safety only. |
| Family requested | Parametric | One proof for arbitrary admissible N, including nonempty domain, carrier size and freshness, unchanged declarations, requests and original instance, production of evidence at every N and symbolic induction. |
| Fixed instance with explicit strengthening | Inductive | Prove every admitted start satisfies J, every enabled return preserves J, evaluation is fault-free, J entails requested safety and required progress holds when enabled. Check all draws, disabled branches and step obligations. |
| Remaining fixed instance | Finite | Propose a closed tree or a trace. Check every start and successor using `checkTree_sound` or P5 chunks with global membership, cross-chunk edges and no remaining suffix. Send a trace through the same replay check. |

An inductive failure may supply a substitution. Preserve its obligation
and branch. Only a separate checked path from a real start to a requested
failure can turn it into a counterexample. An auxiliary predicate can
fail even on reachable states without refuting the requested property.
Neither induction route enumerates reachable states. No route dispatches
by model name, imports a fixture proof or calls recovery.

## Four results

Return one typed result per invocation plus the per-request and mandatory
entries, scope, domain, strategy, limits, resource use and trust assumptions.
Keep the [#566 outer verdicts](https://github.com/vrai-lang/vrai/blob/cd6d7eb87/spock/crates/spock/src/certified_strict.rs#L89-L92)
`certified`, `certified_violation`, `incomplete` and `evidence_failure`.
The nested kind distinguishes the two incomplete outcomes.

| Kind | Exit | Evidence or diagnostic |
|---|---:|---|
| Certified safe | 0 | Whole requested scope, accepted kernel receipt, nonempty initialization and complete, positive obligation coverage. Show the quantifier and domain for a family. |
| Certified counterexample | 1 | Checked reachable violation of a specific request or required check. Return the replayable trace, origin, failing site or slot, failure kind and any witnessing N. |
| Unsupported | 15 | First unsupported construct, setting, scope or strategy in source or request order, with location and affected keys. Keep all other requests visible. |
| Inconclusive | 15 | Supported goal still open. Identify phase, key, start or action, branch and substitution when known, or the exhausted proposal budget with limit and consumption. |

A checked counterexample settles failure even when other goals remain
open. Leave those entries unresolved. Otherwise report the first unsupported
dependency, then the first open obligation if everything is supported.
A refused trace or
certificate **claiming success**, malformed or stale evidence, missing
output, checker timeout, crash, failed audit or contradiction takes
#566's **evidence failure** path (150) ahead of all four results. A
controlled proposal stop may return a typed open obligation. A failed
verification process can never be interpreted as that stop or rescued
by a success line in its log.

## Reuse #566 at the trust boundary

Start from the [strict CLI](https://github.com/vrai-lang/vrai/blob/cd6d7eb87/spock/crates/spock/src/certified_strict.rs)
and [typed contract](https://github.com/vrai-lang/vrai/blob/cd6d7eb87/docs/evidence-contract.md)
on main at `cd6d7eb87`, integrated on this branch at `69f8bd3f5`.
Keep the current v1 readers and strict tests intact.

1. **Freeze the expected request in the CLI.** Reuse `RunIdentity`,
   `RequestInventory` and `RequestKey`. Bind a fresh invocation, entry,
   selection, files and import resolution edges, independently lowered
   program, effective settings, ordered goals, J, family specification,
   witness digest if supplied, policy, strategy, limits, pinned tools,
   templates and assumptions. Retain unresolved keys. Include owner,
   specialization, origin and effective occurrence in the mapping from
   each request to its checked slot. Two sites with the same name need
   distinct entries. Reject duplicate transport of one site.
2. **Check the frontend once per proof subject.** Recompute `ModelCheck`
   on the independently supplied graph. Consume its typed derivation
   in `ModelLower`. Require typing, matching successful loads and
   preservation against `ModelSource` before applying any verdict.
   Check the mapping to the expected inventory, including generated
   checks, assumptions, constraints and deadlock policy. Require
   nonempty fault-free starts even with no named goals. Refuse
   unsupported shapes, including any unhandled strengthening or
   constraint. The pilot accepts only a fragment.
3. **Propose data, then check it independently.** Adapt `FiniteGenerate`,
   `FiniteVerify`, `Induction` and `ParametricGenerator` from the
   [pilot](../../formal/experimental/f0029). Let untrusted tools propose
   trees, traces and proof choices. In a fresh directory the pinned
   verifier constructs the exact theorem from the expected request and
   typed data using audited templates. Accept no user Lean, summary,
   imported model proof or compiled verdict as proof. Require stock
   kernel checking, successful process exit and a transitive axiom audit
   allowing only `propext`, `Classical.choice` and `Quot.sound`. No SMT,
   Mathlib, admits or native decisions. Report the trusted exporter,
   quotation, CLI binding and verifier assumptions explicitly.
4. **Bind the result to the bytes checked.** Send one immutable artifact
   containing the request, exact conclusion and evidence. Compare the
   candidate's receipt with the digest of those bytes. Check that its
   outcome, coverage and any trace match the verified conclusion.
   Only the CLI creates `CheckerVerdict` from its own process. Check
   complete input delivery, tool pins, program equality and the graph
   again after verification. An untrusted record cannot supply this
   verdict. A nondecision cannot carry an accepted receipt.
5. **Extend typed acceptance and aggregation.** Propose v2 of
   `vrai.certification` and `vrai.evidence-report`. Add policy, exact
   scope and domain, typed obligation identifiers, and replay targets
   for generated checks, deadlock and action or predicate faults. V1
   replay requires a resolved named safety key. Never invent a name or
   infer the slot from a count. Decode only a candidate, then reuse
   `evidence::accept` checks and extend them for the new subjects.
   For safety require an exact bijection with all resolved safety keys,
   no unresolved requests and explicit mandatory coverage. For replay
   require the target, origin, bindings and trace digest to match the
   witnessed failure. Extend `VerificationReport::assemble` to require
   one entry per expected item. Keep engine and executable Lean
   observations separate from accepted evidence. Only the new policy
   permits a proof verdict with an intentionally absent engine.

For example, `three_rms` with the bare certification option asks about
three managers. A family request over `RM` asks about every positive N.
Both requests share an entry graph and property name. Switching
those receipts must fail even when both proofs succeed.

## Tests and exit criteria

| Test | Required observation |
|---|---|
| Policy compatibility | Replay the #566 strict gate, including the refused packet. A budget-stopped engine with a complete certificate still exits 15. V1 rejects an engine-free success. V2 proof-only reports no engine. Reject mixed policy, schema, cache, receipt or contradictory evidence. |
| Request identity | Mutate an import edge, shadow a file, swap model, binding, specialization, J, size, strategy or tool after capture. Reject crossed artifacts. Exercise repeated names, missing, duplicate and unresolved keys, generated versus declared slots, mandatory-only safety and an unsupported temporal sibling. |
| Kernel and transport | Corrupt a tree edge across chunks, drop a start, truncate a trace, substitute a proof of a different goal, forge a receipt or append a failure after success output. Reject each at the intended boundary. Test timeout and short write separately from normal cap exhaustion. |
| Finite and replay | Rerun the [M4b suite](../F0029-evidence-producing-elaboration.md#m4b-finite-certification-pilot-for-558), changed inputs and `head_on`. Check false predicates separately from step faults, predicate faults, generated checks and deadlocks. Exercise overlapping error and invariant replay. Test cap 1 on a supported multi-state input. Once admitted, the 2,641-state request store must stop at the default cap. |
| Induction | Recheck M6 multiple starts, checked integer overflow, table bounds and message sets. A noninductive substitution alone leaves preservation open. Check a reachable failure separately. Include a strengthening distinct from the goal and an omitted start. |
| Parametric | Recheck [transaction commit](../F0029-evidence-producing-elaboration.md#m7-safety-pilot-result-and-handoff-517) over all positive N, with N = 1 and the N = 3 anchor. Reject zero and a sampled proof. On the mutant distinguish the open abort obligation from its N = 2 replay. Reject the same last edge on the original. |
| Product and cost | An independent author supplies an unseen distributed protocol and invariants. Require an automatic kernel answer with zero repository edits and zero user Lean. Compare auto with each applicable pinned route. Record wall time, peak RSS, counts, refusals and proof dependencies. Compare ordinary Rust time and memory with certification disabled against the unmodified baseline. |

Commit the [blind protocol](../F0029-evidence-producing-elaboration.md#technical-gates-and-measurements)
before shared driver implementation. Keep this development suite separate
from G2's 42 driver-first attempts and G3's frozen blind ten and fresh
inductive and parametric tests. Count hand-written fallbacks separately.
Use the guarded Lean and single-crate Rust lanes for implementation
checks. Record the reproducer and escalate repeated stalls under the
F0029 stopping rule. No public graduation follows from G1.
