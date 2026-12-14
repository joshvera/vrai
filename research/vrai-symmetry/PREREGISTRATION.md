# keep_protocol, experimental V0 preregistration

This is an independent reconstruction. No original model was recovered.
The proposed registration consists of this document and
[keep_protocol.spock](keep_protocol.spock) in the same commit. The reference
is local origin/main at `7ec8ff3e15a7bc481f47def366422fc67339653e`.
The design inputs are [RFD0007](../../spock/docs/rfds/RFD0007-symmetry-and-views.md)
(“The state kept for a key”, “Invariants”, “The symmetric evaluator”) and
[RFD0004](../../spock/docs/rfds/RFD0004-compiled-engine.md) (“The search”).
The model uses [F0014](../../docs/F0014-effects-and-certificates.md) effects
and declares no symmetry or view of its own. Engine source and implementation
tests were excluded from specification development.

**Status.** All counts below are requirements or predictions. V0 has no pilot
results. Before any experiment, independently review the model, hand tables
and scoring rules, register the accepted commit and file digests, and obtain
authorization for the next slice. Record amendments in a new reviewed
registration before use. No held-out work in V0.

## Observable contract

A run covers one complete batch, either initial discovery or one successor
level with a fixed initial frontier. The only earlier key in focus is present
in Seen. Context parents are supplied, never selected by the batch. There are
two logical workers, two keys K and L, two concrete tags A and B per key,
one total Boolean invariant on candidate states and at most four positions.
A tag identifies a concrete representative within its key. A key alone
cannot identify a state. Parents satisfy the invariant.

| Slot label | Ordered pair | Successor parent | Worker |
|---|---|---|---|
| 3 | (0,0) | P | Left |
| 5 | (0,1) | P | Left |
| 7 | (0,2) | P | Left |
| 9 | (1,0) | Q | Right |

Read pairs lexicographically as (frontier index, yield index), or (unit,
yield within unit) for initial states, which have no parent. Slot labels are
mnemonics. No scalar encoding enters the comparison. The table defines the
ordered concrete edges for each fixture below. P and Q are distinct initial
states in that order. In Seen, Q is the old KB. Other context parents have
keys outside the batch. Delivery permutes inputs to a controlled boundary.
Even yields assigned to one worker can be submitted in reverse. This tests
the protocol and makes no claim about natural scheduler reachability.

1. `begin_level` selects one panel row and its prior snapshot. `discover`
   delivers one pending slot with its fixed worker and concrete discovery.
   Each slot occurs once. A duplicate (including conflicting payloads),
   unknown slot, wrong parent or premature barrier is invalid. Reject it
   before scoring. Equal states at *different* positions are legal.
2. Record the invariant check of the first insertion for each new key as
   provisional. A violation leaves the rest of the level enabled. No old
   key is inserted again. The input log and pending checks may reflect
   arrival order. They are evidence, never the published answer.
3. `finish_level` closes the complete batch. For an independent hand oracle,
   scan the **fixture columns left to right** with earlier keys crossed out.
   Circle the first occurrence of each remaining key and read those rows in
   order. The effect handler instead selects all candidates with no earlier
   same-key competitor from the received set. The results must agree.
4. `inspect` returns the unchanged prior snapshot, exactly those ordered
   rows and zero or one witness. Each row contains the winning position,
   concrete state, parent and its own invariant result. Discard superseded
   results. Require a fresh check when the concrete state changes, even
   when the two truth values coincide. The first circled violation supplies the witness.
   Empty means no violation in this batch. Never expand a failing frontier.
5. For an initial violation the trace is just its concrete initial state.
   For a successor it is the named initial parent followed by the exact
   child at that yield. A witness row encodes this short path. For a real
   report replay every step including action and arguments from the actual
   parent. A different member of the same orbit is insufficient.

### Frozen inventory and hand answers

A suffix + means holds and ! means violates. A dash is an absent input.
Frontier and witness entries refer to the **entire** row at that slot.
All orders of a row must publish the same answer.

| Panel | 3 | 5 | 7 | 9 | Ordered frontier | Witness |
|---|---|---|---|---|---|---|
| Drop | KA+ | - | - | KB! | 3 | none |
| Find | KA! | - | - | KB+ | 3 | 3 |
| BothBad | KA! | - | - | KB! | 3 | 3 |
| BothGood | KA+ | - | - | KB+ | 3 | none |
| Separate | KA+ | - | - | LB! | 3,9 | 9 |
| Seen | KA+ | - | - | LB+ | 9 | none |
| Split | KA+ | LB+ | KB+ | LA+ | 3,5 | none |
| Descent | KA! | KA! | KB! | KB! | 3 | 3 |
| Roots | LB! | KA! | LA! | KB! | 3,5 | 3 |

Roots alone uses initial positions. Seen starts with the prior initial
row (9, KB, no parent, holds). It survives unchanged even though 3 is
smaller within the new level. L remains fresh. Every other prior snapshot
is empty for K and L.

| Case | Arrival 9 then 3 | Arrival 3 then 9 | Required answer in either order |
|---|---|---|---|
| Drop | Q → KB fails provisionally, recheck P → KA passes | P → KA passes, duplicate ignored | (3, KA, P, holds), no witness |
| Find | Q → KB passes provisionally, recheck P → KA fails | P → KA fails, still admit 9 | (3, KA, P, violates), trace P → KA |
| BothBad | Q → KB fails, discard that failure, P → KA fails afresh | P → KA fails, still admit 9 | (3, KA, P, violates), trace P → KA |
| BothGood | Q → KB passes, P → KA checked afresh | P → KA passes first | (3, KA, P, holds), no witness |

**Required candidate key regimes.** Drop and Find are view-only controls.
Project ordinary states (key, tag) onto key and test the tag on targets only.
BothBad and BothGood each require pure symmetry in **both** orders (9,3
and 3,9). Enable a nontrivial atom permutation group with no view. This
applies to every clean and mutated run of these cases. The reference model
itself remains unreduced.

Invariant truth is constant within an orbit. BothBad and BothGood require
distinct concrete states and parents. A legal construction uses two
interchangeable atoms, distinct parent kinds P(x), Q(x), and target K(x).
Retain the same first atom x in each parent class. Let P emit K(x) and Q
emit K(y) for the unique y unequal to x.
Fail on target kind in BothBad. No predicate names an atom. The table
describes the projected boundary. A full search can have other yields.

**Errors.** Errors cut the level under RFD0007. They are never provisional
violations, discarded results or successes. The finite model admits only
total checks. Outside it, require a separate single-fault control with one
new initial state whose invariant reads an absent map key. Expect a terminal
undefined error at that expression with its concrete state, message and
span, no successful publication. Compare to one worker. An error in any
total fixture blocks clean acceptance. Mixed cuts and races between errors
and replacement are excluded. Stop for a reviewed extension if needed.
Also excluded are constraint cuts, slot failures, deadlocks, step properties,
multiple invariants, liveness, budgets, key computation, storage algorithms,
memory ordering and deeper paths. This contract confers no reduction proof.

### Coverage required before scoring

Enumerate permutations of the populated columns in ascending lexicographic
order per row, in table order. Identify a schedule by panel and slot list.
Each has one begin, the listed deliveries, one finish and one inspect. The
six pairs contribute 12 and the other three rows contribute 72 (3 × 24).
Require **84 distinct complete schedules**, 312 deliveries, 134 new-key
insertions, 134 published rows, 70 changed winners relative to first
insertion and 54 schedules with a witness. Count one changed winner per key
whose first insertion differs in position from the published row, including
equal concrete payloads. Of these 70, 64 change concrete state and require
a fresh check. In six Descent orders, 5 arrives first and 3 retains the same
KA. Require the earlier position even there. Intermediate lower positions
count separately as path evidence. Preserve exact schedules and actual path observations.

| Obligation | Required example in delivery order |
|---|---|
| 1. First wins | BothGood 3,9 |
| 2. Lower arrives second | BothGood 9,3 |
| 3. Three decreasing positions | Descent 9,7,3,5 |
| 4. Higher after replacement | Descent 9,3,7,5 |
| 5. Interleaved keys | Split 9,7,5,3 |
| 6. Two workers, distinct representatives | BothBad 9,3 |
| 7. Prior level protected | Seen 3,9 and 9,3 |
| 8. Initial replacement | Roots 9,7,5,3 |
| 9. Successor changes parent | BothGood 9,3 |
| 10. Pending violation removed | Drop 9,3 |
| 11. Replacement violation found | Find and BothBad 9,3 |
| 12. Earliest retained violation | Roots 5,3,7,9 |

Require reachable witnesses for all twelve and all permutations, with all
model invariants enabled. Before relying on them, deliberately break the
reference in separate copies and require specific counterexamples for
missing or extra keys, stale positions, mixed states or parents, mutation
of prior rows, reversed order, missing provisional checks and stale or lost
violations. Compare against the hand answers as well. Unreachable cases,
unchecked properties and harness failures earn no credit.

## V1 decision and evidence

After registration and independent sealing, require exclusive engine-path
access. Use the candidate checkout with a test-only bridge through production
keying, discovery, retention, barrier and invariant evaluation. Use
[F0022](../../docs/F0022-in-process-driving.md) drive with full observations,
no hidden transitions, zero stutters, zero unsupported actions and zero
unexpected refusals. Keep a frozen reference driver outside the mutation boundary.
Record each input and observation through inspection. The bridge may record
the delivered inputs and phase. Read actual outcomes from the candidate.
Never fill them from the fixture, recompute winners in the bridge, insert
synthetic invariant answers or infer rechecks from the final verdict.

For V1 require both orders of all six pairs. Start with BothBad 9,3 and
3,9. For each run preserve the following evidence.

* Record fixture bytes, admitted key regime, parent frontier, earlier entries,
  ordered yields, keys, pair positions, submitting worker and actual arrival
  order. Demonstrate that the intended real paths ran. Distinguish controlled
  delivery from an uncontrolled race.
* For each BothBad and BothGood run, bind the evidence to its fixture,
  candidate binary and delivery order. Record the effective symmetry types
  and group and the absence of a view. For each discovery show that the
  production symmetry key function ran and record its concrete input and
  the key actually used for lookup. Exhibit an allowed permutation mapping
  the entire KA state to the distinct KB state to establish their shared
  orbit. Independently check that both observed keys equal the least
  renaming of that orbit in Spock order. A fixture declaration or matching
  keys alone cannot establish which key function ran.
* Reject the run and award no coverage or detection credit if this evidence
  is missing or the regime is wrong. In particular, projecting (kind, tag)
  onto kind fails BothBad and BothGood even with identical published rows,
  verdicts and traces. Combining symmetry with a view also fails.
* Capture insertion state and predicate evaluation, any lower competing
  discovery, the barrier's stored state and position, the changed winner's
  own evaluation and disposition of the old result where applicable. For
  the four same-key pairs require KB at 9 first and KA at 3 after replacement
  in order 9,3. In order 3,9 show no replacement. Separate must keep both
  rows in order and Seen must add only L. Preserve the actual parent, ordered frontier,
  invariant identity, verdict, witness and independently replayed transitions.
  Compare every field to the hand tables and both published answers to each
  other. A matching verdict or count alone fails this gate.
* For Seen establish the prior row by real initial discovery before the
  successor batch. For Drop and Find use a legal view. If this boundary is
  unavailable, record the missing capability and stop. Do not silently
  substitute a symmetry-breaking fixture.
* Introduce development fault M2 alone on BothBad under pure symmetry.
  Require the same regime and orbit evidence in both orders and a replayable
  drive rejection for an incorrect or missing concrete representative on
  9,3 with the lower position reached. Preserve the first differing field
  and shortest input trace. Require 3,9 to stay clean. A failing mark-only
  test cannot discharge V1.

Stop at feasibility if observation needs a second selection algorithm,
changed synchronization, key comparison, public API, production hot-loop
work or weaker evidence. No release instrumentation. V2 requires independent
acceptance of the V1 evidence.

## Campaign registration

**Hypotheses.** The contract detects at least seven of eight qualifying
held-out faults, every predesignated consequential fault, and at least two
missed by the existing targeted suite. It raises zero false alarms across
the clean panel and adds at most five minutes per warm hosted PR run.

**Independence.** After V0 acceptance and before bridge implementation, an
independent evaluator privately prepares and seals eight cases and ordered
same-category reserves. Publish a digest of the sealed manifest before
development. The evaluator owns locations, patches, activation schedules,
witnesses and classifications. Keep them from authors. Allocate two to
position or replacement, one to initial versus successor handling, two to
key isolation or prior protection, two to invariant or error selection and
one to parent or trace reconstruction. Predesignate at least three that
can give a wrong verdict, lose a counterexample or report an invalid path.
Keep cases inside registered guarantees.

**V2 clean and development panel.** Run the deterministic inventory first.
Then drive fresh instances for seeds 0 through 63 in development and reserve
10000 through 10255 for evaluation, at most 32 inputs per seed, stopping at
terminal inspection. Seeds cannot stand in for coverage. Include the error
control and legal end-to-end models for the registered cases on VM and JIT,
one and four workers each. Compare meaningful reports to one-worker
expectations including verdict, cause, location, unchecked properties, depth,
distinct and generated counts, concrete states, actions, arguments and parent
chain. Ignore only timing and execution metadata. Record the whole barrier
separately from reported counts up to a problem. Fail on a field mismatch
even between two successful exits.

Apply the V1 regime and orbit evidence rules to the development panel.
For M2 and M6 separately, require BothBad under pure symmetry in both
orders. Require the indicated failure on 9,3 and a clean 3,9 control.
A view substitute earns no detection credit.

| Development change, applied alone | Required discrepancy |
|---|---|
| M1 keep first arrival | BothGood 9,3 retains 9 |
| M2 lose a recorded replacement | BothBad 9,3 fails V1 comparison |
| M3 retain an intermediate discovery | Descent 9,7,3,5 misses 3 |
| M4 reopen a prior key | Seen edits or republishes K |
| M5 take the wrong parent | BothBad reports Q or an impossible edge |
| M6 omit winner evaluation | BothBad 9,3 lacks the KA check or loses its violation |

Score evaluator history separately. Require the missing-key error in
`pr55_partial_reads.spock` for all, exists, choose and enabled individually.
Require symmetric refusals in `c2_choose_ties.spock` (constraint),
`c3_choose_ties.spock` (step property) and `c4_choose_ties.spock` (enabled
branches, also verify the plain guard). Each group needs its clean outcome
and detection of an independently verified historical fault or faithful
reintroduction. Preserve both MEET races, including 1,002 distinct states,
depth three and the concrete first-owner successor witness. These are
prospective controls. Current green results alone earn no historical credit.

**V3 scoring.** Before unsealing, freeze and hash the accepted V2 adapter,
model, fixtures, clean reference, report normalizer, scoring code, binaries
and baseline inventory. The comparator is the entire pre-existing
`spock_engine/tests/symmetry.rs` target at the candidate base. Record exact
test names and settings before evaluation. Require the clean panel to pass.
Run each patch alone at the identical revision against each arm separately.
Only the evaluator can qualify a case by proving compilation, path activation
and an independently witnessed observable difference. Use the next sealed
reserve only for demonstrated invalidity. Record every exclusion. A valid
survivor stays in the denominator. Fewer than eight valid cases is incomplete.

Count a detection once per valid fault only for a specific semantic rejection
that replays independently. Crashes, timeouts, build failures and checker
failures earn zero. Incremental credit also requires a completed clean pass
by the baseline on that fault. A repair informed by unsealing ends the
evaluation and requires a new sealed panel for a fresh claim.

**Budget and decisions.** Cap the first campaign at eight aggregate runner
hours on GitHub-hosted Linux, jobs strictly under two hours and at most 14 GB each.
Plan one hour for feasibility, two for clean and development, four for
evaluation and history, one for repeats and timing. Count failures and
replays. Stop before exceeding any cap. Measure incremental wall time with
paired runs of the same change and runner class with and without the clean
contract and fixed regressions, matching cache state. Require each of five
warm deltas ≤5 minutes and one cold delta ≤20 minutes.

Require zero unexplained mismatches, omissions, unsupported actions or
unexpected refusals, all 84 schedules and 12 obligations with path evidence,
6/6 development detections, ≥7/8 held-out, all critical, ≥2 incremental,
4/4 clean historical groups and 4/4 historical detections. Three clean
repetitions must agree on normalized results and deterministic coverage.
Every detection must replay. Archive successes and failures, SHA and digest
manifest, toolchains, runner and cache settings, schedules, actual coverage,
raw and normalized outputs, traces, exclusions, skips, costs and all counts
with denominators. The small panel supports only a pilot decision.

Block on any clean failure pending diagnosis. Park on a critical miss,
unobservable contract, production overhead or exhausted evidence budget.
Consider nightly diagnostics only if correctness and critical coverage hold
and only incremental value or PR cost falls short. Other misses remain
inconclusive. Only a complete pass qualifies for V4 shadow CI and a separate
blocking decision. Keep experimental status until non-vacuity and full
corpus CI evidence meet repository policy. Revalidate on any integration
revision changing discovery, keying, invariant checking or trace recovery.
