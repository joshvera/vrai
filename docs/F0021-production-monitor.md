# F0021: A production monitor: check properties on a running system's logs

Design note, rev 3. Dec 11, 2026. Pins: vrai main 3921fb5 (spock tree under `spock/`).
Status: proposal; nothing here is built. Facts about existing code cite a path. Revs 1 and 2
had adversarial reviews; "Changes" at the end lists what they changed.

## Summary

Add a monitor to Spock that reads the structured logs of a running system and reports
violations of **safety properties** online, in the manner of PObserve (P's runtime monitor,
used at AWS: Brooker and Desai, "Systems Correctness Practices at Amazon Web Services", ACM
Queue 22(6), 2024). Unlike `spock trace`, the monitor does not ask whether the log is a
behaviour of the model. It asks only whether the observed run violates a property that the
log determines. That is a weaker check than conformance, and every report says so.

The monitor reads Leo's RFD0014 stream unchanged. It finds its own keys in event arguments,
and it offers two kinds of monitor:

- An **ordered** monitor takes each key's events from one producer, in that producer's
  sequence order. It may keep history.
- A **lattice** monitor merges events from any producers in any order. Its state only grows,
  and once bad it stays bad, so duplicates and reordering cannot change its verdict.

Every alarm rests on admission rules checked when the monitor is compiled, and on a check of
each monitor against the model. Conformance is not part of the monitor.

## Scope

In scope:
- invariants and step properties of the model that pass admission;
- ordered and lattice monitor modules;
- deadlines in one producer's own clock;
- batch and tailing input;
- reports, a parser interface, and the Lean statements behind a violation.

Out of scope:
- enforcement: the monitor never blocks the system;
- liveness verdicts;
- time bounds across producers;
- order inferred from timestamps;
- online conformance (RFD0014 `--live` covers it);
- hosted collection and completeness attestation (RFD0015);
- any claim about runs, keys or intervals the monitor did not see.

## What exists

- **`spock trace`** (RFD0008) decides whether a log is a behaviour of the model. It then
  checks invariants, step properties and the safety parts of linear properties on the
  matching behaviours (`spock/docs/rfds/RFD0008-trace-validation.md`, "What a trace checks").
  Lines may be partial, hidden actions fill unlogged steps, and `--session` checks a line at a
  time.
- **Session cost.** `spock_engine::trace::Session` pushes one event of a one-state counter in
  about 0.5 µs p50, 0.87–1.92M pushes/s on one M4 Pro core across the Dec 4 runs. With a
  1,000-term invariant it pushes 89k–234k/s. The runs were on a loaded machine, with
  pre-typed events and no parsing (`crates/spock_engine/bench/session-push-2026-12-04.json`,
  `session-drop-2026-12-04.json`). An open session holds about 57.5 KiB resident and keeps
  every event it matched (`trace.rs`, `Progress.events`).
- **Values.** Non-scalar values are ids into a hash-consing store whose entries live as long
  as the store (`word.rs`, `store.rs`). Layout slots per key need a finite key type
  (`layout.rs`).
- **Leo's drafts.**
  - RFD0014 is live `spock trace` over a JSONL envelope (`begin`, `step`, `end`, `gap`). `seq`
    is per run, and one producer owns a run's order.
  - RFD0015 is a monitor service whose only green answer is "checked evidence" for an attested,
    complete, fully observed run, checked for conformance.
  - Neither is built. "Relation to RFD0014 and RFD0015" lists the departures.
- **F0009** decided against a past-operator monitor inside `spock trace`. On a conforming run,
  a property violation is a fact about the model.
- **F0002** (write sets per action) is a draft and not built. Admission needs part of it.
- **Effect traces** (F0014 §3): a line may list the effect operations of its step,
  `"ops": [{"op": "Storage.save", "on": 1, "args": [..], "res": ..}]`.
- **Lean.** Both existing results are about conformance, not about the Rust engine:
  - `TypedTLA/Trace.lean`, `frontier_sound_and_complete`: the frontier is exact for an
    abstract labelled system.
  - `Composed/EffectAttemptDriver.lean`, `verdict_skips`: the Lean `verdict`, when it answers,
    does not reject the lines of a driver that simulates the model.

## What the monitor is for

Wherever conformance runs on a model that `spock check` passed, a violation of a model
property on the log is already a divergence (RFD0008, F0009). So on those logs a
properties-only monitor can only tie conformance on detection. Its value has to be shown
elsewhere:

1. **Logs that conformance can't judge.** Production does things the model leaves out. Logs
   are filtered, lost and split across producers. RFD0014 turns these into `incomplete` or a
   divergence.
2. **Properties across producers.** Lattice monitors judge agreement across nodes ("one
   leader per term") with no shared order. Conformance needs RFD0008 slice 3's search for
   that.
3. **Cost and scale.** O(1) per event for scalar monitors, over millions of keys.
4. **Interface properties** over effect operations. In the raft-rs case study, conformance
   caught no fault "by ops alone" (F0014 §4).

The evaluation measures items 1–4. They are hypotheses until it runs.

## Input

The wire format is RFD0014's v1 envelope, unchanged: `(run, seq)` is the slot, and one
producer owns a run's order. The monitor asks for four **optional fields on `begin`**, to be
proposed to Leo as an addition:

```jsonl
{"v":1,"run":"n1-7f3a","seq":"0","kind":"begin","producer":"n1","scope":"cluster-a","incarnation":"4","prev_last":"812","state":{"term":4}}
{"v":1,"run":"n1-7f3a","seq":"1","kind":"step","event":{"action":"campaign","ops":[{"op":"Storage.save","on":1,"args":[5,1,0,[]]}],"state":{"term":5}}}
```

| Field | Meaning |
|---|---|
| `producer` | Stable identity across restarts. |
| `scope` | Which system, such as a cluster or test run. Monitor state is keyed by `(scope, monitor, key)`, so two clusters that both have term 7 don't collide. |
| `incarnation` | Increases at each restart of the producer. |
| `prev_last` | The last `seq` of the previous incarnation that the producer knows it emitted, read from durable storage at start. |

**Continuity across a restart.** Suppose the monitor received incarnation i − 1 of a producer
contiguously up to seq s, and `begin` of incarnation i says `prev_last = s`. Then the restart
is continuous, and ordered monitors carry their state across it. Otherwise the restart is a
gap: a lost tail before the crash is detected, not judged across. An incarnation at or below
the last one seen is `undetermined: incarnation_reuse`.

Without these fields each run is its own producer and every restart is a gap.

**Contiguity** is tracked per run, with a high-water mark per run. Within a run:
- a record at or below the mark whose slot is still in the replay window is compared byte for
  byte, and a difference is a conflict;
- an older duplicate ends the run's interval (RFD0014: "a duplicate too old to verify cannot be
  accepted as equal");
- reordering is the adapter's job, with a bounded buffer that emits `gap` on timeout
  (RFD0014).

**Keys** are found by the monitor, from a named event argument or an operation's `on`. One
event can feed several monitors keyed differently (per term, per node). A missing key is
`undetermined: no_key`.

**Parser SDK.** A Rust trait, the shape of PObserve's `Parser`:

```rust
pub trait Parser {
    /// One input record to zero or more envelope frames.
    fn parse(&mut self, record: &[u8]) -> Parsed;
}
pub enum Parsed { Frames(Vec<Frame>), Unrelated, Malformed(String) }
```

A malformed record is counted and ends its run's interval. It is never skipped. A declarative
JSON mapping (event name to action, JSON path to field) covers the common case without Rust.
The parser is tested on golden logs, since the model check below does not cover it.

## What a verdict means

Fix a vocabulary V: the fields, actions, arguments and operations the log records. For each
`(scope, monitor, key)` the monitor answers:

| Verdict | Meaning |
|---|---|
| `violated` | The observed lines are a bad prefix of P: every run of the system with this projection violates P, under the assumption printed in the report (below). |
| `overdue` | A deadline passed in one producer's own clock (see "Deadlines"). |
| `clean` | For the listed intervals, no bad prefix. Nothing about other intervals, later events, unseen keys or other scopes. |
| `undetermined: <reason>` | Gap, conflict, malformed line, missing field, null argument, failed partial operation, no key, incarnation reuse, second producer, or shed. |
| `never_fired` | No event the monitor listens for arrived. Never reported as `clean`. |

A violation can still come from instrumentation that misreports the system, or that logs
non-atomically. Reports say so.

**Liveness** is never decided. Liveness properties of the model are listed `unchecked`, as in
RFD0008.

### Admitting model properties

These rules apply to properties taken from the model, judged per producer run.

**Invariants.** An invariant is admitted when every field it reads is logged. At a line that
omits such a field, it is `undetermined` for that line.

**Step properties.** A step property P is admitted when one of these holds:

1. **Same-producer writers.** Every action that may write a path P reads is logged by the same
   producer under the same key. Consecutive lines of the key are then consecutive states for
   what P reads. This needs F0002's write sets at path grain (`[Field, Index(key)]`). At field
   grain, P is refused whenever an action of another producer writes any part of the field.
2. **Proved preorder.** P is reflexive and transitive, proved by SMT over the types with
   `spock prove`'s solver, not checked on reachable pairs. A preorder holds across any number
   of steps by anyone, so it may be judged across gaps too. In that case the verdict reads
   "some step in the interval violated".

Otherwise P is refused, with the writer that breaks rule 1 named. A pair of lines that
touches a line omitting a field P reads is `undetermined`.

Rule 1 is model-relative. It trusts the model's write sets to say which steps can touch the
fields, and production may have steps the model doesn't. So a violation under rule 1 prints
the assumption "every unlogged step is a model step". Rule 2 assumes nothing about unlogged
steps.

## Monitor modules

A monitor module is a Spock model marked `monitor`. Fast-tier state is scalars only: `Int`,
`Bool`, enums, `Option` of these, and records of these. Every module is **total and
deterministic**:
- each event names one action, and every argument is bound by the line;
- there is no `any`, `choose` or `require`;
- arguments that don't fit the action's types or arity are `malformed`;
- a failed partial operation makes the key `undetermined: partial`, and a null argument makes
  it `undetermined: unknown_arg`;
- several ops on one line apply in listed order, with properties judged once per line;
- for an effect operation, the binding comes from the interface's signature.

### Ordered monitors

`order = producer`: a key's events must come from one producer. An event for the key from a
second producer is `undetermined: second_producer`. Ordered monitors may keep history, such as
"a node's saved term never decreases" or "a load returns the last save".

A gap in the producer ends the interval of every key it feeds, and history is then unknown. A
monitor may declare **reset events**: actions whose post-state does not read `self`, checked
syntactically. The key re-arms at a reset event. A history monitor with no reset event stays
`undetermined` after a gap until its key is evicted.

### Lattice monitors

`order = lattice`: events for a key may come from any producers in any order. The state must
form a join-semilattice with an absorbing bad set:
- **commutative**: order doesn't matter;
- **idempotent**: duplicates do nothing;
- **monotone**: once bad, always bad.

Then reordering and duplicates can't change the verdict, and a lost event can only hide a
violation, never invent one. So gaps don't end lattice intervals, but `clean` on a lattice key
says nothing about lost events. A counting monitor is not a lattice; it is refused.

```spock
// One leader per term: keep the least and greatest node that claimed the term.
struct Claims { lo: Option<Node>, hi: Option<Node> }
impl Claims {
    action init() -> Claims { Claims { lo: None, hi: None } }
    action became_leader(self, term: Int, node: Node) -> Claims {
        Claims { lo: Some(min_opt(self.lo, node)), hi: Some(max_opt(self.hi, node)) }
    }
    fn unique(self) -> Bool { self.lo == self.hi }
}
monitor one_leader per term {
    init = Claims::init; events = [Claims::became_leader]; order = lattice;
    invariants = [Claims::unique];
}
```

The lattice laws are checked on the **monitor alone**, over free event arguments in small
domains: state equality for commutativity and idempotence (the min/max state is canonical),
and preservation of violation for monotonicity. That is a bounded check. Checking the laws on
the product with the model would be vacuous, because a correct model never claims two leaders
in a term. A Lean proof of the laws for a module is a later step.

The cross-node Raft properties that fit as lattice monitors with scalar state:
- one leader per term (key: term);
- state machine safety (key: index; agreement on the applied command hash);
- committed entries agree (key: index; agreement on term and hash);
- the first half of log matching (key: index and term; agreement on hash).

The prefix half of log matching fits only if each append logs a hash of its prefix. Leader
completeness, "commit implies a quorum persisted" and linearizability do not fit. They need
happens-before across producers (RFD0008 slice 3), which stays offline.

### Checked against the model

Each model action that should produce monitor events declares them:

```spock
emits = [State::become_leader => one_leader.became_leader(term: self.term[n], node: n)]
```

Emits are for the product check only, and are allowed on hidden actions (crash, restart),
which write no log lines. `spock check` runs the model in product with the monitor, and passes
when:

1. no monitor property fails on any reachable product state: no false alarm on any model
   behaviour within the bounds;
2. a cover goal is reached for each monitor event, each property, and, for ordered monitors
   with history, an event pair that spans a restart. So the monitor is not vacuous.

The product's keys range over the model's finite constants. The production mapping is
separate from `emits` and is covered by the parser's golden logs, not by this check.

**Vacuity in production.** Reports list per-action fire counts and `never_fired` properties.
A lint flags monitor fields that no property reads.

## Effects as the log vocabulary

Vrai's effect interfaces fix where the system meets its environment, such as `Storage.save`.
A monitor over an interface's operations is determined by op lines alone, whatever handler
production runs.

`EffectSubst.obs_subst` and `obs_subst_safety` assume a per-operation simulation `HSim`
between handlers, on good outcomes. A monitor cannot check that assumption. On observed runs
it can refute trace consequences of the abstract handler, such as a `load` that doesn't
return the last `save`.

A line written after a failed operation is matched against the handler's error result.

A crash between an operation and its line is the hard case. `prev_last` counts lines the
producer emitted, so a `save` that happened without a line looks continuous, and "a load
returns the last save" then fires falsely after the restart. An ordered monitor whose
history spans restarts therefore declares `crash = log_ahead`. That is a promise, made by the
instrumentation, that each operation's line is durably written before the operation runs. A
monitor without that promise treats every restart as a gap for its keys, so the property is
judged only within one incarnation. Checking the promise is out of scope; the report names it
as an assumption.

## Deadlines

A deadline is judged only in one producer's own clock. The timestamp is an event argument,
and the deadline is a field in an ordered monitor:

- `overdue` fires when a later contiguous frame from the same producer carries `ts ≥
  t_p + T`.
- Delivery lag delays the verdict but cannot falsify it, and silence stays `undetermined`.
- Such verdicts are labelled `single_clock`, and the producer must use a monotonic source.

The monitor's own clock only measures delivery lag. That is a staleness metric, never a
verdict. Deadlines across producers need a measured skew bound and are deferred. A bound
counted in events is the same pattern, with an event counter in place of a timestamp.
Neither is called `within`, which in RFD0012 counts model steps.

## Sampling and shedding

Sample producers or scopes for ordered monitors, and keys for lattice monitors. Never sample
events within a run: a dropped event is a gap. Every report gives the denominator: producers
and keys seen, monitored, and `undetermined` by reason. When the monitor falls behind, it
sheds whole runs, never events, and never slows the system. Shedding correlates with load, so
reports give the shed rate over time.

## Engine and cost

Rust performance is a hard requirement. The monitor is a new engine mode, not a `Session` per
key:

- **One compiled program** for a monitor set, on the existing Cranelift backend
  (`vm/native.rs`).
- **Fast tier**: scalar state packed into words, in a hash map keyed by `(scope, monitor,
  key)`. Each entry holds the key bytes, verdict bits, and the producer of an ordered key.
- **Per run**: the high-water mark, incarnation, and a ring of the last R events' source
  offsets (12 bytes each).
- **Per ordered key**: a state snapshot at the ring's start, so a report replays history older
  than R.

Per ordered key that is about state + key + 16 B + snapshot, times the map's load factor
(about 1.3). Per run it is 32 B + 12R B. The formula is checked against measured memory.

**Interned tier**: monitors with sets, maps or sequences need a store reclaimable per key.
That is not the current store and comes after the evaluation.

**Eviction**: a key idle past a TTL is checkpointed and evicted.

**Operations**:
- state is checkpointed every N events and on shutdown, and restarts from the checkpoint and
  the log offsets;
- a new monitor version starts fresh and reports its start;
- backfill is batch mode over retained logs;
- each scope has budgets for bytes, runs and keys, as RFD0014 asks.

Targets, measured end to end with parsing, on the raft-rs logs:
- at least 500k events/s per core for fast-tier monitors with one property;
- throughput linear in cores when runs hash to threads;
- memory within 10% of the formula.

Results are reported against the targets, whatever they are.

## Reports

A violation is reported once per `(scope, monitor, key, property)` and then counted:

```json
{"verdict":"violated","property":"one_leader.unique","scope":"cluster-a","key":"7",
 "events":[{"run":"n1-7f3a","seq":"41","source":"n1.log:9921"},
           {"run":"n2-c01d","seq":"18","source":"n2.log:18233"}],
 "before":{"lo":1,"hi":1},"assumes":"lattice laws checked to bound 4",
 "weaker_than":"conformance","monitor_checked":"spock <commit>, model <name>"}
```

The report carries two reproducers:
- the monitor replay, a snapshot plus the ring, which `spock monitor` replays offline to the
  same verdict;
- each contributing producer's run cut from its `begin`, which `spock trace` can check for
  conformance, to triage between a system bug, a model gap and an instrumentation bug.

In batch mode the CLI exits 12 or 13 on a violation, as `spock trace` does, and nonzero past
an `undetermined` threshold. Notifications that leave the operator's store carry property,
scope, key and sources only, following RFD0015. A conflicting record for an accepted slot
retracts the verdict while the slot is in the window. After that it is counted, and it ends
the run's interval.

## Relation to RFD0014 and RFD0015

| Leo's rule | Here |
|---|---|
| The unit is a finite run rooted at the model's initial state (RFD0015) | The unit is `(scope, monitor, key)`, fed by many runs. Runs keep RFD0014's identity and order. |
| Conformance is the check; green only for attested, complete, fully observed, sealed runs (RFD0015) | Properties only. `clean` is per interval and never called conformance. `end` and seal are not used. |
| No attaching mid-run (RFD0014) | Ordered keys re-arm at declared reset events; lattice keys never stop. |
| No cross-run or cross-service ordering inference (RFD0015) | None inferred. Lattice monitors need no order, and continuity across restarts comes from the producer's own `prev_last`. |
| No hidden closure in the evidence profile (RFD0015) | Admission rule 1 trusts model write sets, and the report prints that assumption. |
| No time properties; bounded checks are "not a count of delivered log records" (RFD0015) | Deadlines in one producer's clock, and event-count bounds, both labelled. This departs from RFD0015. |
| No authoritative violation before seal (RFD0015) | A bad prefix alarms at once. |
| Duplicates too old to verify are not accepted (RFD0014) | Same, and they end the run's interval. |

Kept as Leo wrote them: the wire envelope, "never green from silence", denominators, and
redaction.

## What the Lean can back

The existing theorems are about conformance and back none of the alarms. The alarm needs
`formal/Monitor`:

1. **Stream automaton.** Sequence, duplicates, incarnations and `prev_last`: only contiguous
   lines of a run are judged as adjacent.
2. **Admission.** Rule 1 implies consecutive lines are consecutive states for P's reads,
   assuming unlogged steps are model steps. Rule 2 implies P holds across any steps.
3. **Soundness.** For admitted P, `violated` implies every run with this projection has a bad
   prefix of P, under the stated assumption.
4. **Lattice.** For a join-semilattice with an absorbing bad set, the verdict is invariant
   under permutation and duplication, and monotone under loss.
5. **Product.** A passing product check implies no alarm on model behaviours within the
   bounds.

A CI job then compares Rust monitor verdicts with a Lean evaluator's, verdict by verdict, on
random monitors and logs.

## Alternatives

- **Adopt RFD0015 as written.** Right for attested single-producer runs. On ordinary
  telemetry it answers `unknown` almost everywhere, and it cannot judge across producers.
- **Online conformance as the alarm.** Model gaps become alarms, and frontier cost is
  unbounded.
- **A key-scoped `seq` on the wire** (rev 2). Breaks RFD0014's slot identity, cannot serve two
  monitors that key one event differently, and ties producers to the monitor set.
- **Timestamp merge** (PObserve's sequencer). Clock skew can invent or hide a violation.
- **P and PObserve.** Needs P specs beside the model, and loses the product check, the Lean and
  the effect vocabulary.

## Plan

1. **F0002 write sets** at path grain, for admission, with its first consumer here. About 1
   week.
2. **`spock monitor`**, fast tier: ordered and lattice modules, admission, the stream
   automaton with incarnations, keys, batch and tailing input, and reports. About 2 weeks.
3. **Product check** with `emits` and cover goals, and the lattice-law check. About 1 week.
4. **Parser SDK**, JSON mapping and golden logs. About 1 week.
5. **`formal/Monitor`** items 1–5 and the CI verdict diff. About 1 week.
6. **Evaluation on raft-rs**, pre-registered before the run:
   - monitors from the `Storage` interface and the four lattice properties above;
   - logs from a test cluster under load with restarts and partitions, not Spock walks;
   - the 22 seeded storage faults (F0014 §4), plus seeded cross-node faults: a double vote, a
     commit without a quorum, and an overwrite of a committed entry.

   Report for the monitor and for batch `spock trace` on each producer's run: detection per
   fault, the share of runs conformance calls `incomplete` or divergent, false alarms on clean
   runs (bar: 0), how many model step properties admission accepts, and throughput and memory
   against the targets.

## Open questions

1. Will Leo take the optional `begin` fields (`producer`, `scope`, `incarnation`,
   `prev_last`)? If not, the monitor treats every restart as a gap.
2. If a producer-wide gap leaves most history keys undetermined in the evaluation, should runs
   carry an optional per-key counter beside `seq`?

## Changes

- **Rev 2** (after the rev 1 review):
  - unsound step properties fixed;
  - re-arm after a gap made sound;
  - scalar fast tier;
  - epochs, commutative monitors and the model × monitor check;
  - vacuity reporting;
  - the RFD0014/0015 relation table;
  - value restated as hypotheses.
- **Rev 3** (after the rev 2 review and an analysis of its open questions):
  - RFD0014's wire format is kept, with `seq` per run and keys found by the monitor. Rev 2's
    key-scoped `seq` broke dedup across producers.
  - Restarts carry `prev_last`, so a lost tail becomes a gap.
  - History across restarts needs a declared `crash = log_ahead` promise; otherwise a restart is a gap for that monitor's keys.
  - `scope` added.
  - Admission rule 1 requires same-producer writers at path grain.
  - The transitive escape is proved by SMT, not checked on reachable pairs.
  - Commutative monitors became lattice monitors, checked on the monitor alone.
  - `emits` clauses define the product.
  - Reset events.
  - The memory formula and reproducers are corrected.
  - Deadlines only in one producer's clock.
  - Drift removed; online conformance stays RFD0014's.
  - Cross-node seeded faults added to the evaluation.
  - The Leo table is corrected.
