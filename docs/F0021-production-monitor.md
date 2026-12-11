# F0021: A production monitor: check properties on a running system's logs

Design note, rev 2. Dec 11, 2026. Pins: vrai main 3921fb5 (spock tree under `spock/`).
Status: proposal; nothing here is built. Facts about existing code cite a path. Rev 1 had an
adversarial review; "Changes from rev 1" lists what it changed.

## Summary

Add a monitor to Spock that reads the structured logs of a running system and reports
violations of **safety properties** online, in the manner of PObserve (P's runtime monitor,
used at AWS: Brooker and Desai, "Systems Correctness Practices at Amazon Web Services", ACM
Queue 22(6), 2024). Unlike `spock trace`, the monitor does not ask whether the log is a
behaviour of the model. It asks only whether the observed run violates a property that the
log determines. That is a weaker check than conformance, and every report says so.

The alarm is backed by three restrictions, each checked when the monitor is compiled:

1. **Logged reads**: a property reads only what the log records.
2. **Adjacency**: a step property is judged only on two lines with no unlogged step between
   them that could write what it reads.
3. **Model-checked monitors**: a hand-written monitor module is checked against the model
   (`spock check` on model × monitor) to show it never fires on a model behaviour.

The engine is a new mode, not a trace session per key. Its fast tier keeps a few scalar words
per key. Conformance stays available as `drift`, a diagnostic that never alarms.

## Scope

In scope: invariants and step properties of the model that pass the checks above, monitor
modules (history, counts, bounded response in events), per-key and order-insensitive
cross-key monitors, batch and tailing input, reports, a parser interface, and the Lean
statements behind a violation.

Out of scope for this note: enforcement (the monitor never blocks the system); liveness
verdicts; bounds in seconds (open question 3); timestamp order for alarms; hosted collection
and completeness attestation (RFD0015); any claim about runs, keys or intervals the monitor
did not see.

## What exists

- **`spock trace`** (RFD0008) decides whether a log is a behaviour of the model. It then
  checks invariants, step properties and the safety parts of linear properties on the
  matching behaviours (`spock/docs/rfds/RFD0008-trace-validation.md`, "What a trace checks").
  Lines may be partial, hidden actions fill unlogged steps, and `--session` checks a line at a
  time.
- **Session cost.** `spock_engine::trace::Session` pushes one event of a one-state counter
  model in about 0.5 µs p50: 0.87–1.80M pushes/s on one M4 Pro core across the Dec 4 runs. With
  a 1,000-term invariant it pushes 89k–234k/s. Those runs were on a loaded machine, used
  pre-typed events, and did no JSON parsing or key lookup
  (`crates/spock_engine/bench/session-push-2026-12-04.json`, `session-drop-2026-12-04.json`).
  An open session holds about 57.5 KiB resident and keeps every event it matched
  (`Progress.events`, `trace.rs`).
- **Values.** Non-scalar values are ids into a hash-consing store whose entries live as long
  as the store (`word.rs`, `store.rs`). Layout slots per key need a finite key type
  (`layout.rs`).
- **Leo's drafts.** RFD0014 defines live `spock trace` over a sequenced JSONL envelope
  (`begin`, `step`, `end`, `gap`; `seq` per run). RFD0015 adds a monitor service whose only
  green answer is "checked evidence" for an attested, complete, fully observed run, checked
  for conformance. Neither is built. "Relation to RFD0014 and RFD0015" lists where this note
  departs from them.
- **F0009** decided against a past-operator monitor inside `spock trace`. Its reasons: a ghost
  field is the monitor, and on a conforming run a property violation is a fact about the
  model.
- **Effect traces** (F0014 §3): a line may list the effect operations its step did,
  `"ops": [{"op": "Storage.save", "on": 1, "args": [..], "res": ..}]`.
- **Lean.** `TypedTLA/Trace.lean` `frontier_sound_and_complete` proves the frontier exact for
  an abstract labelled system with stutter and no hidden closure.
  `Composed/EffectAttemptDriver.lean` `verdict_skips` says the Lean `verdict` doesn't reject
  the lines of a driver that simulates the model (`HSim`/`PSim`), when it answers. Both are
  about conformance, and neither is about the Rust engine.

## What the monitor is for

By RFD0008 and F0009, wherever conformance runs on a model that `spock check` passed, a
violation of a model property on the log is already a divergence. A properties-only monitor
cannot beat conformance on detection there. Its value is elsewhere, and the evaluation must
show it:

1. **Logs that conformance can't judge.** Production does things the model leaves out:
   retries, admin operations, features newer than the model. Logs are filtered and lost.
   RFD0014 turns each of these into `incomplete` or a divergence. A property that reads only
   what is logged can still be judged on such logs.
2. **Cost and scale.** O(1) per event for scalar monitors, with no frontier, over millions of
   keys.
3. **Interface properties** over effect operations, which conformance compares only as part of
   a whole step. In the raft-rs case study no fault was caught "by ops alone" (F0014 §4).

Point 1 is a hypothesis. The evaluation measures the share of production-shaped logs that
conformance calls `incomplete` or diverging on a model gap, and compares the two on those
logs.

## What a verdict means

Fix a vocabulary V: the fields, actions, arguments and operations the log records. A property
P is **V-determined** when its truth on a run depends only on the run's projection onto V,
together with the facts the model fixes about unlogged steps (below). For each key the monitor
reads projected events in sequence order and answers:

| Verdict | Meaning |
|---|---|
| `violated` | The observed lines are a bad prefix of P: every run of the system with this projection violates P (soundness, below). |
| `overdue` | `p leads_to q within_events(k)`: the key logged k events after p without q. This is safety over the key's logged events, not RFD0012's `within(k)`, which counts model steps. |
| `clean` | For the listed sequence intervals, no bad prefix. Nothing about other intervals, later events, or unseen keys. |
| `undetermined: <reason>` | Gap, conflict, malformed line, missing field, null argument, failed partial operation, unknown key, or shed. The interval stops counting toward `clean`. |
| `drift` | Off by default: the key's log is not a behaviour of the model (`spock trace`). Diagnostic only. |

A violation can still come from instrumentation that misreports the system, or that logs
non-atomically, as when a crash falls between an operation and its line. Reports say so.

**Liveness** is never decided: a finite prefix cannot refute it. Liveness properties of the
model are listed `unchecked`, as in RFD0008.

### Admitting model properties

A model invariant is admitted when every field it reads is in V. At a line that omits one of
those fields it is `undetermined` for that line: an omitted field means unobserved (RFD0008),
never unchanged.

A model step property is admitted only if consecutive logged lines of a key are consecutive
states for what it reads. That holds when **no hidden action writes a field the property
reads**, using the write sets of F0002, which is not built yet and is a prerequisite. A
property that fails the rule is refused with the hidden action named.

Without the rule the check is unsound. Take `next.term <= self.term + 1`, with the system
going 1 → 2 → 3 and the middle step hidden. The monitor sees 1 → 3 and reports a violation
that no step made.

There is one exception. A step property that is reflexive and transitive (`next.term >=
self.term`) holds across any number of hidden steps, so it is admitted. In v1 that is a
declared attribute, `#[transitive]`, and `spock check` checks it on the model's reachable
pairs. It is not proved.

### Gaps and resync

A gap ends the current interval. The monitor never judges a pair of lines across a gap.
An invariant re-arms at the next line that carries every field it reads. A step property
re-arms after two contiguous such lines. A monitor module with history state cannot re-arm,
so the key stays `undetermined` until a new epoch begins (below). The claim after a gap is
soundness only: `violated` still means every run with this projection violates P, and
`clean` covers only the intervals it lists.

## Monitor modules

A monitor module is a Spock model marked `monitor`. It observes events and judges properties
the model's own state does not state. Fast-tier monitor state is limited to scalars: `Int`,
`Bool`, enums, `Option` of these, and records of these. Sets, maps and sequences go to a
slower tier (see "Engine and cost").

```spock
// At most one leader per term, judged from every node's "became leader" lines.
struct Leader { leader: Option<Node>, conflict: Bool }
impl Leader {
    action init() -> Leader { Leader { leader: None, conflict: false } }
    action became_leader(self, node: Node) -> Leader {
        match self.leader {
            None => Self { leader: Some(node), ..self },
            Some(l) => Self { conflict: self.conflict || l != node, ..self },
        }
    }
    fn unique(self) -> Bool { !self.conflict }
}
monitor one_leader per term: Int {
    init = Leader::init; events = [Leader::became_leader]; order = commutative;
    invariants = [Leader::unique];
}
```

**Event binding.** An event binds to an action by name. For an effect operation, the binding
comes from the interface: `Storage.save` binds to an action with `save`'s parameter list,
checked at compile time. An event whose arguments don't fit the action's types or arity is
`malformed`, never silently ignored.

**Totality and determinism.** Each event names one action, every argument is bound by the
line, and there is no `any`, `choose` or `require`. Partial operations (lookup, `unwrap`,
division, writes outside a field's type) that fail at run time make the key
`undetermined: partial`. A null argument makes it `undetermined: unknown_arg`. For a line with
several ops, the ops apply in listed order and step properties are judged once per line.

**Keys.** `per term: Int` takes the key from a named argument, or from `on` for an effect
operation. The key may be any value type: keys are hashed, not laid out in slots. A missing
key is `undetermined: no_key`.

**Order.** A per-key monitor needs the key's events in sequence order (see "Ordering").
`order = commutative` declares that the verdict doesn't depend on the order of the key's
events, so the key's events may come from many producers with no shared order. `one_leader`
qualifies because its violation is "two distinct nodes for one term". `spock check` checks
the declaration on the model × monitor product by swapping adjacent events. It is not
proved.

**Epochs.** A restart is not a new monitor run. Per-key state persists across the system's
restarts, and the envelope's `(epoch, seq)` orders them (see "Log format"). Properties such as
"a node's saved term never decreases" and "a load returns the last save" span exactly the
crashes where storage faults live.

**Checked against the model.** Before deployment, `spock check` runs the model in product with
the monitor, with the model's actions emitting the monitor's events (F0014 effect operations,
or named actions). The check passes when:

1. no monitor property fails on any reachable product state, so the monitor raises no false
   alarm on any model behaviour within the checked bounds; and
2. a cover goal per monitor event and per property is reached, so the monitor is not vacuous.

This is how monitors are tested, and it is the evidence behind the "0 false alarms" bar.

**Vacuity in production.** A report lists per-action fire counts. It marks a property whose
events never fired `never_fired`, not `clean`. A lint flags monitor fields that no property
reads.

## Effects as the log vocabulary

Vrai's effect interfaces fix where the system meets its environment, such as `Storage.save` or
`Net.send`. A monitor over an interface's operations is determined by op lines alone, whatever
handler production runs.

The connection to the Lean is narrower than "checks what the theorems assume".
`EffectSubst.obs_subst` and `obs_subst_safety` assume a per-operation simulation `HSim`
between handlers, on good outcomes, for the model's workload. A monitor can't check that
assumption. On observed runs it can refute **trace consequences of the abstract handler**:
for example, that a `load` returns the last `save` for the same node. The monitor must say
what a failed operation means (`res` an error) and what an operation without a line means. In
v1, a line written after a failed operation is matched against the handler's error result.
An operation with no line, when a later line shows that one happened, is a gap.

## Log format and parsing

Use RFD0014's v1 envelope with three additions:

```jsonl
{"v":1,"run":"n1","epoch":"3","seq":"0","kind":"begin","key":"1","state":{"term":4}}
{"v":1,"run":"n1","epoch":"3","seq":"1","kind":"step","key":"1","event":{"action":"campaign","ops":[{"op":"Storage.save","on":1,"args":[5,1,0,[]]}],"state":{"term":5}}}
```

- `key` scopes `seq`: the slot identity is `(run, key, epoch, seq)`, which changes RFD0015's
  `(run key, seq)`. Without `key`, a run has one key, which is RFD0014's stream.
- `epoch` increases at each restart of the producer. `begin` opens an epoch and does not reset
  per-key monitor state.
- `event` is an RFD0008 line, `ops` included.

**Deduplication.** Sequences are contiguous per `(key, epoch)`, so the monitor keeps a
high-water mark per key. A record at or below it is a duplicate. If its slot is still in the
replay window, it is compared byte for byte, and a difference is a conflict. Otherwise it is
counted as `unverifiable_duplicate` and not applied. That handles at-least-once delivery
without an unbounded slot ledger. It does not detect a conflicting retransmission older than
the window, and reports must say so.

**Parser SDK.** A Rust trait, the shape of PObserve's `Parser`:

```rust
pub trait Parser {
    /// One input record to zero or more envelope frames.
    fn parse(&mut self, record: &[u8]) -> Parsed;
}
pub enum Parsed { Frames(Vec<Frame>), Unrelated, Malformed(String) }
```

A malformed record is counted and makes its key `undetermined`. It is not skipped, as
PObserve's example parser and `spock_trace`'s JSON adapter skip it. A declarative JSON mapping
(event name to action, JSON path to field) covers the common case without Rust.

### Ordering

1. **Per-key sequence** (recommended). Order within a key comes from `(epoch, seq)`, assigned
   where the system commits the step.
2. **Commutative cross-producer keys** (recommended for cross-node properties). Needs no
   order; see "Order" under monitor modules.
3. **Timestamp merge**, PObserve's sequencer. Clock skew can invent or hide a violation, so a
   verdict under it is labelled `under_timestamp_order` and is not an alarm.
4. **Happens-before from ids** (RFD0008 slice 3). Exponential in concurrency. Offline only.

## Sampling and shedding

Sample keys, never events: keep key k when `hash(salt, k) mod N < M`. Dropping events inside a
key is a gap. Every report gives the denominator: keys seen, keys monitored, and keys
`undetermined` by reason. When the monitor falls behind, it sheds whole keys
(`undetermined: shed`) and never slows the system, because it reads logs out of process.
Shedding under load correlates with the incidents that matter, so the report gives the shed
rate over time, and a deployment that sheds is under-provisioned, not sampling.

## Engine and cost

Rust performance is a hard requirement. The monitor is a new engine mode:

- **One compiled program** for a monitor set, on the existing Cranelift backend (`vm/native.rs`).
  Monitor programs are small, so the compile time of large models (95–125 s at the optimized
  tier for raft-rs) doesn't apply. It is measured anyway.
- **Fast tier.** Scalar per-key state packed into words, in a hash map keyed by the key's
  hash, with a fallback on collision. Per key that is the state, the high-water mark
  `(epoch, seq)`, verdict bits, and a ring of the last R events' source offsets (file id and
  byte offset, 12 bytes each), not copies of the frames. That comes to about 64 B plus 12R B
  per key: 1.3 KB at R = 100, or 1.3 GB per million keys.
- **Interned tier.** Monitors with sets, maps or sequences use a store whose values can be
  reclaimed per key: a per-key arena, freed when the key is evicted. This is not the current
  store, and it is outside the step 1 estimate.
- **Eviction.** A key idle past a TTL is checkpointed to disk and evicted. Its interval ends
  `idle`, which is not a gap.

Targets, measured end to end with parsing included on the raft-rs logs: at least 500k events/s
per core for fast-tier monitors with one property, throughput linear in cores when keys hash
to threads, and memory within 10% of the per-key formula. Results are reported against the
targets whatever they are.

**Operations.** The monitor checkpoints per-key state every N events and on shutdown, and
restarts from the checkpoint and the log offset. A new monitor version starts every key at a
fresh epoch, with no state carried across, and reports its start. Backfill is batch mode over
retained logs.

## Reports

A violation is reported once per `(key, property)` and then counted:

```json
{"verdict":"violated","property":"one_leader.unique","key":"7","run":"n2","epoch":"3",
 "seq":"41","source":"n2.log:18233","before":{"leader":1,"conflict":false},"event":"became_leader(2)",
 "replay":["n1.log:9921","n2.log:18233"],"weaker_than":"conformance",
 "monitor_checked":"model x monitor, spock <commit>, bounds <model>"}
```

The report carries a reproducer: the key's frames, cut from the source offsets as a trace
file. `spock monitor` replays it offline to the same verdict, and `spock trace` can check it
for conformance, to triage between a system bug, a model gap and an instrumentation bug. Batch
mode exits 12 or 13 on a violation, as `spock trace` does, and nonzero past an `undetermined`
threshold. Notifications that leave the operator's store carry property, key, seq and source
only, with no state or arguments, following RFD0015's redaction rule. A later conflicting
record for an accepted slot retracts the verdict.

## Relation to RFD0014 and RFD0015

| Leo's rule | Here | Why |
|---|---|---|
| Conformance is the check; only attested, complete, fully observed runs go green (RFD0015) | Properties only; `clean` is per interval and never called conformance | Production logs rarely meet the profile |
| No attaching mid-run (RFD0014) | Re-arm after gaps for state-only properties | Re-arming is sound for those; history monitors don't re-arm |
| Slot identity `(run, seq)`, slot ledger for dedup | `(run, key, epoch, seq)`, high-water mark plus window | Many producers per run, bounded memory |
| No past, time or latency properties (RFD0015) | History in monitor modules; `within_events(k)` | Safety in events; seconds deferred |
| No authoritative violation before seal (RFD0015) | Alarm on the prefix | A bad prefix refutes safety without seal |
| Redact state and args from notices | Kept for notices; full reports stay in the operator's store | Same |

The envelope, the "never green from silence" rule, the denominators, and retraction on
conflict are kept as Leo wrote them.

## What the Lean can back

The existing theorems back `drift` only: `verdict_skips` applies when the Lean `verdict`
answers, for a simulating driver; it is not a statement about the Rust engine or about
production. The alarm needs `formal/Monitor`:

1. **Stream automaton.** Sequence, epoch, dedup and gap handling, so that the engine judges
   only contiguous lines of a key (RFD0014's "Validation plan").
2. **Admission implies V-determination.** Invariants over logged fields. Step properties with
   no hidden writer of their reads. `#[transitive]` step properties over hidden steps.
3. **Soundness.** For an admitted P, `violated` on a key implies every run of a system whose
   unlogged steps are model hidden steps, with this projection, has a bad prefix of P.
4. **Completeness on full intervals.** Inside a `clean` interval with every read field logged,
   a bad prefix is reported at its first event.
5. **Model × monitor.** A passing product check implies the monitor doesn't fire on any model
   behaviour within the bounds checked, which links item 3's alarms to model gaps or system
   bugs.

A CI job then compares Rust monitor verdicts with a Lean evaluator's, verdict by verdict, on
random monitors and logs.

## Alternatives

- **Adopt RFD0015 as written.** Right for attested single-producer runs. On ordinary telemetry
  it answers `unknown` almost everywhere.
- **Online `spock trace` as the alarm.** Model gaps become alarms, and frontier cost is
  unbounded. It is kept as `drift`.
- **P and PObserve.** Needs P specs beside the model, and loses the model × monitor check, the
  Lean and the effect vocabulary.
- **Existential verdicts over partial logs** ("some completion violates"). A hint, not a
  finding.

## Plan

1. `spock monitor`, fast tier: monitor modules, the admission checks (including F0002's write
   sets, the subset that the admission check needs), per-key engine, epochs, dedup, batch and
   tailing input, reports. About 2 weeks; rev 1's 1 week left out admission and epochs.
2. Model × monitor product check with cover goals, and the commutativity and transitivity
   checks. About 1 week.
3. Parser SDK and JSON mapping. About 1 week.
4. `formal/Monitor` items 1–5 and the CI verdict diff. About 1 week.
5. Evaluation on raft-rs, pre-registered before the run:
   - monitors from the `Storage` interface and the Raft safety properties (one leader per
     term, log matching on committed prefixes);
   - logs from a test cluster under load with restarts, not Spock walks;
   - the 22 seeded storage faults (F0014 §4).

   Report per fault, for the monitor and for conformance: detection, the share of logs
   conformance calls `incomplete` or diverging, and which of conformance's 10 misses the
   monitors catch. Also report false alarms on clean runs (bar: 0), and throughput and memory
   against the targets.

The interned tier, seconds bounds and timestamp-ordered diagnostics come after the evaluation.

## Open questions

1. Is keeping RFD0014's envelope with `key` and `epoch` right, or should the monitor own its
   format?
2. Do commutative monitors cover the cross-node properties wanted first, or is per-producer
   ordering also needed?
3. For `within(T)` in seconds: the log's clock with per-key watermarks, or defer?
4. Does `drift` ship with step 1?

## Changes from rev 1

- **Step properties**: rev 1 admitted them on read sets alone, which is unsound under hidden
  steps. They now need no hidden writer, or must be declared transitive.
- **Resync**: re-arming is now soundness-only, and `clean` is per interval.
- **Per-key state**: limited to scalars on the fast tier. The interned tier is separate, and
  rev 1's set-valued example is gone.
- **New**: restarts as epochs, commutative cross-key monitors, the model × monitor check, and
  vacuity reporting.
- **Leo's drafts**: departures from RFD0014 and RFD0015 are tabled.
- **Value and numbers**: the claimed value is restated as a hypothesis to measure. Numbers
  now give ranges and end-to-end targets. The effects claim is narrowed, the Lean items are
  restated, and operations are added.
