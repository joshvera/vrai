# Counterexample replay in Lean

Status: design only, nothing implemented. Written against `5a7939af`. Extends F0019's typed source semantics and F0018's verified Pipeline.

**Decision.** Feed the existing Rust counterexample to a proved Lean checker against the full translated source model. Establish the specific reported failure. Keep capture, decoding and checking entirely outside Rust search. Require no engine or report change.

Replay produces one of three outcomes.

| Outcome | Meaning |
|---|---|
| `replayed` | Lean accepted the supplied witness for the identified claim. |
| `refused` | Unsupported claim, configuration, shape or encoding. A coverage gap. |
| `rejected` | A binding, decoding or semantic obligation failed within the supported contract. |

A rejected genuine engine witness is a disagreement requiring investigation. Preserve that distinction throughout CI and reporting.

**Who this is for.** A model's author gains little from replay directly. The engine already gives them a concrete trace to read, and a bogus one would cost debugging time but rarely go unnoticed. The failure that hurts an author is a false "holds", which replay does not address. Replay serves three other readers. Vrai's own claims gain a smaller trusted base for every "violated" answer. CI gains a standing, proof-backed differential between the Rust engine and the Lean semantics. Reviewers and tools that consume traces (test generation, an agent loop) gain a witness that is a genuine behavior of the source model. Hence replay status is provenance, not a user-facing verdict label (section 10), and the closure check for "holds" answers (section 8), which is the author-facing protection, follows directly after safety replay (section 9).

## 1. Witness format and stability

Consume explicit-state `spock check --json`, **version 1**. The suite emits one JSON object per model in discovery order (`spock/crates/spock/src/suite/report.rs:1–4,73–76,236–268`). The separate `spock trace --json` protocol is version 3 (`spock/crates/spock_report/src/json.rs:1114–1119`).

Below, `J` denotes `spock/crates/spock_report/src/json.rs`, `E` denotes `spock/crates/spock_engine/src/`, `C` denotes `spock/crates/spock/src/`, and Lean paths are relative to `formal/Pipeline/Pipeline/`.

An actual report, reformatted for reading:

```json
{
  "version": 1,
  "spec": "specs/lost_update.spock",
  "model": "two_procs",
  "outcome": {"kind": "invariant", "name": "State::no_lost_update"},
  "distinct": 12,
  "generated": 13,
  "depth": 5,
  "seconds": 0.0349295,
  "unchecked": [],
  "seen_set": "packed",
  "distinct_by_depth": [1, 3, 6, 10],
  "trace": [
    {"action":null,"args":[],"state":{"x":0,"pc":[["a","Read"],["b","Read"]],"reg":[["a",0],["b",0]]}},
    {"action":"State::read","args":["a"],"state":{"x":0,"pc":[["a","Write"],["b","Read"]],"reg":[["a",0],["b",0]]}},
    {"action":"State::read","args":["b"],"state":{"x":0,"pc":[["a","Write"],["b","Write"]],"reg":[["a",0],["b",0]]}},
    {"action":"State::write","args":["a"],"state":{"x":1,"pc":[["a","Done"],["b","Write"]],"reg":[["a",0],["b",0]]}},
    {"action":"State::write","args":["b"],"state":{"x":1,"pc":[["a","Done"],["b","Done"]],"reg":[["a",0],["b",0]]}}
  ],
  "expected": "ok",
  "expectation_matched": false,
  "passed": false,
  "warnings": []
}
```

The schema is `J:169–235,308–372`. Search metadata `seen_set` and `distinct_by_depth` is optional. Optional `witnesses` contains separate reachability witnesses. Temporal reports may carry `trace_kind`, `back_to` and `back_step`. Suite assessment and warnings are separate. Read `outcome` independently of `passed` and exit status (`C/suite/assess.rs:78–113`).

| `outcome.kind` | Other outcome fields |
|---|---|
| `invariant` | `name`, including declared-type failures |
| `deadlock` | None |
| `step_property` | `name` |
| `property` | `name` |
| `assumption` | `name`, empty trace |
| `error` | `message`, nullable `location` (`file`, `line`, `column`), optional `cause` |
| `ok` | None, empty trace |

There is no separate assertion outcome. Error causes include `undefined`, `limit`, `budget`, `fairness` and `internal`. A pre-check error can omit `cause` and have a null model (`J:244–271,316–335,628–647`, `E/rt.rs:50–58`, `E/report.rs:248–255`).

Each trace entry has `action` (string or null), `args` (array) and `state` (object). States run from initial to final. Initial action and arguments are null and empty. Later labels describe incoming actions where recovered (`J:984–1017`, `E/report.rs:289–300,398–405`, `E/search.rs:3156–3220`). Validate their envelope. Only state transitions receive semantic certification.

Values follow `J:1045–1107`.

- Booleans and signed i64 integers are JSON scalars. Fixed-width integers use `{"type":"u64","value":"42"}` (`spock/crates/spock_ir/src/bitvec/codec.rs:121–132`).
- Records are objects. Tuples, sequences and sets are arrays. Maps are arrays of two-element key/value arrays.
- Bound atoms, including symmetric atoms, and nullary constructors are names. Constructor payloads use single-key objects containing a scalar, positional array or named object. Explicit search refuses unbound types (`E/compile.rs:442–451`).

**Schema guard.** Pin version 1 and a reviewed encoding profile. Run a cheap contract test against the freshly built binary, using deterministic small violating models covering every supported value family and outcome. Compare the witness field sets, JSON types, constructor tags and decoded fixture values against independent expectations. Ignore timing, counts and unrelated metadata. Fail on drift even if the version stays unchanged.

This matters for #131. Its inspected snapshot `1c62661` adds floats, characters and strings while retaining version 1 (`J:337–340,1059–1076` at that revision). Refuse new source types until their decoding contract is reviewed.

## 2. Binding and capture

The report supplies a path, model and outcome identity. It lacks source digest, instance layout, binary revision and reduction settings (`J:198–235`).

Capture a manifest containing repository revision, binary SHA-256, complete command, working directory, source root, entry path, sorted path/SHA-256 pairs for all source files, graph digest, model, resolved bindings, requested claim and raw report digest. Verify source bytes before and after capture.

Record requested and effective settings, including absent environment variables.

| Settings | Source |
|---|---|
| `--coi`, `--por`, `--reduce`, `--max-distinct`, `--gpu`, `--no-gpu`, configuration digest or `--no-config`, cache policy | `C/main.rs:162–176,263–272,438–446`, `C/config.rs:23–51`, `C/suite/mod.rs:45–54` |
| `--exact`, `--no-coi`, `--no-por` where available | #131 snapshot `1c62661`, `C/main.rs:263–281,453–458`. Both reductions default on there. These flags are absent at the design pin. |
| `--workers`, `SPOCK_WORKERS`, per-model allocation and effective count | `C/suite/budget.rs:11–25,45–61`, `E/threads.rs:11–14`, `E/search.rs:1217–1244`. POR candidates force one worker. |
| `SPOCK_SROA`, `SPOCK_PACK`, `SPOCK_FLAT`, `SPOCK_VM`, `SPOCK_PERF_MAP`, `SPOCK_LIVE_KEPT_EDGES` | `E/search.rs:695–712`, `E/seen.rs:74–77`, `E/compile.rs:389–393`, `E/lib.rs:57–74`, `E/vm/native.rs:260–262`, `E/live.rs:1401–1406` |

Record CPU machine code or VM, requested GPU backend, fallback and CPU replay where observable. GPU violations trigger CPU checking (`C/suite/run.rs:306–338`, `spock/crates/spock_gpu/src/lib.rs:490–501`). For GPU captures also record `SPOCK_GPU_DEBUG`, `SPOCK_CUDA_NO_CACHE`, `SPOCK_CUDA_OPT` and `SPOCK_CUDA_DEBUG` (`spock_gpu/src/lib.rs:398`, `cuda_rt.rs:508–514,611,886`). Mark unobservable effective settings unknown. Use explicit CPU, worker and cache settings for reproducible fixtures.

Take the expected identity from the caller or trusted fixture manifest. Verify the report against it. Regenerate or independently verify the graph from those sources. A standalone report cannot authenticate its origin.

Decode `surface_ast_dump`'s parser trees with `Surface.decodeGraph`. Use `Front.run` and `Tr.trGraph`, retaining checked types and resolutions. Preserve the handle-discipline check (`spock/crates/spock_types/examples/ast_dump.rs:53–101`, `formal/Pipeline/Main.lean:30–39`, `Surface/Tr/Fx.lean:269–277`).

**Property identity.** Use `(source closure, model/instance, kind, resolved declaration key)`. Resolve effective inherited settings through `Tr.setting` and `Tr.refFn`. Require exactly one matching declaration and corresponding translated expression.

`TFull.invNames` records short names. Translation may prepend a declared-types invariant. Rust uses resolved function names and adds `inductive` predicates (`Surface/Tr/Full.lean:40–42,162–178`, `Surface/Tr/Model.lean:194–212,352–372`, `E/compile.rs:495–512`). Check alignment explicitly. Never match suffixes.

**State layout.** Derive a recursive descriptor from checked source types and bindings. Check its translated type against `TModel.S`.

- Require exactly declared fields, including stored ghost fields, in declaration order after lookup by name. Derived functions add no fields. Refuse unsupported projections and opaque layouts.
- Reuse `tupV`, `payloadV`, `injectV`, `Seq.val`, `canonSet` and `sortEntries`. Reject duplicate object keys, set elements and map keys before normalization (`Layout.lean:24–35`, `Surface/Diff.lean:61–93`).
- Resolve atoms within their expected domain using `atomBase + index` (`Surface/Tr/Cx.lean:97–101`, `Surface/Tr/Expr.lean:425–428`). Preserve representable out-of-range integers for declared-type failures.

For lost update, decode `pair x (pair pc reg)`. `Proc` is `{a,b}` or `{a}`. `Pc` is a three-way sum with nullary payloads `false` (`spock/specs/lost_update.spock:4–20,49–64`, `Surface/Front.lean:13–19`). Reverse the state list exactly once for safety replay.

## 3. Decidable check and theorem

`isTraceCB` checks a nonempty, newest-first constrained path. `replayC` additionally checks `!localCB` at its head. Its theorem establishes `¬ SafeC M` without identifying the failure (`Constrained.lean:353–389,391–456`). Adapt the indexed pattern from `Replay.lean:52–58,80–92`.

```lean
def replayNamedInvC (M : Model) (tr : List Val)
    (i : Nat) : Bool :=
  isTraceCB M tr &&
    match tr.head?, M.invs[i]? with
    | some s, some φ =>
      match M.ev (Model.env s) φ with
      | .ok (.bool false) => true
      | _ => false
    | _, _ => false

theorem replayNamedInvC_sound
    (h : replayNamedInvC M tr i = true) :
    IsTraceC M tr ∧
    (∃ s φ, tr.head? = some s ∧ M.invs[i]? = some φ ∧
      M.ev (Model.env s) φ = .ok (.bool false)) ∧
    ¬ SafeC M
```

Use `isTraceCB_sound`. The false invariant forces `localCB` false. Derive `replayC` and apply `replayC_refutes`.

The public wrapper computes the index internally. Its soundness theorem additionally identifies the translated model, decoded trace, unique resolved declaration, agreement with the requested and reported names, and that declaration's failing expression.

Require true assumptions, error-free initialization and path generation, and defined evaluations for the claimed failure. Membership alone ignores `evA`'s separate error bit (`Model.lean:75–106`).

`SafeC` checks excluded endpoints too (`Constrained.lean:74–132`, `E/search.rs:3440–3449,3692–3757`).

| Case | Evidence and contradiction |
|---|---|
| Admitted invariant failure | `replayNamedInvC` |
| Excluded initial | Singleton raw `Init`, `stateIn = some false`, named invariant false. Contradicts `InitOk`. |
| Excluded successor | Admitted prefix, raw `Next`, `inModel = some false`, named invariant false. Contradicts parent's `StepOk`. |
| Deadlock | Admitted path, deadlock enabled, raw `evA next = ([], false)`, terminal absent or explicitly false. Contradicts `Quiet`. |
| Step property | Admitted parent prefix, actual changing raw edge, defined constraint result, named `stepProps` expression false under `env2`. Contradicts `StepOk`. |

An excluded endpoint cannot be an interior state. Excluded successors still prevent deadlock (`E/search.rs:3904–3919`).

Declared-type reports name a field and type (`E/types.rs:88–109`, `E/search.rs:522–526`). Establish that field's failure and the aggregate type invariant's failure. An `inductive`-only predicate needs its own theorem. Refuse unsupported generated predicates, assumptions and error diagnostics.

## 4. Reductions

Always replay against ordinary full source translation with source constraints intact.

**COI and SROA.** Rust greedily takes the first matching concrete initial state and successor at each position. It replaces the projected trace only on complete reconstruction, then unflattens. Failure can silently leave projected values (`E/search.rs:695–724,755–868`). Refuse identifiable incomplete projections. Reject complete witnesses that fail semantic checks.

**POR.** Ample sets select actual next arms, otherwise expansion falls back to full `next`. Check every edge independently. Action recovery uses successor positions, so labels remain annotations (`E/por.rs:1–22`, `E/search.rs:3139–3144,3805–3826,4050–4080`).

**Symmetry.** The seen entry stores the concrete state followed by its canonical key (`E/search.rs:120–141`). The mark encodes parent frontier index and successor position. A lower mark atomically replaces the old mark for a same-level entry and queues its matching concrete successor (`E/search.rs:3711–3742`, `E/seen.rs:251–259`).

Before selecting violations or publishing the next frontier, `keep` installs only the state matching the winning mark. Replacement preserves that mark. Reconstruction follows its parent index (`E/search.rs:1728–1754,1787–1827,3203–3220,3245–3259`, `E/seen.rs:392–403`). Thus the parent link moves with the winning state. No permutation is needed by this implementation. Replay soundness remains independent of that reasoning.

**View.** Explicit compilation refuses views (`E/compile.rs:438–441`). Refuse replay.

Future projected or canonical-only formats require external concrete reconstruction. `findBad` can establish a separate counterexample. It cannot validate a rejected supplied trace (`Replay.lean:193–217`).

## 5. Rejection matrix

| Input | Outcome | Deciding check |
|---|---|---|
| Impossible initial state | Rejected | Init membership |
| Impossible edge | Rejected | Directed successor membership |
| Valid final state no longer failing | Rejected | Named Boolean false |
| Different invariant, even another failing one | Rejected | Requested and resolved identity |
| Wrong model | Rejected | Instance and report agreement |
| Wrong source hash | Rejected | Source closure digest |
| Missing ordinary state field | Rejected | Exact field set |
| Extra field | Rejected | Exact field set |
| Malformed supported value or duplicate key | Rejected | Strict decoding |
| Truncated or reordered invalid path | Rejected | Init, edges or endpoint |
| Recognized incomplete projection | Refused | Unsupported representation |
| Unknown encoding, version or claim kind | Refused | Schema and capability checks |
| Different valid trace for the claim | Replayed | All semantic obligations |
| Unmodified supported Rust witness failing replay | Rejected | Record first failing obligation and investigate |

Interchange `a` and `b` consistently for an alternate lost-update witness. Use a valid serial run ending at `x = 2` to isolate final-predicate rejection (`spock/specs/lost_update.spock:23–41`). Accept any shortened or reordered trace that independently remains valid.

**Disagreement protocol.** A genuine rejection fails CI. Preserve report, manifest, graph, decoded states, first failing index and expected versus observed result. File a reproducer. Cross-check the decoder, then compare Rust execution, exported IR evaluation and typed source evaluation at that position. Investigate reduction-specific differences with an unreduced run. Keep the original rejection visible even if another trace succeeds.

## 6. Trust boundary

Separate two claims.

| Claim | Kernel checks | Compiled execution and remaining trust |
|---|---|---|
| **Semantic refutation** of the translated model | Generic replay soundness and any closed instance evaluated with `decide +kernel` | Compiled checker results trust Lean's compiler/runtime. `native_decide` adds a compiled-verdict axiom. Typed TLA `Eval` defines the specification. |
| **Attribution** to this Rust report, source, instance and named claim | Any proved binding, resolution and decoding relationships inside the formal statement | Trust capture, hashing, parser, graph export and decoding, source translation, property extraction and witness decoding for correspondence to external inputs. |

For fixed `M`, **any** passing list of `Val`s establishes the semantic conclusion. Neither decoder correctness nor engine correctness is a premise of `¬ SafeC M`. Decoder mistakes can misattribute the witness.

Cross-check decoded states with an independent type-directed encoder. Round trips detect mistakes without proving correspondence. Existing tagged walk values use a different encoding (`formal/SpockIR/SpockIR/ValueJson.lean:10–27`).

Use the typed source meaning (`docs/DECISIONS.md:5–11`). Rust lowering, IR export and IR decoding are outside this refutation theorem. F0020's `checkLowering_sound` transfers `IRSafe` to `SafeC`, without transferring an IR failure to source (`Lowering/Check.lean:49–71`). Existing compiled source verdicts illustrate the execution boundary (`Proofs/Elab.lean:9–30`).

## 7. Fair lasso extension

Keep chronological order. For `property` with zero-based `back_to = k`, require `k < length`. Construct `pre = take k`, `head = trace[k]`, `tail = drop (k+1)`. A stuttering ending points to the final index without `back_step`. Explicit loops carry closing action and arguments (`J:327–366,651–666`, `E/report.rs:263–286`).

Refuse missing loops, branching prefixes, probability diagnostics, unsupported formulas, ignored fairness, symmetry and initially constrained models. Rust refuses symmetric liveness (`E/search.rs:1265–1278`). Translation can fall back to empty fairness (`Surface/Tr/Model.lean:302–310`, `Surface/Tr/Full.lean:148–160`).

Use `fairLassoB` for init, every next-or-stutter edge including closure, and every fairness instance. Enabledness requires a state-changing action successor.

- WF requires a disabled cycle state or a taken nonstuttering action edge.
- SF requires disabledness everywhere on the cycle or a taken nonstuttering action edge.

These conditions are proved in `Lasso.lean:128–155` and `LiveRefute.lean:37–85`. Refuse evaluation errors.

Start with `refuteStab` and `refuteLeads`. Both also require `WF(next)`. Prove the bridge to the exact named `Temp.Holds` formula (`LiveRefute.lean:89–146`, `Props.lean:53–75`). Bypass `FindLasso` search.

One fair violating behavior suffices. Machine closure concerns every finite prefix and remains separate positive evidence (`MachineClosure.lean:42–55,263–266`, `E/search.rs:1872–1899`). Constrained liveness must account for the difference between engine and constrained enabledness (`Constrained.lean:586–597`).

## 8. External closure for positive answers

This is the part of the plan that protects model authors, so it comes right after M0.1 and before fair lassos. Prototype an offline checker on small models. Load original exported IR and an untrusted finite state set. Recompute init and successors. Check inclusion, assumptions, nonempty initialization, types, predicates, constraints, excluded endpoints and deadlock. Prove `IRSafe`, then apply F0020 where available (`Lowering/Verdict.lean:104–132`).

Closure proves coverage of reachable states. Extra checked states are harmless. It establishes neither exact reachability nor liveness.

Reuse `Rep.lean:21–46`. Existing `checkIR` requires `Lowers` and covers a narrower verdict (`IR/Check.lean:61–82,130–154`). Refinement certificates supply nodes on eligible models, excluding symmetry, constraints and views (`E/cert.rs:48–68`, `E/search.rs:1930–1947`).

Start from models whose state set the existing refinement certificate writer already supplies, so the prototype needs no Rust change. Cost is another full successor evaluation, state storage and membership lookups. Benchmark on that corpus before widening it. Retain deductive certificates and orbit-aware proofs for scale (`ProofCert.lean:4–25`, `IR/CheckSym.lean:6–25`).

## 9. Milestones and evidence

**M0.** The `witness-m0` lane owns one invariant decoder, binding, named theorem, focused tests and standalone CI-ready harness. Use `Surface/GenG/LostUpdate.lean:1–6`. From `spock/`:

```sh
spock check --no-cache --no-gpu --model two_procs --json specs/lost_update.spock
spock check --no-cache --no-gpu --model one_proc --json specs/lost_update.spock
```

The existing `0.15.0 (5a7939af-dirty)` binary produced five states and exit 1 for `two_procs`, three distinct states, empty trace and exit 0 for `one_proc`. Source SHA-256 was `a892674f3b74ffe0dfe0b5bc73d1745417abc4b67586dc22f075eda87155fd6b`. Recapture on a clean pinned build.

Correct the brief's scope by resolving qualified keys independently of `invNames` and treating `one_proc` as a no-witness control. On a separate base checkout, demonstrate generic `replayC` accepting identical states despite a changed claim name through a test adapter. The wrong-name rejection assertion must fail there and pass on head. Run the matrix, schema guard, focused Lean tests, Pipeline build and axiom audit. No product CLI or Rust changes.

**M0.1.** Cover every corpus invariant and deadlock witness, including constrained endpoints. Inventory independently of expected results. Require a genuine symmetric invariant witness, using the mutex case in `spock/crates/spock_engine/tests/symmetry.rs:22–45,60–81`, with single and multiple workers. Exercise COI, POR, terminal and ghost-field cases. Add named step checks separately.

Add scheduled CI after graph export and CLI build (`.github/workflows/pipeline.yml:95–117,202–205`). Fail missing witnesses, unexpected refusals, schema drift and genuine rejections. Demonstrate deletion and mutation failures. Reuse `ci/wrong_answers.sh:12–21` and `ci/walkdiff.py:11–29` patterns.

**M0.2.** Prototype the closure check of section 8 on certificate-eligible corpus models. Prove the checker implies `IRSafe`, run it in scheduled CI outside the required gate, and record cost against the engine's own run. Show a mutated state set (a missing successor, a missing initial state) failing.

**M1.** Add named fair-lasso replay to scheduled CI. Start with `ci/live/token_ring_bump.spock:60–80`. Mutate closing index, edge, fairness and predicates. Include stuttering and distinguishing WF/SF cases. Retain the axiom audit (`.github/workflows/pipeline.yml:70–79`).

## 10. Decisions

Decided by Josh on 2026-12-12:

1. **Replay status is provenance, not a verdict label.** Users keep seeing "refuted" when the engine reports a violation. Replay outcome (`replayed`, `refused`, `rejected`), the reason, the first failing position, manifest and witness digests and the trust mode travel in JSON and CI, and to the property ledger as evidence on the refutation.
2. **A rejected genuine engine witness fails CI.** It is filed as a Rust and Lean disagreement with the preserved reproducer (section 5). Refused witnesses are coverage gaps, visible but not failing, except where the M0.1 inventory requires them.
3. **The closure check for positive answers moves ahead of fair lassos** (M0.2).
4. **No user-facing label for a closure-checked "holds" yet.** Like replay, it is JSON and CI provenance until M0.2 shows its cost and corpus coverage. Wording is decided then.
5. **The reachable-state export is deferred.** Covering models the certificate writer refuses (symmetry, constraints, views) would need an opt-in spock flag that writes the reachable set after search. Decide after M0.2 results.

No report or engine change is required for these milestones.
