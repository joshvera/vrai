# Explaining a failed .spock predicate

Design only, based on `32eb6f732690a699022187942e58013575cc1a0e` (includes #168 and #167).
After a failure, replay **one original predicate** and point to the innermost
false conjunct it actually evaluated. Give the human and the agent the same
observations. Keep the producer's answer even if explanation fails.

## What the base knows

Paths below use R = `spock/crates`, P = `formal/Pipeline/Pipeline`.
These are source findings, including output strings inferred from code.
The recorded run below comes from the witness design. No fresh binary run
or new theorem is claimed.

* R/spock_syntax/src/diagnostic.rs:5–34,78–103,113–120 renders a primary
  byte range and notes on one source, clamps to character boundaries and
  counts one-based **byte** columns. R/spock/src/suite/report.rs:236–305
  dispatches text and JSON separately. R/spock_report/src/lib.rs:42–92,151–154
  resolves files, searches for `fn <short name>` within the declaration and
  prints `error: invariant State::no_lost_update is violated` plus behavior.
  It can fall back to the declaration, a field or plain text. For this fixture
  the underline is on line 39, before the expression on line 40.
* R/spock_engine/src/report.rs:206,236,251 and R/spock_report/src/json.rs:169–181,198–235,318–350
  give an invariant name and trace, no operand observations. The existing
  error location is a start point. Proof errors can have one too, but
  individual failures carry kind, label, action, target, optional states
  and triage without a location (same JSON file:755–809).
* R/spock_smt/src/encode.rs:55–66,3016–3031,3046–3056 already saves an
  optional operation span. In R/spock_smt/src/prove.rs:88–96,1367–1378
  the action obligation targets the reason and the failure has no span.
  R/spock_report/src/smt.rs:20–35,111–138 looks up that target as a function.
  Thus `State::pass_token evaluation well-defined: integer overflow`
  (also expected by ci/proof_certs.sh:117–120) can print unlocated.
  F0017-proof-certificates.md:165–175,329–332 in docs distinguishes
  checked bounds obligations from overflows on reachable executions.
* `SMT does not support fixed-width integers` can cover the model from
  keyword through closing brace (R/spock_syntax/src/parser.rs:904–980,
  R/spock_types/src/lower.rs:811,5947–5950,5987–5991,
  R/spock_smt/src/encode.rs:340–354,382–385, prove.rs:307,
  R/spock_report/src/smt.rs:203–204). This path tests program-wide usage.
* P/Check.lean:22–32, P/Constrained.lean:182–208,268 and P/IR/Check.lean:62–76
  combine checks into Booleans. Even a missing successor in a candidate
  set can fail closure. formal/Cert/Cert/Explicit.lean:156–163 combines
  certificate and nonvacuity checks. In contrast, P/ProofCert.lean:5–18,33–40
  describes proof structures. A soundness theorem for acceptance supplies
  no failed clause on rejection.

## Failure path

1. Finish search and freeze its typed outcome, assessment and evidence.
   Only the failure handler may build an explanation. Use existing immutable
   inputs and report data. No observer, extra predicate call, per-node map,
   source copy, hash or allocation for diagnostics on successful search.
   Rebuild any needed mapping off the search path from verified original
   bytes. If those bytes cannot be authenticated, stop at existing evidence.
2. Match the caller's expected source closure, resolved claim, model instance,
   checker revision and effective settings against the run. Bind the exact
   full state (both endpoints for a step), arguments, constants, types,
   implementations, domains, choices and environment. Respect constraints,
   views, symmetry, reductions, arithmetic and iteration mode. Require a
   lossless decoding and matching layout. Never fill projected fields with
   defaults, search for a nicer state or substitute a different solver model.
3. Compile a separate diagnostic evaluation of the resolved original body
   using the same evaluator rules. Capture entered and returned expressions,
   operands and binder values in that single run. Keep actual order, including
   exceptions to left-first evaluation, short-circuit `&&`, `||`, `==>`,
   selected arms, quantifier termination or exhaustive mode, checked i64
   intermediate results and partial operations such as indexing and division
   (R/spock_engine/src/compile.rs:273–295, rt.rs:290,
   docs/F0019-surface-semantics.md:248–254,641–651). No speculative probes,
   algebraic rewrites or second evaluation of children.
4. Require the same result at the same occurrence. For a false predicate
   strip grouping and follow only false, returned direct children of source
   `&&` recursively. Smallest means no such proper descendant. Pick the first
   eligible leaf in evaluation order, then source child order, then occurrence
   ordinal for repeated syntax. In `(false && false) && false` only the first
   literal qualifies. A comparison, disjunction, negation or implication is
   a unit even if some operand is false. Show evaluated operands as context.
   A false implication can highlight its evaluated consequent as a related
   observation. Never claim it was a conjunct.
5. Follow a direct predicate call through its actual argument frame when its
   return maps uniquely to a source body. Keep call sites as related spans.
   Associate resolved file, syntax path, instantiation and dynamic occurrence
   through inlining, generated wrappers and lowering. A shared span alone
   cannot identify a node. Stop at the nearest verified expression, call,
   declaration or model if descent is ambiguous. Label that precision.
   Without an anchor use null. Never select a generated conjunction.
6. Missing context, stale bytes, wrong identity, ambiguous order, exhausted
   budget, a true result or an evaluation error while explaining false
   suppress derived blame and values. Give a reason in notes, e.g.
   “The recorded input is missing” or “Re-evaluation overflowed before
   returning false”. Keep independently verified anchors only. For an
   original evaluation error require the same failing operation and error
   before adding operand values. Never turn an error into Boolean false.

## One diagnostic, two renderers

Proposed independent `version: 1` object per finding. Produce once, render
with deterministic .spock templates and serialize directly. No LLM rewriting.
Only an explicit debugging view may expose core terms, generated names or
solver formulas. The following stable codes define what the evidence means.

| Code | Evidence and location |
| --- | --- |
| `check.invariant_false` | Engine reports a path from init. Show final state index and declaration, refine by replay. Claim validated reachability only with independent path and predicate validation. |
| `prove.induction_failed` | Show decoded pre/post if available, target and action. A step from an assumed state can fail induction without being reachable. Keep separate reachability evidence. An initiation witness needs its own init check. |
| `check.law_false` | Show trait, concrete implementation, law and input tuple. Generated initial states enumerate inputs (R/spock_types/src/pure.rs:24–29, R/spock/tests/pure_traits.rs:45–53). Recover bindings through the generator, never describe an application run. |
| `eval.overflow` | Checked operation errored on an evaluated path. Show operator and observed operands if known. |
| `prove.overflow_bound` | Proof failed to establish a range bound. Carry the operation origin through the obligation to locate it. No execution implied. |
| `translate.unsupported` | Name unsupported feature and backend. Retain model context until the eligibility check identifies a specific source use. No false predicate. |
| `certificate.rejected` | Identify checker and artifact. A reason or location needs a separate reproducible failing check with origin data. A Boolean alone gives neither a witness nor a model refutation. |
| `trace.mismatch` | Identify the recorded observation the model cannot explain and the matching rule. |

Required fields are shown below except optional `detail`. Codes never change
meaning. Severity is error, warning or note, independent of expectations.
`message` is the surface headline. Ordered notes have text and nullable span.
`source` binds the root-relative entry, revision, graph digest and file hashes.
Use SHA-256 of exact file bytes and the capture manifest's graph algorithm
and version. `model` includes declared name and all concrete bindings.
`claim` uses kind, defining module path, owner, type arguments and member
(docs/F0023-property-ledger.md:22–33). Use null for unavailable identities
and explain gaps. Never guess a claim for a model-wide refusal.

Each span names a verified file and zero-based half-open UTF-8 byte offsets
with precision. Reject invalid boundaries and mismatched hashes. Retain CRLF.
Compute one-based line and byte column like the current CLI, expand tabs
and measure display width separately for carets. Related notes can name other
files. `values` pairs source expressions with types and lossless data. Use
decimal strings for integers, JSON booleans, ordered entries for maps and
tagged variants. For large values include a marked preview, count and
digest reference to the full value, or explicitly say it is unavailable.

`evidence` references immutable artifacts by role, digest and optional JSON
Pointer. Bind settings and tool versions through the manifest. `detail` can
carry the evaluation path, state index or mismatch fields. Neither renderer
can alter evidence. Ignore unknown optional fields, preserve unfamiliar
codes with their message and reject incompatible versions. Offer opt-in
diagnostic text or a separate JSON Lines file in report order. Keep legacy
text and JSON streams intact, including check/prove v1 and trace v3
(R/spock_report/src/json.rs:341,863,1123). Keep normal suite exits 0/1/15/150,
raw grading (including invariant 12), and pipeline exits unchanged
(R/spock/src/suite/mod.rs:123–141, main.rs:40, docs/F0023-property-ledger.md:139–141).

### Proposed pairs, synthetic data

Capital digest and revision tokens stand for full pinned values. Text
summarizes identity and references by role. The first example assumes line 3
starts at byte 40 and reads `    self.x >= 0 && (self.x < 2 && self.x == 2)`.
Base text would underline `ok` and base JSON would name `State::ok`.

~~~text
error [check.invariant_false] demo.spock · two · invariant State::ok failed at state 4
demo.spock:3:35  self.x == 2  → false
self.x = 1, expected 2
Evidence from report /trace/4 and manifest
~~~

~~~json
{"version":1,"code":"check.invariant_false","severity":"error",
 "message":"invariant State::ok failed at state 4",
 "source":{"entry":"demo.spock","revision":"R","graph":"G","files":{"demo.spock":"F"}},
 "model":{"name":"two","bindings":{}},
 "claim":{"kind":"invariant","module":"demo.spock","owner":"State","args":[],"member":"ok"},
 "span":{"file":"demo.spock","lo":74,"hi":85,"precision":"expression"},
 "values":[{"expr":"self.x","type":"Int","data":"1"},{"expr":"2","type":"Int","data":"2"},
           {"expr":"self.x == 2","type":"Bool","data":false}],
 "notes":[],"evidence":[{"role":"report","sha256":"H","pointer":"/trace/4"},
                        {"role":"manifest","sha256":"M"}],"detail":{"state":4}}
~~~

For the unlocated overflow label above, assume the action is known but
no unique requested predicate or operation was recorded.

~~~text
error [prove.overflow_bound] counter.spock · four · State::pass_token may overflow Int
No operation location or concrete input was recorded. This check concerns the action.
Evidence from report /failures/0 and manifest
~~~

~~~json
{"version":1,"code":"prove.overflow_bound","severity":"error",
 "message":"State::pass_token may overflow Int",
 "source":{"entry":"counter.spock","revision":"R","graph":"G","files":{"counter.spock":"F"}},
 "model":{"name":"four","bindings":{}},"claim":null,"span":null,"values":[],
 "notes":[{"text":"No operation location or concrete input was recorded. This check concerns the action.","span":null}],
 "evidence":[{"role":"report","sha256":"H","pointer":"/failures/0"},{"role":"manifest","sha256":"M"}],
 "detail":{"action":"State::pass_token"}}
~~~

## Evidence handoffs

**witness-m0.** Use the capture contract in docs/witness-replay.md:80–104,
237–248. The report at lines 25–53 is recorded evidence from an earlier
build. A local Python check of its four transitions against
spock/specs/lost_update.spock:15–41,49–64 found the following mapping.

* Root `spock/`, entry and defining file `specs/lost_update.spock`, file SHA-256
  `a892674f3b74ffe0dfe0b5bc73d1745417abc4b67586dc22f075eda87155fd6b`.
  Bind `lost_update.two_procs`, `Proc = {a,b}`, deadlock off, invariant
  `State::no_lost_update` with no type arguments. Recapture the graph,
  revision, binary, settings and report digest together on a clean build.
* Forward JSON has init, read(a), read(b), write(a), write(b). At `/trace/4/state`
  both pc entries are Done, both registers are 0 and x is 1.
  Reverse the state list once for Lean, so head is JSON index 4
  (P/Constrained.lean:359–362). Proposed explanation after validation follows.
  Line 40, bytes [974,1036) in the file, antecedent true, consequent
  `self.x == self.pc.len()` [1013,1036) compares 1 with 2. No source `&&`.
* P/Constrained.lean:440–456 proves generic local failure implies unsafety
  on a checked path. It takes no claim name. The lane owns unique qualified
  resolution, typed decoding, path and named false check, theorem and status.
  Mirror `replayed` for acceptance, `refused` for unsupported coverage and
  `rejected` for failed binding, decoding or validation. Preserve reason,
  first failing position, trust mode and manifest/witness digests verbatim.
  A genuine rejection fails CI. `one_proc` has three recorded distinct states,
  empty trace and exit 0 versus exit 1 for two processes. Emit no witness or
  failure diagnostic for that control (docs/witness-replay.md:9–15,245–247,262–263).

**replay23.** docs/F0024-agent-loop.md:64–90 defines the workflow. No separate
failure-replay design found at this base. Assume content-addressed original
evidence and zero-based input positions. Proposed synthetic `trace.mismatch`
detail and references for an exact comparison against one allowed result:

~~~json
{"detail":{"modelRevision":"R","targetRevision":"T0","seed":"867","step":3,
           "input":"increment","rule":"equal","expected":{"count":"2"},"actual":{"count":"1"}},
 "evidence":[{"role":"originalManifest","sha256":"M"},
             {"role":"inputs","sha256":"I","pointer":"/3"},
             {"role":"allowed","sha256":"A","pointer":"/3"},
             {"role":"observations","sha256":"O","pointer":"/3"},
             {"role":"mismatch","sha256":"D"}]}
~~~

Bind the parent diagnostic to the frozen model graph and instance. Ship the
referenced bytes with reset instructions, config, tool and driver versions,
ordered inputs, observations and exact replay and campaign commands. Verify
digests and reproduce on T0 from reset. If several outcomes were allowed,
reference the allowed set or constraint. Never invent a unique expectation.
Store each repair separately with original manifest digest, new target revision,
diff and fresh results for frozen-contract check, reset replay and campaign
(867 through 1066 for the documented demo). Independent review repeats both.
The lane decides step versus event numbering, projection, redaction and
bundle layout. A diagnostic cannot authorize replay or certify a repair.

## Smallest delivery and acceptance

1. Report and CLI owners adapt existing typed failures to the object and
   both opt-in renderers. Freeze base snapshots first. Compare parsed JSON
   with text for code, identity, selected bytes, values, notes and evidence
   pointers in both examples. Test missing files, Unicode before the mark,
   tabs, imported helpers, equal short names, large maps and i64 extrema.
   Run existing consumers unchanged, including expected failures and raw exits.
2. Engine and lowering owners add failure-only evaluation for explicit
   invariant traces first. Compare base declaration with the nested leaf.
   Test both associations, two false siblings and
   `false && (self.x + 1 > 0)` at maximum Int. Assert zero right-hand visits,
   then flip the guard and require overflow. Test missing bindings, changed
   import digest, wrong qualified claim, altered state and replay returning
   true or error. Require original outcome and no invented operands.
   On identical successful searches compare baseline and proposed evaluator
   calls and allocation counts with a test harness, inspect generated search
   code for hooks and benchmark repeated uncached runs with fixed workers.
   Require zero added evaluations, instrumentation and allocations.
3. Extend only with producer evidence. Law generation supplies input maps,
   SMT supplies typed reasons and operation origins through failed obligations,
   Lean owners supply optional rejection detail outside trusted checks.
   Exercise the F0017 mutant, a fixed-width model and a missing closure member.
   Test swapped names on identical witness states, the one-process control
   and tampered original bundles. Removing or forging all diagnostic detail
   must leave verdict, replay decision and CI grading identical.

**Josh.** Confirm that the engine display keeps “refuted” per witness-replay
line 262 while the F0023 ledger records unvalidated violations as `unknown`
until same-claim replay (docs/F0023-property-ledger.md:243). Keep both
contracts separate pending any change in guarantee.
**Advisor.** Resolve any disagreement over transparent call boundaries,
binder order under symmetry or partial evaluation across backends. Until
resolved, stop at the verified call or report unavailable detail.

## Shortcuts

This research ships no implementation or changed guarantee. The sequence
above is future work. No implementation scope or required check was cut,
so there is no shortcut issue or F-design entry to propose.
