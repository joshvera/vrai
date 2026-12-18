# Experimental certified runs for #273

One selected model of a user-supplied
file, one fresh explicit search, one check of its actual answer. The claim
is about the [F0019](F0019-surface-semantics.md) typed meaning of that
request. Translation alone does not establish the answer.

The experimental `spock check --experimental-certified-run` mode keeps the
actual verdict, trace and exit status separate from the certification
result. Emit `certified` with the verdict, scope and evidence identity
only on acceptance. Otherwise emit `uncertified: <reason>`. In particular,
a certified violation is still a violation. A caller requiring certification
must check the certification field, even for exit zero. Missing output,
abnormal termination and unknown results are explicit collector failures.
The parent reports the failure and withholds certification.

## Running the experiment

Use the [build recipe](../formal/experimental/certified/justfile) in
`formal/experimental/certified` with a fresh absolute output directory.
Keep the resulting `spock`, `ast_dump`, `certified-check` and `build.txt`
together. The opt-in binary requires Python 3.10 or newer. Pass
`check --experimental-certified-run FILE --model NAME` to that binary.
An optional `--root DIR` fixes the import root. Otherwise the nearest
`spec` ancestor or the file's own directory supplies it. The parent
rejects other options. The JSON output carries the original report and
exit when available. Certification covers the state path and predicate
or typed safety. Evidence from this command uses compiled Lean.

The [gate recipe](../formal/experimental/certified/justfile) builds the
same tools, audits the theorem and runs the acceptance controls. It also
checks both `three_data` models, `lost_update/one_proc` and `die_hard`.
The checker process has a 600-second limit including decoding, recording
and lowering. The reported cover or replay time excludes those stages.

## Experimental Linux release bundle

The [staging workflow](../.github/workflows/release-repro.yml) builds
the release-profile tools twice on fresh GitHub-hosted x86-64 runners.
It stages a workflow artifact only. It leaves tag publication and the
ordinary CLI unchanged.

Use the [release recipes](../formal/experimental/certified/justfile) from
a reviewed checkout with Python 3.11 or newer. Supply the expected full
commit and ref independently of the download.

* `release COMMIT OUT` needs Docker, access to the pinned GHCR image,
  a clean standalone clone and a fresh external output directory.
  Each job copies a different host checkout into the same logical build
  path in a fresh container. The image fixes the toolchains and reference
  runtime. The commit fixes the Cargo lockfile and local Lake packages.
  `build.txt` records those inputs and the runtime library hashes.
* `compare-release COMMIT FIRST SECOND` takes two output directories
  ending in `bundle`. It rehashes every archived member and the complete
  tarball. A byte difference exits 1. Invalid evidence exits 2. The
  optional `control` argument to `release` builds a second `ast_dump`
  without the collector feature and requires the comparison to reject
  that exporter and the archive, even with fresh checksums.
* Download the `spock-linux-x86_64` workflow artifact. Before unpacking
  the tarball, run `verify-release COMMIT DIRECTORY REF` on the downloaded
  directory with GitHub CLI. It checks the detached GitHub attestation
  against this repository, the staging workflow, hosted runner, ref and
  revision. It checks the signed hashes of the archive, its four members,
  `SHA256SUMS` and `comparison.json` against the download.

Both builders trust the same hosting provider, image and toolchains.
The attestation records build provenance. Independent reproduction on
another provider, release approval and evidence for a particular verdict
remain separate requirements.

## Statement

The public theorem takes a decoded request and a decoded observation.
Its only hypothesis is success of the executable check. The following
expands `Answer` in the [theorem](../formal/experimental/certified/CertifiedRun/Proof.lean).
The [request checker](../formal/experimental/certified/CertifiedRun/Request.lean)
keeps the observed declaration sites separately because the standard IR
decoder drops spans. The relations below specify
the required conclusions independently of the checker.

```lean
open Pipeline Pipeline.Surface

structure CoverOK (c : SpockIR.Ctx) (states : List SpockIR.Val) : Prop where
  closed : Certificate273.closure c states = true
  assumes : ∀ f ∈ c.prog.model.assumptions, IR.closedPred c f = .ok true
  init : ∃ l, c.initStates = .ok l ∧ (∃ x ∈ l, c.stateIn x = .ok true) ∧
    ∀ x ∈ l, (∃ b, c.stateIn x = .ok b) ∧
      (c.stateIn x = .ok false → Lowering.IRHolds c x)
  rows : ∀ x ∈ states, ∃ l,
    c.successors x = .ok l ∧ Lowering.IRLocal c x l

theorem certified_run_sound (q : Request) (e : Observation)
    (ok : certify q e = .ok ()) :
    Bound q e ∧
    ∃ st t c,
      _root_.Surface.Check.checkModel q.graph q.model true = .ok st ∧
      Tr.trFull st = .ok t ∧
      Tr.accept q.graph q.model = .ok t ∧
      t.model.M.Typed t.model.S ∧
      Retained q st t e.program e.sites ∧
      SpockIR.Ctx.load e.program = .ok c ∧
      Lowering.checkLowering c t.model.M = true ∧
      (match e.actual with
       | .pass =>
           CoverOK c e.cover ∧
           (∀ x, Lowering.IRReach c x → x ∈ e.cover) ∧
           Lowering.IRSafe c ∧ SafeC t.model.M
       | .invariant origin key rows =>
           let tr := (rows.map (Lowering.bk e.program)).reverse
           origin.model = q.model ∧ origin = q.invocation ∧
           ∃ i φ s,
             RequestedAt q st t key i φ ∧
             t.model.M.invs[i]? = some φ ∧
             Witness.clean t.model.M tr = true ∧
             IsTraceC t.model.M tr ∧ tr.head? = some s ∧
             t.model.M.ev (Model.env s) φ = .ok (.bool false) ∧
             ¬ SafeC t.model.M
       | .other _ => False)
```

* `q` contains the frozen caller selection, graph, inventory and the
  collector's separately retained receipt. `e` contains the observed
  invocation identity, program, raw outcome with its trace when present,
  cover when present, public report and actual exit. No caller can choose
  a second trace or verdict for the semantic check.
* `Bound` requires equal request and observation identities and receipts,
  `cached = false`, empty Rust `unchecked`, matching entry and model,
  and agreement of raw outcome, public report and exit. For settings,
  Lean checks only that the two opaque `settings` strings are equal.
  The [trusted Python collector](../spock/crates/spock/src/certified_run.py)
  enforces the permitted settings by comparing the observed invocation
  with the one it fixed using `SETTINGS` before search. It also binds the
  decoded fields and digests to the actual bytes.
* `q.invocation` is the identity fixed independently of the report. Its
  model field is `q.model`. The invariant case carries a separate `origin`
  attached to the raw witness at capture. Check the model and concrete
  bindings first, then the entire identity including entry, source graph
  digest, settings digest, tool identities and fresh run identifier.
  Missing origin is a refusal, even when the path replays.
* `Retained` requires equality of the ordered effective request inventory
  from the selected graph, the typed translation and the loaded program.
  Expand inheritance, spec settings, bindings and defaults first. Check
  init and next identities, assumptions, constraints, step constraints,
  invariants, step properties, terminal and deadlock. Account separately
  for generated type checks. Require a stateful model, empty `ignored`
  and `propErrs`, and no outstanding obligations. Use
  [F0023](F0023-property-ledger.md) keys and occurrence locations. Reject
  missing, extra, duplicate or ambiguous identities before lookup. Preserve
  order and multiplicity when comparing lists.
* `RequestedAt` ties the **reported** key to one effective invariant
  reference, its defining unit and resolved declaration in the recording,
  and the expression translated from that reference at slot `i`. Compute
  the slot including any generated type predicate. Check the matching IR
  function identity and report name. A short `invNames` string, a numeric
  index supplied by the report or a matching suffix is insufficient.

Both branches must pass the [proved lowering check](F0020-lowering-validation.md)
on the program observed at search and the model returned by `accept`.
A diagnostic normalizer match cannot substitute for it.

## Why the two answers follow

**Pass.** Export the full state values in the completed Rust search's
retained frontiers, before their storage is released. Use the original
IR layout. An empty export, truncation, duplicates or disagreement with
the fresh distinct count fails collection. Counts and fingerprints cannot
supply missing states. Treat every supplied state as untrusted.

Derive `h : CoverOK c e.cover` from the executable checks on the supplied
list. Check closed assumptions, error-free initialization, at least one
admitted start and closure under admitted transitions. For **every** row,
including any unreachable row, check declared ranges, invariants,
successful raw expansion, constraint evaluation,
deadlock on the **raw** successor list with the terminal exemption, and
step properties on changing edges. Check invariants and types even on
excluded initial states and successors. An evaluator error cannot become
an empty list. Keep `h` in the conclusion. Apply
[`Certificate273.cover_sound`](../formal/Certificate273/Bridge.lean)
to `h.closed h.assumes h.init h.rows` to obtain reachability coverage and
`IRSafe c`. Feed that safety proof to
[`checkLowering_sound`](../formal/Pipeline/Pipeline/Lowering/Check.lean)
to derive `SafeC`. Neither safety predicate requires `IRLocal` at every
extra row in a proposed cover. A valid cover may overapproximate
reachability. Its acceptance proves no claim about exact visit counts,
ordering or the search implementation.

**Violation.** Rust's `InvariantViolated` contains a name and a trace.
Two models can share both. At the search boundary record the model and
bindings actually loaded, along with the observed invocation identity,
and pair them with the returned witness before packaging it. Include
this pair in the collector's separate receipt. Never reconstruct the
origin from the destination request, the outer packet label or a legal
path. Compare the captured origin against the caller's frozen selection
before resolving the property or replaying the trace.

Decode the raw report's chronological state fields against
the selected program, validating shape, field order, types and tags. Reject
lossy or ambiguous conversions. Reconcile these rows with the public trace,
map them to the typed layout and reverse once. Use
[`replayNamedInvC_sound`](../formal/Pipeline/Pipeline/Witness.lean) on that
list and the independently resolved slot. Require true assumptions,
error-free initialization and prefix expansions, an admitted start and
every constrained edge, and a defined false result at the endpoint.
The implication from IR safety to typed safety cannot transport an IR
counterexample in that direction. The result certifies the reported state
path and failing predicate. Action labels, arguments, minimality and timing
remain report observations.

## Custody and execution

1. Before search, the caller fixes the entry relative to its root, model
   and concrete bindings, exact arguments and effective settings. Freeze
   entry and transitive import bytes, paths and resolution edges. Run the
   parser and search against that snapshot. Compare the graph actually
   consumed by lowering to the snapshot, including imports and spans.
   Pin SHA-256 of the executable, parser/exporter and Lean checker before
   and after use. Bind the build revision, toolchain, relevant environment
   and a fresh run identifier.
2. The flag starts a parent collector. It launches one child invocation
   of the pinned binary and observes its output and process exit directly.
   Use one local explicit CPU search with one worker, the VM, full states,
   no project overrides, cache, reductions, symmetry, view, GPU, symbolic
   mode or expected-outcome grading. Refuse conflicting settings. Record
   the exact program passed to search, the engine result and its origin.
   Only after search, collect the cover on success or the actual witness
   on failure. Keep the observer behind an opt-in build feature and the
   experimental flag. The ordinary build has no collector, extra state
   storage, hashing, checker calls or search-loop changes.
3. The collector retains a separate receipt over the request, program,
   raw result, evidence, JSON output and real exit code, including the
   run identifier. Compare the packet against that receipt before issuing
   a result. Rehashing a substituted packet cannot replace the receipt.
   In particular a cache hit cannot be made fresh by copying the current
   request into its envelope. Check semantic controls separately with a
   matching test receipt so the envelope cannot mask a broken checker.
4. Record the reason and stop on the first failed stage. Refuse missing
   files, ambiguous selection, malformed evidence, budget stops, partial
   graphs, unsupported settings, translation failures and lowering
   refusals. Even successfully translated temporal or fairness requests,
   refinements, laws, assumptions-only runs and unclassified obligations
   require evidence outside this safety theorem. Return uncertified for
   them. Initially only named invariant violations on admitted paths have
   a replay theorem here. Excluded endpoints, deadlocks, step violations,
   evaluator errors and temporal traces get distinct refusal reasons.

The inputs are parameterized by the selected file and model. There is
no fixture allowlist or fallback to a different Lean search. The feature
is separate from the existing refinement `--certificate` option.

## Trust list

* **Kernel.** The generic theorem must compile under stock Lean with an
  axiom audit limited to `propext`, `Quot.sound` and `Classical.choice`.
  Exclude `native_decide` from the generic theorem, its proof dependencies
  and all per-file certification evidence. No native evaluation axiom is
  allowed. Applying the theorem to each compiled checker result trusts
  the Lean compiler, runtime and checker executable.
  Record that evidence tier explicitly. A per-file kernel reduction
  would be stronger evidence and must be labelled separately.
* **Source meaning.** Trust the [F0019 typed translator](../formal/Pipeline/Pipeline/Surface/Tr/Accept.lean)
  and the [Typed TLA semantics](../formal/TypedTLA/TypedTLA/Eval.lean)
  as the definition of what the selected source means. In particular,
  [`SafeC` and constrained traces](../formal/Pipeline/Pipeline/Constrained.lean)
  use that evaluator's values, errors and transitions. The proof is relative
  to these definitions. Typing and a successful lowering comparison cannot
  detect a shared mistake in the intended meaning.
* **F0019 recording.** Acceptance entails a successful
  [recording check](../formal/Pipeline/Pipeline/Surface/Front.lean) on
  this graph and model, `trFull` on that same state, handle discipline
  and typing. It does not imply that every valid source translates.
  Correspondence to independent source semantics still assumes correct
  recording of expression types, resolutions at unit/span sites, selected
  declarations, layouts, effect information and effective settings.
  Check the request lookups used for attribution against the graph.
  Any use of a fragment preservation theorem must discharge its specific
  table and coverage premises separately. General completeness (#248)
  and preservation (#249) remain open.
* **Input and attribution.** Trust the filesystem snapshot, Rust parser,
  module discovery, AST export, serialization, decoders, state layout
  conversion and extraction of the independent request inventory for
  correspondence to bytes. Check identity before decoding drops metadata.
  A decoder mistake can misattribute a valid proof to the wrong input.
* **Execution.** Trust the host, collector and its separate receipt,
  SHA-256, builds, tools and process execution. Matching hashes do not
  authenticate a release or attest which code ran. Rust search and
  lowering supply candidates. Their semantic correctness is not a premise
  of the typed verdict. The observer's report of what the binary actually
  ran and returned remains trusted.

## Hosted acceptance checks

Use the same opt-in path for the [#364 scalar file](../formal/experimental/scalar/capture.spock)
and its one-byte change. Require a certified pass for `demo` at 1 and a
certified violation of `S::safe` at 2 on exactly `0 → 2`. Exercise another
file and model without new Lean proofs. Check each refusal by reason.

| Input change | Required rejection |
|---|---|
| Change a reachable guard in the captured IR while retaining the graph and request | Lowering mismatch |
| Drop a requested invariant from the IR | Missing request, with its qualified key |
| Substitute a real cache hit for a fresh report | Stale cache |
| Attach another model's witness with its original captured identity | Witness model mismatch |
| Cross two distinct models with the same legal failing path and preserve the foreign origin | Witness model mismatch before replay |
| Use the selected origin with a relabelled trace containing an impossible edge | Illegal trace |
| Select a different predicate true at that endpoint | Reported invariant did not fail |
| Remove a reachable successor from the supplied cover, keeping syntactic checks satisfied | Cover not closed |
| Add unreachable state `2` to the passing scalar cover `[0, 1]` | Row `2` violates `S::safe` |
| Leave a temporal request ignored or an engine check incomplete | Ignored request or unchecked obligation |

For the bad-row control, first accept `[0, 1]` at scalar parameter 1.
Check `[0, 1, 2]` with consistent test counts and receipt. Cert closure
must still pass since all three rows step to `1`. Require the local invariant
failure at `2`, even though the real run never reaches it. A count or
receipt rejection does not exercise this obligation.

For the identity control, use two model names in the same graph with the
same actions, bindings and `S::safe`. Capture both violations and verify
that each trace `0 → 2` replays against **both** typed models. Keep the
first request, program and outer report identity. Substitute the second
witness with its captured origin intact. Use a matching test receipt for
the crossed packet. Require rejection on the model field before a run ID,
digest or path check can reject it. Separately, keep the selected origin
and change `0 → 2` to `0 → 3`. The endpoint still violates `S::safe`,
but the step is illegal. This must reach the trace checker.

Run the new modules and audit in the hosted gate, plus `lean-full` and
`verdicts` on the same head. Time the Lean cover check separately. Stop
and report the model and stage if it exceeds ten minutes on a corpus
model. The limit never yields a positive result.

[Draft #316](https://github.com/vrai-lang/vrai/pull/316) supplies the
separate-receipt pattern and substitution tests. This design supersedes
its fixed invocation profile. [Draft #317](https://github.com/vrai-lang/vrai/pull/317)
supplies wrong-property and illegal-step controls. This design supersedes
its hand-transcribed Python model for certification. The
[standalone clock-lasso replay](https://github.com/vrai-lang/vrai/tree/1ab9efaf875cc03596ffa9680ca33ae35f27b786/research/refutation-replay)
remains available at its original revision. Use its `replay` and `test`
recipes there with the pinned clock source. The Spock 0.18 source at
`826428a7` fails that digest check. The historical Python result applies
only to the archived temporal witness. This theorem makes no temporal
claim. [F0023](F0023-property-ledger.md#evidence-tiers) describes the separate
experimental temporal replay for #177.
