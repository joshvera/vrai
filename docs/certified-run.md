# Experimental certified runs for #273

**Design for statement review.** One selected model of a user-supplied
file, one fresh explicit search, one check of its actual answer. The claim
is about the [F0019](F0019-surface-semantics.md) typed meaning of that
request. Translation alone does not establish the answer.

The proposed `spock check --experimental-certified-run` mode keeps the
actual verdict, trace and exit status separate from the certification
result. Emit `certified` with the verdict, scope and evidence identity
only on acceptance. Otherwise emit `uncertified: <reason>`. In particular,
a certified violation is still a violation. A caller requiring certification
must check the certification field, even for exit zero. Missing output,
a killed checker or an unknown result is never acceptance.

## Statement to review

The public theorem takes a decoded request and a decoded observation.
Its only hypothesis is success of the executable check. The following
is Lean notation for the proposed interface. The relations below specify
the required conclusions independently of the checker.

```lean
open Pipeline Pipeline.Surface

theorem certified_run_sound (q : Request) (e : Observation)
    (ok : certify q e = .ok ()) :
    Bound q e ∧
    ∃ st t c,
      _root_.Surface.Check.checkModel q.graph q.model true = .ok st ∧
      Tr.trFull st = .ok t ∧
      Tr.accept q.graph q.model = .ok t ∧
      t.model.M.Typed t.model.S ∧
      Retained q st t e.program ∧
      SpockIR.Ctx.load e.program = .ok c ∧
      Lowering.checkLowering c t.model.M = true ∧
      (match e.actual with
       | .pass =>
           (∀ x, Lowering.IRReach c x → x ∈ e.cover) ∧
           Lowering.IRSafe c ∧ SafeC t.model.M
       | .invariant key rows =>
           let tr := (rows.map (Lowering.bk e.program)).reverse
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
* `Bound` requires equal request and observation identities, a matching
  receipt, a fresh checked result with empty Rust `unchecked`, the selected
  entry and instance, allowed effective options, and agreement of raw
  outcome, public report and exit. Equality here concerns decoded fields
  and digests. The trusted collector binds those to the actual bytes.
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

Recompute the obligations of [`Certificate273.cover_sound`](../formal/Certificate273/Bridge.lean)
in Lean, including its Cert closure check. Check closed assumptions,
error-free initialization, at least one
admitted start and closure under admitted transitions. For every row check
declared ranges, invariants, successful raw expansion, constraint evaluation,
deadlock on the **raw** successor list with the terminal exemption, and
step properties on changing edges. Check invariants and types even on
excluded initial states and successors. An evaluator error cannot become
an empty list. Derive `IRSafe` from those checks and apply
[`checkLowering_sound`](../formal/Pipeline/Pipeline/Lowering/Check.lean).
The cover may overapproximate reachability. Its acceptance proves no claim
about exact visit counts, ordering or the search implementation.

**Violation.** Decode the raw report's chronological state fields against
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

## Trust list for statement review

* **Kernel.** The generic theorem must compile under stock Lean with an
  axiom audit limited to `propext`, `Quot.sound` and `Classical.choice`.
  Each file uses the compiled Lean checker. Applying the theorem to that
  observation trusts the Lean compiler, runtime and checker executable.
  Record that evidence tier explicitly. A per-file kernel reduction
  would be stronger evidence and must be labelled separately.
* **F0019.** Acceptance entails a successful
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

## Hosted acceptance plan

Use the same opt-in path for the [#364 scalar file](../formal/experimental/scalar/capture.spock)
and its one-byte change. Require a certified pass for `demo` at 1 and a
certified violation of `S::safe` at 2 on exactly `0 → 2`. Exercise another
file and model without new Lean proofs. Check each refusal by reason.

| Input change | Required rejection |
|---|---|
| Change a reachable guard in the captured IR while retaining the graph and request | Lowering mismatch |
| Drop a requested invariant from the IR | Missing request, with its qualified key |
| Substitute a real cache hit for a fresh report | Stale cache |
| Attach another model's witness | Witness model mismatch |
| Relabel a trace with an impossible edge for the selected model | Illegal trace |
| Select a different predicate true at that endpoint | Reported invariant did not fail |
| Remove a reachable successor from the supplied cover, keeping syntactic checks satisfied | Cover not closed |
| Leave a temporal request ignored or an engine check incomplete | Ignored request or unchecked obligation |

Run the new modules and audit in the hosted gate, plus `lean-full` and
`verdicts` on the same head. Time the Lean cover check separately. Stop
and report the model and stage if it exceeds ten minutes on a corpus
model. The limit never yields a positive result.

[Draft #316](https://github.com/joshvera/vrai/pull/316) supplies the
separate-receipt pattern and substitution tests. This design supersedes
its fixed invocation profile. [Draft #317](https://github.com/joshvera/vrai/pull/317)
supplies wrong-property and illegal-step controls. This design supersedes
its hand-transcribed Python model for certification. Its experimental
clock lasso remains outside this theorem and #177 stays open.
