# RFD0021 - Unified suites and proof progress

- Feature Name: `unified-suites-and-proof-progress`
- Status: Draft
- Author: Leo Ostera
- Start Date: 2026-12-07

## Summary

Make `check` and `prove` share source discovery, model selection, parallel scheduling and
expectation assessment. `spock check` is the one way to run a suite: bare `spock` is
`spock check` with the same arguments, and `spock test` is removed. Show each result and
every available counterexample by default, including expected bugs. `--quiet` is only a
reporter: completion dots and `E`, followed by unexpected failures and a summary. Add
honest live proof progress from typed prover events, not a fabricated state-exploration
counter.
This records the v0.14.0 contract; it
supersedes the command split described in RFD0013 and in older RFDs' exit-code tables, and
the trace assertion contract is unchanged. Version 0.13.0 had the separate commands.

## Motivation

A silent solver looks stuck. A command named `check` that fails a deliberately buggy
regression model while `test` passes it creates two competing mental models. Requiring
a separate invocation for every proof model prevents project-level verification.
Users need one suite workflow and a clear distinction between an actual answer and
whether that answer meets the model's declared expectation.

## Guide-level explanation

```
spock check                         # all models recursively under ./spec
spock prove                         # the same discovery and parallelism
spock check spec/queue.spock         # every model in the selected file
spock prove spec/ --model safety     # exact model name across selected files
spock check --filter queue --quiet   # presentation changes, not execution or grading
spock check --ignore-expect          # raw actual-outcome exits, for debugging/oracles
```

Default output is dense, per-model, and includes available behaviors/CTIs even when
expected. An unexpected success names the missing expected violation; it invents no
counterexample. Quiet output uses `.` for a matched case and `E` for every unexpected,
unknown, unchecked or erroneous result. After the completion line, print failure detail
and the summary. File errors remain visible and do not stop other selected models.

Proof progress is model-scoped, for example (final lines on stdout, the live line on
stderr):

```
mutex_small: proved 24/24 obligations in 0.04 s
mutex_bug: failed (23/24 proved, 1 failed in 0.03 s)
⠙ spec/mutex.spock mutex_large: checking proof obligations · 17/42 obligations finished · 4 running [00:00:12]
```

A redirected stderr gets `proving spec/mutex.spock mutex_large: preparing`, then a plain
line of the same progress every two seconds.

Before planning finishes show the actual phase and elapsed time, without a percentage
or made-up total. Counterexample reachability checks are a separate phase. Terminal
animation goes to stderr; redirected logs receive bounded periodic plain updates.
Quiet and JSON modes suppress animation, and stdout JSON is always machine-readable.

## Reference-level explanation

### Discovery and source roots

All suite commands accept files/directories, exact `--model`, substring `--filter`, and
the same recursive defaults. Explicit files with multiple models are suites, not an
ambiguity error. Default missing/empty/no-selected-model suites are errors. Discovered
library-only files are ignored; explicitly selected library-only files are errors.
Dot/generated directories and directory symlinks are skipped. Overlapping selections
must not execute a model twice. Import-root selection is fixed per graph as specified
in RFD0020; it is not a second search strategy in this scheduler. `--root DIR` without
explicit paths selects DIR itself; with paths it changes only module resolution.

### One worker budget

`--workers N` bounds the total solver/search worker allocations across concurrently
running models. Without the flag, a positive `SPOCK_WORKERS` supplies the budget, otherwise
use one worker per core. Invalid environment values are configuration errors; an explicit
flag takes precedence. Split it into at most min(N, selected cases) execution lanes and give
each lane a positive share, distributing the remainder deterministically. A model does
not independently acquire all cores. Proof obligations may run concurrently only within
that model's share. Coordinator/UI threads are not extra solver workers.

Capture source bytes during discovery and run all selected cases, including after a
failure. Preserve discovery order in JSON; human completion output can follow actual
completion order. Thread creation, worker panic, missing completion and output errors
are infrastructure failures, never implicit success. Existing public engine/prover
entry points remain usable without CLI reporting.

### Actual outcome versus assessment

Keep the actual native/symbolic/proof report intact. Assess expectations from typed
outcomes, never by decoding or matching the human report. Include `expected`,
`expectation_matched` and `passed` as additive CLI JSON metadata. `--ignore-expect`
selects raw actual-outcome exits; it does not rewrite the recorded actual outcome.
Check/prove print one existing actual report per model as JSON lines, with additive
assessment fields. There is no aggregate suite document: the version-1 aggregate of the
removed `spock test --json` is gone, and a consumer counts the rows whose `passed` is true.

Runtime errors, limits, timeouts, unknowns and unchecked requirements cannot match a
semantic expectation. Proof success means applicable obligations proved; unsupported
model requirements are identified, not silently promoted to a complete model proof.
Models with no applicable obligations are explicitly identified, not counted as proved.
A vacuity failure is not safety proof success.

A stateful model can use `expect = empty_init;` without a target. With no unchecked
requirements, this matches an explicit search with no admitted initial state or a
proof whose sole failure is `init_nonempty`. A missing witness still requires checking
initialization. An evaluation failure there makes the suite exit 150 even when a
constraint excludes every candidate. The raw proof retains both failures and exits
10. The explicit report keeps `kind = error`
and uses `cause = empty_init` for both a raw empty initializer and an initial set
excluded by constraints. The proof report keeps `kind = failed`. Raw exits remain
150 and 10 respectively. Failed assumptions use the separate `assumption` expectation.
Skipping nonvacuity or passing a bounded symbolic check cannot establish emptiness.

An induction counterexample may be unreachable. A model's `expect = invariant(...)`
requires a known reachable violation (e.g. an initiation failure), not merely a matching
name on an inductive-step CTI. The current grader recognizes matching initiation
failures directly; consecution CTIs stay incomplete for a violation expectation even
when separate bounded triage reaches the pre-state. Preserve that witness without
claiming triage was used to discharge the regression grade. Keep CTI, reachable
violation, unknown, unsupported and proved evidence distinct. Do not introduce an implicit `expect = CTI` interpretation.
Bounded triage cannot establish unreachability beyond its search depth.

Default check/prove suite exits: 0 when all cases match and their applicable scope is
complete; 1 for an unexpected semantic answer; 15 for unknown/incomplete solver work;
150 for source, checker or infrastructure errors. An empty selection exits 150. Raw mode preserves actual outcome exit priorities, with 150
highest and other failures chosen deterministically in discovery order.

### Experimental diagnostics publication (#559)

Both renderers require local suite execution. Contract feasibility rejects
them during argument parsing. An explicit or saved cloud target rejects
them before collecting files. Use `--local` to override a saved default.

With `experimental-diagnostics`, a suite asked for `--diagnostics-json FILE`
finishes the ordinary reports and grading first. It stages the complete findings
in the destination directory and publishes the new file without replacing an
existing path. A publication failure exits 150. The original suite exit remains
in the receipt and the model reports retain their verdicts, grades and traces.
Text explanations alone keep the ordinary suite exit.

A consumer captures stderr from that child. Require a final JSON line with
`schema = vrai.diagnostics-publication/1`, a fresh `invocation`, the requested
`path`, `outcome = published` and a `suite_exit` equal to the process exit.
Reject a missing, malformed or failed receipt, including after interruption.
A failed receipt gives an `error`. Never fall back to an existing file.

Check the SHA-256 of the entire file (including line endings) against `sha256`
and the record count against `findings`. Check each record's `invocation` and
zero-based `report_index` against this receipt. The `reports` array follows
suite order and gives each `spec`, `model`, `raw_exit`, `sha256` and `status`.
Use `--json` to compare each stdout record without its trailing newline against
that report digest and the finding's evidence digest. An empty file alone says
nothing about the run. Status distinguishes `success`, `findings`,
`unsupported`, `incomplete` and `execution_failed`. A successful publication
can describe a failed check, including an expected counterexample.

For a loaded model, `files` maps source-root-relative paths to SHA-256 digests
of the bytes passed to lowering. The `graph` digest is SHA-256 of the sorted
map from those paths to the texts, encoded as compact ASCII-escaped JSON.
It binds the source contents. It makes no certification claim about import
resolution. The same identifiers appear on the finding under `source`.
The entry declaration uses `span`. An imported declaration uses
`claim.declaration` with offsets into its own file and leaves `span` null,
so v1 consumers cannot index the entry with another file's offsets.
Overflow bounds may name the enclosing action declaration. Its location
does not identify an overflowing expression or establish reachability.

### Progress lifecycle

The prover owns typed phase/plan/start/finish/cache events; the CLI owns rendering.
Events identify actual work and are thread-safe because obligations run in Rayon.
Do not add console output or callback fields to serialized proof options. The silent
public proof entry point delegates to the same implementation with a no-op observer.
Counts represent obligations, not states, and only use a total after a real plan exists.
When a failed NV0 leads to an initiation plan, the plan counts that obligation once.
It emits a start and an immediate failure with the original kind and label before the
remaining queries. This reuses the result without a second query or CTI decoding.
Fast EPR and cached results must not claim external solver activity. Do not log source,
SMT bodies or state values per progress tick. Final reports remain authoritative.

Use a maintained terminal progress library rather than a custom ANSI animation engine.
Keep completion/detail output serialized so concurrently running models cannot interleave
counterexample lines. Restore/clear live displays on success, error and interruption.

## Drawbacks and alternatives

- Check/prove default exit grading changes intentionally. Raw mode is the explicit seam
  for external oracles and tools requiring actual exits. Trace conformance never applies
  model expectations and is not changed by this proposal.
- Keeping a separate `test` implementation would be smaller initially but would recreate
  option, parallelism and reporting drift. Keeping `test` as a second spelling of the
  suite, with its own aggregate JSON and 0/1 exits, would keep two contracts for one
  workflow, so it is removed. Because bare `spock` accepts paths, `spock test ...` is a
  usage error (exit 2) that names `spock check`, never a suite path named `test`.
- A spinner alone is responsive but hides which proof obligation is slow. Percentages
  during encoding or arbitrary solver internals are less honest than phase + elapsed time.
- Per-model full traces are more output; quiet mode addresses volume without suppressing
  evidence or changing what counts as a passing regression.
- A SAT/UNSAT model label exposes solver internals and obscures vacuity and CTI reachability.
  Use user-level evidence labels instead.

## Testing

Exercise real CLI processes on nested suites, files with multiple models, selection,
expected bugs, unexpected success, invalid files, unknown/unsupported proofs, cache and
JSON modes. Test full/quiet assessment equivalence and expected-counterexample visibility.
Assert worker-budget arithmetic and scheduling with deterministic synchronization, not
wall-clock races. Test progress events with in-memory sinks and terminal rendering with
a pseudo-terminal, plus non-TTY output without escape codes. Native/VM behavior and
raw JSON outcome/counterexample parity must be preserved apart from deliberate new
assessment fields and formatting. Do not replace unknowns/timeouts with synthetic passes.
